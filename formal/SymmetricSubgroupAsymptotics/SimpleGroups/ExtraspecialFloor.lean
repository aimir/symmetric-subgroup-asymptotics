import SymmetricSubgroupAsymptotics.SimpleGroups.ExtraspecialDegreeBound
import SymmetricSubgroupAsymptotics.SimpleGroups.SimpleIndexFloor
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Let `Q` have order `p ^ (2 * n + 1)`, centre `⟨z⟩` of order `p` and all commutators in `⟨z⟩`. A subgroup that
avoids `z` has order at most `p ^ n`, so a simple group that contains `Q` has no proper subgroup of index less than
`p ^ (n + 1)`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ExtraspecialFloor
open Subgroup ExtraspecialDegreeBound SimpleIndexFloor

section
variable {Q : Type*} [Group Q] {z : Q}

/-- The commutator with `a`, as a homomorphism to the centre. -/
def pairing (hcen : center Q = zpowers z) (hder : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ zpowers z) (a : Q) :
    Q →* zpowers z where
  toFun q := ⟨q * a * q⁻¹ * a⁻¹, hder q a⟩
  map_one' := Subtype.ext (by simp)
  map_mul' q r := Subtype.ext (by
    have h1 : r * a * r⁻¹ * a⁻¹ ∈ center Q := hcen ▸ hder r a
    have h2 := mem_center_iff.mp h1 q
    change q * r * a * (q * r)⁻¹ * a⁻¹ = q * a * q⁻¹ * a⁻¹ * (r * a * r⁻¹ * a⁻¹)
    have h3 := mem_center_iff.mp h1 (q * a * q⁻¹ * a⁻¹)
    rw [h3]
    calc q * r * a * (q * r)⁻¹ * a⁻¹ = q * (r * a * r⁻¹ * a⁻¹) * (a * q⁻¹ * a⁻¹) := by group
      _ = r * a * r⁻¹ * a⁻¹ * (q * a * q⁻¹ * a⁻¹) := by rw [h2]; group)

theorem card_sq_mul_le [Finite Q] {p : ℕ} (hp : p.Prime) (hz : orderOf z = p) (hcen : center Q = zpowers z)
    (hder : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ zpowers z) (A : Subgroup Q) (hA : z ∉ A) :
    Nat.card A * Nat.card A * p ≤ Nat.card Q := by
  have hzero : ∀ x ∈ A, x ∈ zpowers z → x = 1 := by
    rintro x hx ⟨i, rfl⟩
    exact zpow_eq_one_of_mem hp hz hA hx
  have hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    intro a ha b hb
    have h1 := hzero _ (A.mul_mem (A.mul_mem (A.mul_mem ha hb) (A.inv_mem ha)) (A.inv_mem hb)) (hder a b)
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  let C := centralizer (A : Set Q)
  -- the order of the centralizer
  have hC : Nat.card A * p ≤ Nat.card C := by
    let f : A × zpowers z → C := fun x => ⟨x.1 * x.2, by
      refine mem_centralizer_iff.mpr fun a ha => ?_
      have h1 : (x.2 : Q) ∈ center Q := by rw [hcen]; exact x.2.2
      have h2 := mem_center_iff.mp h1 a
      rw [← mul_assoc, hcomm a ha _ x.1.2, mul_assoc, h2, mul_assoc]⟩
    have hf : Function.Injective f := by
      rintro ⟨a, u⟩ ⟨b, v⟩ h
      have h1 : (a : Q) * u = b * v := congrArg Subtype.val h
      have h2 : (b : Q)⁻¹ * a = v * (u : Q)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h1, mul_inv_cancel_right]
      have h3 := hzero _ (A.mul_mem (A.inv_mem b.2) a.2) (h2 ▸ (zpowers z).mul_mem v.2 ((zpowers z).inv_mem u.2))
      have h4 : a = b := Subtype.ext (inv_mul_eq_one.mp h3).symm
      rw [h3] at h2
      have h5 : u = v := Subtype.ext (mul_inv_eq_one.mp h2.symm).symm
      rw [h4, h5]
    have h1 := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_prod, Nat.card_zpowers, hz] at h1
  -- the index of the centralizer
  have hI : Nat.card A ≤ C.index := by
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ p := ⟨_, Complex.isPrimitiveRoot_exp p hp.ne_zero⟩
    let w : ℂˣ := hζ.isUnit hp.ne_zero |>.unit
    have hw : orderOf w = p := by
      rw [← orderOf_units]
      exact hζ.eq_orderOf.symm
    let e : zpowers z ≃* zpowers w := mulEquivOfOrderOfEq (g := ⟨z, mem_zpowers z⟩) (g' := ⟨w, mem_zpowers w⟩)
      (by rintro ⟨_, i, rfl⟩; exact ⟨i, Subtype.ext (by simp)⟩)
      (by rintro ⟨_, i, rfl⟩; exact ⟨i, Subtype.ext (by simp)⟩)
      (by rw [orderOf_mk, orderOf_mk, hz, hw])
    let ω : zpowers z →* ℂ := (Units.coeHom ℂ).comp ((zpowers w).subtype.comp e.toMonoidHom)
    have hω : Function.Injective ω := Units.val_injective.comp (Subtype.val_injective.comp e.injective)
    let χ : A → Q →* ℂ := fun a => ω.comp (pairing hcen hder a)
    have hχ : Function.Injective χ := by
      intro a b h
      have h1 : ∀ q : Q, q * a * q⁻¹ * (a : Q)⁻¹ = q * b * q⁻¹ * (b : Q)⁻¹ := fun q =>
        congrArg Subtype.val (hω (DFunLike.congr_fun h q))
      have h2 : (b : Q)⁻¹ * a ∈ center Q := by
        refine mem_center_iff.mpr fun q => ?_
        have h3 : q * a * q⁻¹ * (a : Q)⁻¹ ∈ center Q := by rw [hcen]; exact hder q a
        set c := q * a * q⁻¹ * (a : Q)⁻¹ with hc
        have ha : q * a = c * a * q := by rw [hc]; group
        have hb : q * b = c * b * q := by rw [hc, h1 q]; group
        have hb' : q * (b : Q)⁻¹ = (b : Q)⁻¹ * c⁻¹ * q := by
          rw [eq_comm, ← mul_inv_eq_iff_eq_mul]
          have : q = c * b * q * (b : Q)⁻¹ := by rw [← hb, mul_inv_cancel_right]
          calc (b : Q)⁻¹ * c⁻¹ * q * ((b : Q)⁻¹)⁻¹ = (b : Q)⁻¹ * c⁻¹ * (q * b) := by group
            _ = q := by rw [hb]; group
        calc q * ((b : Q)⁻¹ * a) = (b : Q)⁻¹ * c⁻¹ * (q * a) := by rw [← mul_assoc, hb', mul_assoc]
          _ = (b : Q)⁻¹ * a * q := by rw [ha]; group
      have h4 := hzero _ (A.mul_mem (A.inv_mem b.2) a.2) (hcen ▸ h2)
      exact Subtype.ext (inv_mul_eq_one.mp h4).symm
    have hconst : ∀ (a : A) (q c : Q), c ∈ C → χ a (q * c) = χ a q := by
      intro a q c hc
      have h1 : χ a c = 1 := by
        have h2 : pairing hcen hder a c = 1 := Subtype.ext (by
          change c * a * c⁻¹ * (a : Q)⁻¹ = 1
          rw [← mem_centralizer_iff.mp hc a a.2]
          group)
        change ω (pairing hcen hder a c) = 1
        rw [h2, map_one]
      rw [map_mul, h1, mul_one]
    let L : (Q ⧸ C → ℂ) →ₗ[ℂ] (Q → ℂ) := LinearMap.funLeft ℂ ℂ (QuotientGroup.mk : Q → Q ⧸ C)
    let χ' : A → Q ⧸ C → ℂ := fun a x => χ a x.out
    have hL : (fun a => L (χ' a)) = fun a => (χ a : Q → ℂ) := by
      funext a q
      obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul C q
      change χ a ((QuotientGroup.mk q : Q ⧸ C).out) = χ a q
      rw [hc]
      exact hconst a q c c.2
    have hlin : LinearIndependent ℂ χ' := by
      refine LinearIndependent.of_comp L ?_
      change LinearIndependent ℂ (fun a => L (χ' a))
      rw [hL]
      exact (linearIndependent_monoidHom Q ℂ).comp χ hχ
    have : Fintype A := Fintype.ofFinite A
    have : Fintype (Q ⧸ C) := Fintype.ofFinite (Q ⧸ C)
    have h1 := hlin.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h1
    rwa [index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 := C.card_mul_index
  calc Nat.card A * Nat.card A * p = Nat.card A * p * Nat.card A := by ring
    _ ≤ Nat.card C * C.index := Nat.mul_le_mul hC hI
    _ = Nat.card Q := h1

theorem le_index_of_avoids [Finite Q] {p n : ℕ} (hp : p.Prime) (hz : orderOf z = p)
    (hcen : center Q = zpowers z) (hder : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ zpowers z)
    (hcard : Nat.card Q = p ^ (2 * n + 1)) (A : Subgroup Q) (hA : z ∉ A) : p ^ (n + 1) ≤ A.index := by
  have h1 := card_sq_mul_le hp hz hcen hder A hA
  have h2 : Nat.card A ≤ p ^ n := by
    rw [hcard, pow_succ, pow_mul', sq] at h1
    by_contra h
    push Not at h
    have h3 := Nat.le_of_mul_le_mul_right h1 hp.pos
    exact absurd h3 (not_le.mpr (Nat.mul_lt_mul'' h h))
  have h4 := A.card_mul_index
  by_contra h
  push Not at h
  have h5 : Nat.card A * A.index < p ^ n * p ^ (n + 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ h2) (Nat.mul_lt_mul_of_pos_left h (pow_pos hp.pos n))
  rw [h4, hcard, ← pow_add] at h5
  exact absurd h5 (by rw [show n + (n + 1) = 2 * n + 1 by ring]; exact lt_irrefl _)

/-- The index bound for a simple group that contains `Q`. -/
theorem floor {S : Type} [Group S] [Finite S] [IsSimpleGroup S] {p n : ℕ} (hp : p.Prime) (hz : orderOf z = p)
    (hcen : center Q = zpowers z) (hder : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ zpowers z)
    (hcard : Nat.card Q = p ^ (2 * n + 1)) (ι : Q →* S) (hι : Function.Injective ι) : Floor S (p ^ (n + 1)) := by
  intro K hK
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hz1 : ι z ≠ 1 := by
    rw [Ne, map_eq_one_iff ι hι]
    rintro rfl
    rw [orderOf_one] at hz
    exact hp.one_lt.ne hz
  obtain ⟨g, hg⟩ := exists_moved hK hz1
  have h1 := le_index_of_avoids hp hz hcen hder hcard ((MulAction.stabilizer S (g : S ⧸ K)).comap ι) hg
  rw [index_comap, relIndex_stabilizer] at h1
  exact h1.trans (Nat.card_le_card_of_injective _ Subtype.val_injective)

end

end SymmetricSubgroupAsymptotics.ExtraspecialFloor
