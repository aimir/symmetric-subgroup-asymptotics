import SymmetricSubgroupAsymptotics.SimpleGroups.ExtraspecialFloor
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! Let `M` be a group with a normal subgroup `Q` as in `ExtraspecialFloor`, such that every proper subgroup of `M` over
`Q` has index at least `r`, and every abelian normal subgroup of `M` with `z ∈ W ≤ Q` has order at most `w`. In an action
of `M` that moves a point `x` by `z`, either the stabilizer does not cover `M / Q`, and the orbit has length at least
`r * p ^ (n + 1)`, or the stabilizer meets `Q` in a subgroup of order at most `w / p`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.NormalizedExtraspecialFloor
open Subgroup SimpleIndexFloor ExtraspecialFloor ExtraspecialDegreeBound

variable {M : Type*} [Group M] {Q : Subgroup M} {z : Q}

theorem card_mul_relIndex_of_le {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  rw [relIndex, ← Nat.card_congr (subgroupOfEquivOfLe h).toEquiv]
  exact card_mul_index _

theorem relIndex_sup_eq [Finite M] (A : Subgroup M) [Q.Normal] : A.relIndex (A ⊔ Q) = A.relIndex Q := by
  have e1 : Nat.card A * A.relIndex (A ⊔ Q) = Nat.card (A ⊔ Q : Subgroup M) := card_mul_relIndex_of_le le_sup_left
  have e2 : Nat.card Q * Q.relIndex (A ⊔ Q) = Nat.card (A ⊔ Q : Subgroup M) := card_mul_relIndex_of_le le_sup_right
  have e3 : Nat.card (A ⊓ Q : Subgroup M) * A.relIndex Q = Nat.card Q := by
    rw [← inf_relIndex_right A Q]
    exact card_mul_relIndex_of_le inf_le_right
  have e4 : Nat.card (A ⊓ Q : Subgroup M) * Q.relIndex A = Nat.card A := by
    rw [← inf_relIndex_right Q A, inf_comm]
    exact card_mul_relIndex_of_le inf_le_right
  rw [relIndex_sup_right] at e2
  refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A)) (e1.trans ?_)
  rw [← e2, ← e4]
  nth_rewrite 1 [← e3]
  ring

theorem le_index [Finite M] [hQ : Q.Normal] {p n r w b : ℕ} (hp : p.Prime) (hz : orderOf z = p)
    (hcen : center Q = zpowers z) (hder : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ zpowers z)
    (hcard : Nat.card Q = p ^ (2 * n + 1)) (hr : ∀ H : Subgroup M, Q ≤ H → H ≠ ⊤ → r ≤ H.index)
    (hw : ∀ W : Subgroup M, W.Normal → W ≤ Q → (z : M) ∈ W → (∀ a ∈ W, ∀ b ∈ W, a * b = b * a) → Nat.card W ≤ w)
    (h1 : b ≤ r * p ^ (n + 1)) (h2 : b * w ≤ p ^ (2 * n + 2)) (A : Subgroup M) (hA : (z : M) ∉ A) :
    b ≤ A.index := by
  have hzA : z ∉ A.subgroupOf Q := fun h => hA (mem_subgroupOf.mp h)
  have hrel : A.relIndex (A ⊔ Q) * (A ⊔ Q).index = A.index := relIndex_mul_index le_sup_left
  have hrel2 : A.relIndex (A ⊔ Q) = A.relIndex Q := relIndex_sup_eq A
  have h3 : p ^ (n + 1) ≤ A.relIndex Q := le_index_of_avoids hp hz hcen hder hcard _ hzA
  by_cases htop : A ⊔ Q = ⊤
  · -- the subgroup `(A ⊓ Q)⟨z⟩` is normal in `M`
    let Z : Subgroup M := (zpowers z).map Q.subtype
    have hZn : Z.Normal := by
      change ((zpowers z).map Q.subtype).Normal
      rw [← hcen]
      infer_instance
    let W : Subgroup M := (A ⊓ Q) ⊔ Z
    have hZQ : Z ≤ Q := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have hWQ : W ≤ Q := sup_le inf_le_right hZQ
    have hcomm : ∀ q ∈ Q, ∀ y ∈ Q, q * y * q⁻¹ * y⁻¹ ∈ Z := fun q hq y hy =>
      ⟨⟨q, hq⟩ * ⟨y, hy⟩ * ⟨q, hq⟩⁻¹ * ⟨y, hy⟩⁻¹, hder _ _, rfl⟩
    have hmem : ∀ y, y ∈ W → ∃ a ∈ A ⊓ Q, ∃ c ∈ Z, a * c = y := fun y hy => mem_sup_of_normal_right.mp hy
    have hnorm : (⊤ : Subgroup M) ≤ normalizer (W : Set M) := by
      rw [← htop]
      refine sup_le (le_normalizer_iff.mpr fun a ha y hy => ?_) (le_normalizer_iff.mpr fun q hq y hy => ?_)
      · obtain ⟨u, hu, c, hc, rfl⟩ := hmem y hy
        rw [show a * (u * c) * a⁻¹ = (a * u * a⁻¹) * (a * c * a⁻¹) by group]
        exact mul_mem_sup ⟨A.mul_mem (A.mul_mem ha hu.1) (A.inv_mem ha), hQ.conj_mem u hu.2 a⟩ (hZn.conj_mem c hc a)
      · rw [show q * y * q⁻¹ = (q * y * q⁻¹ * y⁻¹) * y by group]
        exact W.mul_mem (mem_sup_right (hcomm q hq y (hWQ hy))) hy
    have hWn : W.Normal := normalizer_eq_top_iff.mp (top_le_iff.mp hnorm)
    have hzW : (z : M) ∈ W := mem_sup_right ⟨z, mem_zpowers z, rfl⟩
    have hZcen : ∀ c ∈ Z, ∀ y ∈ Q, y * c = c * y := by
      rintro _ ⟨c, hc, rfl⟩ y hy
      rw [← hcen] at hc
      exact congrArg Subtype.val (mem_center_iff.mp hc ⟨y, hy⟩)
    have hAZ : ∀ x ∈ A, x ∈ Z → x = 1 := by
      rintro _ hx ⟨y, ⟨i, rfl⟩, rfl⟩
      have := zpow_eq_one_of_mem hp hz hzA (mem_subgroupOf.mpr hx)
      change ((z ^ i : Q) : M) = 1
      rw [this]
      rfl
    have hab : ∀ a ∈ A ⊓ Q, ∀ b ∈ A ⊓ Q, a * b = b * a := by
      intro a ha b hb
      have h4 := hAZ _ (A.mul_mem (A.mul_mem (A.mul_mem ha.1 hb.1) (A.inv_mem ha.1)) (A.inv_mem hb.1))
        (hcomm a ha.2 b hb.2)
      rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4
    have hWc : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a := by
      intro a ha b hb
      obtain ⟨u, hu, c, hc, rfl⟩ := hmem a ha
      obtain ⟨v, hv, d, hd, rfl⟩ := hmem b hb
      have e1 := hZcen c hc (v * d) (Q.mul_mem hv.2 (hZQ hd))
      have e2 := hZcen d hd u hu.2
      calc u * c * (v * d) = u * (v * d * c) := by rw [mul_assoc, e1]
        _ = (u * v) * d * c := by group
        _ = (v * u) * d * c := by rw [hab u hu v hv]
        _ = v * (u * d) * c := by group
        _ = v * d * (u * c) := by rw [e2]; group
    have h5 := hw W hWn hWQ hzW hWc
    have h6 : Nat.card (A ⊓ Q : Subgroup M) * p ≤ Nat.card W := by
      let f : (A ⊓ Q : Subgroup M) × zpowers z → W := fun x => ⟨x.1 * (x.2 : Q),
        mul_mem_sup x.1.2 ⟨x.2, x.2.2, rfl⟩⟩
      have hf : Function.Injective f := by
        rintro ⟨a, u⟩ ⟨c, v⟩ h
        have e1 : (a : M) * (u : Q) = c * (v : Q) := congrArg Subtype.val h
        have e2 : (c : M)⁻¹ * a = (v : Q) * ((u : Q) : M)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e1, mul_inv_cancel_right]
        have e3 := hAZ _ (A.mul_mem (A.inv_mem c.2.1) a.2.1)
          (e2 ▸ ⟨v * u⁻¹, (zpowers z).mul_mem v.2 ((zpowers z).inv_mem u.2), rfl⟩)
        have e4 : a = c := Subtype.ext (inv_mul_eq_one.mp e3).symm
        rw [e3] at e2
        have e5 : u = v := Subtype.ext (Subtype.ext (mul_inv_eq_one.mp e2.symm).symm)
        rw [e4, e5]
      have e6 := Nat.card_le_card_of_injective f hf
      rwa [Nat.card_prod, Nat.card_zpowers, hz] at e6
    have h7 : Nat.card (A ⊓ Q : Subgroup M) * A.relIndex Q = p ^ (2 * n + 1) := by
      rw [← hcard, ← inf_relIndex_right A Q]
      exact card_mul_relIndex_of_le inf_le_right
    have h8 : A.relIndex Q ≤ A.index := by
      rw [← hrel, hrel2, htop, index_top, mul_one]
    have h9 : 0 < w := lt_of_lt_of_le Nat.card_pos h5
    refine le_trans ?_ h8
    have h10 : b * w ≤ A.relIndex Q * w := by
      calc b * w ≤ p ^ (2 * n + 2) := h2
        _ = Nat.card (A ⊓ Q : Subgroup M) * A.relIndex Q * p := by rw [h7, ← pow_succ]
        _ = A.relIndex Q * (Nat.card (A ⊓ Q : Subgroup M) * p) := by ring
        _ ≤ A.relIndex Q * w := Nat.mul_le_mul_left _ (h6.trans h5)
    exact Nat.le_of_mul_le_mul_right h10 h9
  · rw [← hrel, hrel2]
    calc b ≤ r * p ^ (n + 1) := h1
      _ = p ^ (n + 1) * r := mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul h3 (hr _ le_sup_right htop)

/-- A perfect group has no proper subgroup of index at most 4. -/
theorem five_le_index [Group.IsPerfect M] (H : Subgroup M) [H.FiniteIndex] (hH : H ≠ ⊤) : 5 ≤ H.index := by
  by_contra hlt
  push Not at hlt
  have : Fintype (M ⧸ H) := Fintype.ofFinite _
  have hcard : Fintype.card (M ⧸ H) ≤ 4 := by
    rw [← Nat.card_eq_fintype_card, ← index_eq_card]
    omega
  have hsolv : Group.IsSolvable (Equiv.Perm (M ⧸ H)) := by
    classical
    exact Equiv.Perm.isSolvable (by rwa [Nat.card_eq_fintype_card])
  have h1 : (MulAction.toPermHom M (M ⧸ H)).range = ⊥ := by
    have hp : commutator (MulAction.toPermHom M (M ⧸ H)).range = ⊤ := by
      have e := (MulAction.toPermHom M (M ⧸ H)).rangeRestrict_surjective
      rw [commutator_def, ← map_top_of_surjective _ e, ← map_commutator, ← commutator_def,
        Group.IsPerfect.commutator_eq_top]
    by_contra hne
    have : Nontrivial (MulAction.toPermHom M (M ⧸ H)).range := nontrivial_iff_ne_bot _ |>.mpr hne
    have h2 := Group.IsSolvable.commutator_lt_top_of_nontrivial (MulAction.toPermHom M (M ⧸ H)).range
    rw [hp] at h2
    exact lt_irrefl _ h2
  refine hH (eq_top_iff.mpr fun m _ => ?_)
  have h2 : MulAction.toPermHom M (M ⧸ H) m = 1 := by
    have : MulAction.toPermHom M (M ⧸ H) m ∈ (MulAction.toPermHom M (M ⧸ H)).range := ⟨m, rfl⟩
    rwa [h1, mem_bot] at this
  have h3 := congrArg (fun σ : Equiv.Perm (M ⧸ H) => σ ((1 : M) : M ⧸ H)) h2
  simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply] at h3
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq] at h3
  simpa using h3

/-- The index bound for a simple group that contains `M`. -/
theorem floor {S : Type} [Group S] [Finite S] [IsSimpleGroup S] [Q.Normal] {p n r w b : ℕ} (hp : p.Prime)
    (hz : orderOf z = p) (hcen : center Q = zpowers z) (hder : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ zpowers z)
    (hcard : Nat.card Q = p ^ (2 * n + 1)) (hr : ∀ H : Subgroup M, Q ≤ H → H ≠ ⊤ → r ≤ H.index)
    (hw : ∀ W : Subgroup M, W.Normal → W ≤ Q → (z : M) ∈ W → (∀ a ∈ W, ∀ b ∈ W, a * b = b * a) → Nat.card W ≤ w)
    (h1 : b ≤ r * p ^ (n + 1)) (h2 : b * w ≤ p ^ (2 * n + 2)) (ι : M →* S) (hι : Function.Injective ι) :
    Floor S b := by
  intro K hK
  have : Finite M := Finite.of_injective ι hι
  have hz1 : ι z ≠ 1 := by
    rw [Ne, map_eq_one_iff ι hι, OneMemClass.coe_eq_one]
    rintro rfl
    rw [orderOf_one] at hz
    exact hp.one_lt.ne hz
  obtain ⟨g, hg⟩ := exists_moved hK hz1
  have h3 := le_index hp hz hcen hder hcard hr hw h1 h2 ((MulAction.stabilizer S (g : S ⧸ K)).comap ι) hg
  rw [index_comap, relIndex_stabilizer] at h3
  exact h3.trans (Nat.card_le_card_of_injective _ Subtype.val_injective)

end SymmetricSubgroupAsymptotics.NormalizedExtraspecialFloor
