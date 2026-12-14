import SymmetricSubgroupAsymptotics.SimpleGroups.SimpleIndexFloor
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! If a group `T ≠ 1` is a quotient of a subgroup of a simple group `S`, every lower bound for the proper indices
of `T` is one for the proper indices of `S`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SectionIndexFloor
open SimpleIndexFloor

/-- A group with a quotient `T` whose proper subgroups have index at least `m` needs `m` points. -/
theorem le_degree {T : Type*} [Group T] [Nontrivial T] {m : ℕ}
    (hT : ∀ K : Subgroup T, K ≠ ⊤ → m ≤ K.index) (n : ℕ) :
    ∀ {H X : Type*} [Group H] [Finite H] [Finite X] [MulAction H X] (_ : Nat.card X = n)
      (φ : H →* T) (_ : Function.Surjective φ) (_ : ∀ h : H, (∀ x : X, h • x = x) → φ h = 1), m ≤ n := by
  induction n with
  | zero =>
    intro H X _ _ _ _ hX φ hφ hker
    have : IsEmpty X := (Nat.card_eq_zero.mp hX).resolve_right (by rw [not_infinite_iff_finite]; infer_instance)
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    obtain ⟨h, rfl⟩ := hφ t
    exact absurd (hker h fun x => isEmptyElim x) ht
  | succ n ih =>
    intro H X _ _ _ _ hX φ hφ hker
    have : Nonempty X := (Nat.card_pos_iff.mp (hX ▸ n.succ_pos)).1
    obtain ⟨x⟩ := this
    let U := MulAction.stabilizer H x
    by_cases hU : U.map φ = ⊤
    · let Y := {y : X // y ≠ x}
      letI : MulAction U Y :=
        { smul := fun u y => ⟨(u : H) • y.1, fun hy => y.2 (by
            have h1 : (u : H) • y.1 = (u : H) • x := hy.trans (MulAction.mem_stabilizer_iff.mp u.2).symm
            exact smul_left_cancel (u : H) h1)⟩
          one_smul := fun y => Subtype.ext (one_smul H y.1)
          mul_smul := fun u v y => Subtype.ext (mul_smul (u : H) (v : H) y.1) }
      have hY : Nat.card Y = n := by
        classical
        have h1 := Nat.card_congr (Equiv.sumCompl (fun y : X => y = x))
        rw [Nat.card_sum, hX] at h1
        have h2 : Nat.card {y : X // y = x} = 1 := Nat.card_unique
        have h3 : Nat.card Y = Nat.card {y : X // ¬y = x} := rfl
        omega
      refine (ih (H := U) (X := Y) hY (φ.comp U.subtype) ?_ ?_).trans n.le_succ
      · intro t
        obtain ⟨u, hu, hut⟩ : t ∈ U.map φ := hU ▸ Subgroup.mem_top t
        exact ⟨⟨u, hu⟩, hut⟩
      · intro u hu
        refine hker u fun y => ?_
        by_cases hy : y = x
        · rw [hy]; exact MulAction.mem_stabilizer_iff.mp u.2
        · exact congrArg Subtype.val (hu ⟨y, hy⟩)
    · have h1 := hT _ hU
      have h2 : (U.map φ).index ∣ U.index := U.index_map_dvd hφ
      have h3 : U.index ≤ Nat.card X := by
        rw [show U.index = Nat.card (MulAction.orbit H x) from MulAction.index_stabilizer H x]
        exact Nat.card_le_card_of_injective _ Subtype.val_injective
      exact h1.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero U.index_ne_zero_of_finite) h2).trans (h3.trans_eq hX))

/-- The bound for a simple group that has `T` as a section. -/
theorem floor_of_section {S T : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group T] [Nontrivial T] {m : ℕ}
    (hT : Floor T m) {H : Type*} [Group H] (ι : H →* S) (φ : H →* T) (hφ : Function.Surjective φ)
    (hker : ι.ker ≤ φ.ker) : Floor S m := by
  intro K hK
  let R := ι.range
  have hlift : ∀ r : R, ∃ h : H, ι h = r := fun r => r.2
  choose f hf using hlift
  have hφf : ∀ {h h' : H}, ι h = ι h' → φ h = φ h' := by
    intro h h' he
    have h1 : h⁻¹ * h' ∈ ι.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    have h2 := MonoidHom.mem_ker.mp (hker h1)
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2
  let ψ : R →* T :=
    { toFun := fun r => φ (f r)
      map_one' := by rw [← map_one φ]; exact hφf (by rw [hf, map_one]; rfl)
      map_mul' := fun a b => by rw [← map_mul]; exact hφf (by rw [hf, map_mul, hf, hf]; rfl) }
  have hcore : Function.Injective (MulAction.toPermHom S (S ⧸ K)) :=
    PrimitiveSocleRawStructure.simple_cosetAction_injective K hK
  have h1 := le_degree hT (Nat.card (S ⧸ K)) (H := R) (X := S ⧸ K) rfl ψ ?_ ?_
  · rwa [← K.index_eq_card] at h1
  · intro t
    obtain ⟨h, rfl⟩ := hφ t
    exact ⟨⟨ι h, h, rfl⟩, hφf (hf _)⟩
  · intro r hr
    have h2 : (r : S) = 1 := hcore (by
      rw [map_one]
      exact Equiv.ext fun x => hr x)
    have h3 : r = 1 := Subtype.ext h2
    rw [h3, map_one]

/-- A nontrivial subgroup. -/
theorem floor_of_injective {S T : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group T] [Nontrivial T] {m : ℕ}
    (hT : Floor T m) (ι : T →* S) (hι : Function.Injective ι) : Floor S m :=
  floor_of_section hT ι (MonoidHom.id T) Function.surjective_id
    (by rw [(MonoidHom.ker_eq_bot_iff ι).mpr hι]; exact bot_le)

end SymmetricSubgroupAsymptotics.SectionIndexFloor
