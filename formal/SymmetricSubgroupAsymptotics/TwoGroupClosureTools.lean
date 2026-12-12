import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TwoGroupClosureTools

theorem cyclic {G : Type*} [Group G] [Finite G] (x : G) (a : ℕ)
    (hx : x ^ (2 ^ a) = 1) : IsPGroup 2 (Subgroup.zpowers x) := by
  apply IsPGroup.of_card_dvd_pow (n := a)
  rw [Nat.card_zpowers]
  exact orderOf_dvd_of_pow_eq_one hx

/-- A commuting set of elements of bounded2-power exponent generates a2-group. -/
theorem commuting_closure {G : Type*} [Group G] (S : Set G) (a : ℕ)
    (hc : S.Pairwise Commute) (hp : ∀ x ∈ S, x ^ (2 ^ a) = 1) :
    IsPGroup 2 (Subgroup.closure S) := by
  letI : CommGroup (Subgroup.closure S) :=
    have := Subgroup.isMulCommutative_closure hc
    open scoped IsMulCommutative in inferInstance
  have hpow : ∀ x ∈ Subgroup.closure S, x ^ (2 ^ a) = 1 := by
    intro x hx
    refine Subgroup.closure_induction hp (by simp) ?_ ?_ hx
    · intro x y hx hy ihx ihy
      have hxy : Commute x y := by
        change x * y = y * x
        exact congrArg Subtype.val
          (mul_comm (⟨x, hx⟩ : Subgroup.closure S) (⟨y, hy⟩ : Subgroup.closure S))
      rw [hxy.mul_pow, ihx, ihy, one_mul]
    · intro x hx ihx
      rw [inv_pow, ihx, inv_one]
  intro x
  exact ⟨a, Subtype.ext (hpow x.val x.property)⟩

/-- For an involution, forward invariance already gives full normalization. -/
theorem involution_normalizes_closure {G : Type*} [Group G] (b : G) (S : Set G)
    (hb : b ^ 2 = 1)
    (hconj : ∀ s ∈ S, b * s * b⁻¹ ∈ Subgroup.closure S) :
    b ∈ Subgroup.normalizer (Subgroup.closure S : Set G) := by
  have hi : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hb)
  have hmap : (Subgroup.closure S).map (MulAut.conj b).toMonoidHom ≤ Subgroup.closure S := by
    rw [MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨s, hs, rfl⟩
    exact hconj s hs
  have hforward : ∀ x ∈ Subgroup.closure S, b * x * b⁻¹ ∈ Subgroup.closure S := by
    intro x hx
    exact hmap ⟨x, hx, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact hforward x
  · intro hx
    have h := hforward (b * x * b⁻¹) hx
    have hbb : b * b = 1 := by simpa [pow_two] using hb
    have hcancel : b * (b * x * b⁻¹) * b⁻¹ = x := by
      rw [hi]
      calc
        b * (b * x * b) * b = (b * b) * x * (b * b) := by group
        _ = x := by rw [hbb]; simp
    exact hcancel ▸ h

theorem extend_by_involution {G : Type*} [Group G] [Finite G]
    (b : G) (S : Set G) (a : ℕ) (hb : b ^ 2 = 1)
    (hc : S.Pairwise Commute) (hp : ∀ x ∈ S, x ^ (2 ^ a) = 1)
    (hconj : ∀ s ∈ S, b * s * b⁻¹ ∈ Subgroup.closure S) :
    IsPGroup 2 (Subgroup.zpowers b ⊔ Subgroup.closure S : Subgroup G) := by
  have hbP := cyclic b 1 (by simpa using hb)
  have hS := commuting_closure S a hc hp
  exact hbP.to_sup_of_normal_right' hS
    (Subgroup.zpowers_le.mpr (involution_normalizes_closure b S hb hconj))

end SymmetricSubgroupAsymptotics.TwoGroupClosureTools
