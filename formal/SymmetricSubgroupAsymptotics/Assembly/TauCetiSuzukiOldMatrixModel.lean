import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Candidate
import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.CFSGSuzukiZeroFirstBruhat

/-! The literal Suzuki matrix groups agree after the explicit unipotent
parameter shear b ↦ b + a*a^theta. The torus need not be matched: the old
checked Bruhat word recovers it from the full unipotent family and Weyl.
No order, finiteness, simplicity or recognition hypothesis is used. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical CharTwo
namespace SymmetricSubgroupAsymptotics.TauCetiSuzukiOldMatrixModel
open CFSG.Models.SuzukiConstruction CFSGSuzukiUnipotent CFSGSuzukiTorus

 theorem unipotent_shear (m : ℕ) (a b : Field m) :
    unipotentElement m a b = TauCeti.Suzuki.unipotent m a (b + a * a ^ 2 ^ (m + 1)) := by
  have htwo : (2 : Field m) = 0 := CharTwo.two_eq_zero
  apply Units.ext
  ext i j
  simp only [unipotentElement_coe, TauCeti.Suzuki.coe_unipotent]
  fin_cases i <;> fin_cases j <;>
    simp [unipotent, TauCeti.Suzuki.unipotentMatrix, add_pow_char_pow, mul_pow,
      TauCeti.Suzuki.pow_two_pow_succ_pow_two_pow_succ]
  all_goals ring_nf
  all_goals simp [htwo]

 theorem parameter_shear_twice (m : ℕ) (a b : Field m) :
    (b + a * a ^ 2 ^ (m + 1)) + a * a ^ 2 ^ (m + 1) = b := by
  simp [add_assoc]

 theorem weyl_eq (m : ℕ) : weylElement m = TauCeti.Suzuki.weyl m := by
  apply Units.ext
  change weyl m = TauCeti.Suzuki.weylMatrix m
  rfl

 theorem subgroup_eq (m : ℕ) : subgroup m = TauCeti.suzukiGroup m := by
  apply le_antisymm
  · apply CFSGSuzukiBruhat.model_le_of_unipotent_weyl m
    · rintro g ⟨a, b, rfl⟩
      rw [unipotent_shear]
      exact TauCeti.Suzuki.unipotent_mem_suzukiGroup (n := m) a (b + a * a ^ 2 ^ (m + 1))
    · rw [weyl_eq]
      exact TauCeti.Suzuki.weyl_mem_suzukiGroup (n := m)
  · apply (TauCeti.Suzuki.suzukiGroup_le_iff (n := m)).mpr
    constructor
    · intro a b
      have he := unipotent_shear m a (b + a * a ^ 2 ^ (m + 1))
      rw [parameter_shear_twice] at he
      rw [← he]
      exact unipotentSubgroup_le_model m ⟨a, b + a * a ^ 2 ^ (m + 1), rfl⟩
    · rw [← weyl_eq]
      exact weylElement_mem_model m

 def generatedEquivOld (m : ℕ) : ↥(TauCeti.suzukiGroup m) ≃* CFSG.Models.Suzuki m :=
  MulEquiv.subgroupCongr (subgroup_eq m).symm

 def actualEquivOld (m : ℕ) (hv : (TauCeti.LieTypeIndex.suzuki m).Valid) :
    TauCeti.ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩ ≃* CFSG.Models.Suzuki m := by
  change (TauCeti.SuzukiLieIndex.of m hv).Group ≃* CFSG.Models.Suzuki m
  exact (TauCeti.SuzukiLieIndex.groupEquivSuzukiGroup m hv).trans (generatedEquivOld m)

end SymmetricSubgroupAsymptotics.TauCetiSuzukiOldMatrixModel
