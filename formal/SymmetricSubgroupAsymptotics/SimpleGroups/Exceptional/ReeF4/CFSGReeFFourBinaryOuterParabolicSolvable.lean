module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourBinaryOuterAssociatedImage
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

/-! Solubility of the literal binary outer parabolic follows through its
exact graded two-kernel and its actual soluble associated image. No
normalizer, derived-index or two-Sylow generation assertion is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReeFFourBinaryOuterParabolicSolvable
open CFSGReeFFourBinaryOuterAssociatedImage CFSGReeFFourOuterGradedQuotient
open CFSGReeFFourOuterParabolicFlag CFSGReeFFourFixedModelEquivalence
open CFSGReeFFourFixedAmbientHom
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance fixedFinite (m : ℕ) : Finite (originalModelFixed m) :=
  Finite.of_injective (fixedAmbientHom m) (fixedAmbientHom_injective m)

private theorem solvable_of_kernel_and_range {G H : Type*} [Group G] [Group H]
    (rho : G →* H) (N : Subgroup G) (hker : rho.ker=N)
    [Group.IsSolvable N] [Group.IsSolvable rho.range] : Group.IsSolvable G :=
  solvable_of_ker_le_range N.subtype rho.rangeRestrict (by
    rw [MonoidHom.ker_rangeRestrict, hker, Subgroup.range_subtype])

theorem gradedKernel_solvable (m : ℕ) : Group.IsSolvable (gradedKernel m) := by
  letI : Group.IsNilpotent (gradedKernel m) := (gradedKernel_isPGroup m).isNilpotent
  infer_instance

theorem outerParabolic_zero_solvable : Group.IsSolvable (outerParabolic 0) := by
  letI : Group.IsSolvable (gradedKernel 0) := gradedKernel_solvable 0
  letI : Group.IsSolvable (outerAssociatedHom 0).range := image_solvable
  exact solvable_of_kernel_and_range (outerAssociatedHom 0) (gradedKernel 0)
    (outerAssociatedHom_ker 0)

end SymmetricSubgroupAsymptotics.CFSGReeFFourBinaryOuterParabolicSolvable
