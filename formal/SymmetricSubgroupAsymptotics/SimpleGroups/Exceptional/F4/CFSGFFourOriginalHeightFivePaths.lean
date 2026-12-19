module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreFiniteRootActionTable
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourOriginalFirstLoweringComparison
public import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSerreDividedPowers

@[expose] public section

/-! The three genuine parent paths into height five, including the
coefficient two supplied by the original divided-power multiplication
law. A first new lowering is installed by the shared coefficient-table
path theorem; no original basis or representation premise is used. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourOriginalHeightFivePaths
open CFSG.Models.Chevalley CFSGSerreSignedRootWeights CFSGSerreFiniteRootActionTable
open CFSGSerreDividedPowers CFSGFFourOriginalFiftyTwoFamily
open CFSGFFourOriginalFirstLoweringComparison
local notation "A" => CartanMatrix.F₄
local notation "L" => RationalLie A

theorem path_thirteen (neg:Bool) :
    (rootVectors neg 13).val=⁅rootVector A neg 2,(rootVectors neg 10).val⁆ := by
  change dividedPower A neg 2 1 (rootVectors neg 10).val=_
  simp [dividedPower]

theorem path_fourteen (neg:Bool) :
    (rootVectors neg 14).val=⁅rootVector A neg 3,(rootVectors neg 12).val⁆ := by
  change dividedPower A neg 3 1 (rootVectors neg 12).val=_
  simp [dividedPower]

theorem raising_zero_twelve (neg:Bool) :
    ⁅rootVector A neg 0,(rootVectors neg 12).val⁆=(2:ℚ) • (rootVectors neg 15).val := by
  have h:=congrArg (fun D:Module.End ℤ L=>D (rootVectors neg 8).val)
    (dividedPower_mul A neg 0 1 1)
  change dividedPower A neg 0 1 (dividedPower A neg 0 1 (rootVectors neg 8).val)=
    (2:ℕ) • dividedPower A neg 0 2 (rootVectors neg 8).val at h
  have h1:∀z:L,dividedPower A neg 0 1 z=⁅rootVector A neg 0,z⁆:=by
    intro z
    simp [dividedPower]
  simp only [h1] at h
  change ⁅rootVector A neg 0,⁅rootVector A neg 0,(rootVectors neg 8).val⁆⁆=
    (2:ℕ) • (rootVectors neg 15).val at h
  rw [←path_twelve] at h
  simpa only [two_smul] using h

end SymmetricSubgroupAsymptotics.CFSGFFourOriginalHeightFivePaths
