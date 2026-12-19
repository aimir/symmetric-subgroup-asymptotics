module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreRootLoweringComparison
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourOriginalHeightThreeRaising

@[expose] public section

/-! A first non-defining source root identity at the next height.
The two original paths E1(v9) and E0(v8) agree because they have the
same positive H1 weight and the same F1 lowering. This demonstrates
the sparse source-height comparison without any matrix pullback. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGFFourOriginalFirstLoweringComparison
open CFSG.Models.Chevalley CFSGSerreSignedRootWeights CFSGSerreRootLoweringComparison
open CFSGFFourOriginalFiftyTwoFamily CFSGFFourOriginalHeightThreeImages
open CFSGFFourOriginalHeightThreeRaising
local notation "A" => CartanMatrix.F₄

theorem path_twelve (neg:Bool) :
    (rootVectors neg 12).val=⁅rootVector A neg 0,(rootVectors neg 8).val⁆ := by
  change dividedPower A neg 0 1 (rootVectors neg 8).val=_
  simp [dividedPower]

private theorem weight_nine (neg:Bool) :
    ⁅coroot A neg 1,(rootVectors neg 9).val⁆=(-1:ℚ) • (rootVectors neg 9).val := by
  have hc:simpleWeight (1:Fin 4) (9:Fin 24)= -1:=by decide +kernel
  simpa only [hc,Int.cast_neg,Int.cast_one] using rootVectors_weight neg 1 9

end SymmetricSubgroupAsymptotics.CFSGFFourOriginalFirstLoweringComparison
