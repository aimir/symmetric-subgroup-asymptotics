module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourOriginalHeightTwoSpan
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourOriginalSimpleImageCoordinates
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourOriginalSeparatingCartan
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourOriginalMiddleSerreStrings

@[expose] public section

/-! Nonvanishing of the next three SAME original source images.
Single raising steps use negative Cartan weight. The double middle
step uses its already proved original lowering with coefficient one.
These are local rational-image statements, not an integral basis or
faithfulness theorem for the complete source. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourOriginalHeightThreeImages
open CFSG.Models.Chevalley CFSGFFourSerreMatrices CFSGNormTwoRootPairing
open CFSGFFourOriginalFiftyTwoFamily CFSGFFourOriginalHeightTwoSpan
open CFSGSerreSignedRootWeights
open CFSGFFourOriginalMiddleSerreStrings
local instance : DecidableEq (Roots CartanMatrix.E₆) := Classical.decEq _
local notation "A" => CartanMatrix.F₄

theorem path_seven (neg:Bool) :
    (rootVectors neg 7).val=⁅rootVector A neg 3,(rootVectors neg 5).val⁆ := by
  change dividedPower A neg 3 1 (dividedPower A neg 2 1 (rootVector A neg 1))=_
  simp only [dividedPower,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one,
    LinearMap.restrictScalars_apply,LieAlgebra.ad_apply]
  rw [path_five]

theorem path_nine (neg:Bool) :
    (rootVectors neg 9).val=⁅rootVector A neg 2,(rootVectors neg 6).val⁆ := by
  change dividedPower A neg 2 1 (dividedPower A neg 1 1 (rootVector A neg 0))=_
  simp only [dividedPower,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one,
    LinearMap.restrictScalars_apply,LieAlgebra.ad_apply]
  rw [path_six]

end SymmetricSubgroupAsymptotics.CFSGFFourOriginalHeightThreeImages
