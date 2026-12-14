import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueBoundedSharp
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueTraceyOrdinary
import SymmetricSubgroupAsymptotics.Assembly.ActualRawMonsterPrimitiveOrdinary
import SymmetricSubgroupAsymptotics.Assembly.OriginalRawMonsterOrdinaryStep
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuTwentyFourComplete

/-! Internal actual-classifier assembly of both permutation-generator inputs.
The sole retained quantitative callback is the existing numerical21 packet.
The coarse proof and the bounded sharp proof are independent: neither uses
McIver--Neumann or an LMM conclusion. The extended classification target is
an internal construction target, not a replacement public T1 hypothesis.
This legacy consumer has no `module` header; actual upstream modules remain
unchanged in the genuine common 4.35 environment. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCataloguePermutationGeneratorInputs
open CFSGReduction

variable (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
    ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete i →
      ModelBoundsAfterMathieuTwentyFourIndexSquare i)

include remaining in
/-- Retain exactly the existing numerical callback-lifting chain. -/
theorem retained_callback (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingSufficientSimpleIndexAfterReeFFourOuter i) :
    ModelBoundsAfterReeFFourIndexSquare i := by
  have h24 := simpleIndex_callback_after_Mathieu24_complete remaining
  have h23 := simpleIndex_callback_after_Mathieu23_complete h24
  have h22 := simpleIndex_callback_after_Mathieu22_complete h23
  have h12 := simpleIndex_callback_after_Mathieu12_complete h22
  have h24square := simpleIndex_callback_after_Mathieu24_square h12
  have h23square := simpleIndex_callback_after_Mathieu23_square h24square
  have h12square := simpleIndex_callback_after_Mathieu12_square h23square
  have h11 := simpleIndex_callback_after_Mathieu11_complete h12square
  have h11square := simpleIndex_callback_after_Mathieu11_square h11
  have h22square := simpleIndex_callback_after_Mathieu22_square h11square
  exact modelBoundsAfterReeFFourSquare_of_after_Tits_square i hn
    (simpleIndex_callback_after_Tits h22square i hn hi)

include remaining in
theorem coarse (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    TraceyPermutationGeneratorInput :=
  NativeExtendedCatalogueTraceyOrdinary.traceyPermutationGeneratorInput
    (fun D _ e => ActualRawMonsterPrimitiveOrdinary.genRank_le_ceiling D e)
    (fun J _ _ block _ D _ e => OriginalRawMonsterOrdinaryStep.genRank_le_ceiling J block D e)
    (retained_callback remaining) hclass

/-- Both fields are proved internally; no coarse or sharp input is supplied. -/
def inputBundle (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    TraceyPublished2018PermutationInputBundle where
  coarse := coarse remaining hclass
  boundedSharp := NativeExtendedCatalogueBoundedSharp.boundedSharp_proved hclass

include remaining in
theorem mcIverNeumann (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    McIverNeumannPermutationGeneratorBound :=
  (inputBundle remaining hclass).mcIverNeumann

end SymmetricSubgroupAsymptotics.NativeExtendedCataloguePermutationGeneratorInputs
