import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi22ActualNativeOfSourceSimple
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi22NativeOldCentralCore
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFour
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi22ActualOldOfSourceSimple
open CFSGCatalogueWithNativeGTwoFFour
/-- Uses only the simplicity already available in RemainingCarrierBridges. -/
def actualEquivOld [IsSimpleGroup TauCeti.SporadicName.Fi22.Group] :
    TauCeti.SporadicName.Fi22.Group ≃* CFSG.Models.Fischer22 :=
  Fi22ActualNativeOfSourceSimple.actualToNative.trans Fi22NativeOldCentralCore.nativeToOld

def witness [IsSimpleGroup TauCeti.SporadicName.Fi22.Group] :
    ModelWitness TauCeti.SporadicName.Fi22.Group := by
  let j : CFSG.Index := .sporadic .fi22
  have hj : j ≠ .sporadic .monster := by dsimp only [j]; intro he; cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change TauCeti.SporadicName.Fi22.Group ≃* CFSG.Models.Fischer22
  exact actualEquivOld
end SymmetricSubgroupAsymptotics.Fi22ActualOldOfSourceSimple
