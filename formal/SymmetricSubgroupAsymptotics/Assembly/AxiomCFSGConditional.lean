import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinalCarrierExhaustion
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-! Conditional adapter for exactly AxiomMath/CFSG's upstream statement.
No project catalogue, carrier-recognition or generation premise is supplied.
The classification theorem itself remains explicit in this scoped lane. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

def classification (hCFSG : TauCeti.ClassificationStatement.{0}) :
    CFSGCatalogueWithNativeGTwoFFour.Classification where
  classify := by
    intro G _ _ _ hn
    obtain ⟨i, ⟨e⟩⟩ := hCFSG G
    exact NativeFinalCarrierExhaustion.of_actual_index hn i e

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
