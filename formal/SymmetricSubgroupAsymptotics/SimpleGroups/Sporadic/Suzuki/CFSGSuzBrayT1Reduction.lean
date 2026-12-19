import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSporadicBinaryFramesT1Reduction
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGOddRotationBinaryFrames
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzOddRotationBrayMatrixIdentities

/-! Successor removing ONLY Suz from the remaining Good-Sylow callback.
The actual positive whole-matrix identities are imported by its native
consumer, not supplied to this endpoint. Three published bundles and the
independent numerical simple-index callback remain explicit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterSuzBray (i : CFSG.Index) : Prop :=
  RemainingGoodSylowIndexAfterBinaryFrames i ∧ i ≠ .sporadic .suz

end SymmetricSubgroupAsymptotics.CFSGReduction
