import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.CFSGSevenTargetsRuBinaryGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.CFSGONBinaryMatrixPowerIdentities

/-! SOURCE ONLY until the full original ON matrix proofs and native leaf pass.
This proposed successor removes only ON's good-Sylow tag after Ru. The
numerical guard/payload after M24 and four published bundles stay unchanged.
No whole-power or capacity hypothesis is added to the endpoint. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterONBinary (i : CFSG.Index) : Prop :=
  RemainingGoodSylowIndexAfterRuBinary i ∧ i ≠ .sporadic .onan

end SymmetricSubgroupAsymptotics.CFSGReduction
