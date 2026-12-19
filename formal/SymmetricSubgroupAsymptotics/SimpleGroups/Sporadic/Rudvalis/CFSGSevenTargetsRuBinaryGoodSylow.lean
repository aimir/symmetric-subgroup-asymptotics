import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuTwentyFourComplete
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGTwoBinaryPowerGenerators
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.CFSGRuBinaryMatrixPowerIdentities

/-! Only the original Ru good-Sylow tag is discharged here, using actual
whole-matrix binary-power certificates and pinned CFSG. The numerical
guard/payload after M24, four published bundles, and all other remaining
good-Sylow obligations are retained. No power/capacity premise is added. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterRuBinary (i : CFSG.Index) : Prop :=
  RemainingGoodSylowIndexAfterMathieuTwentyFour i ∧ i ≠ .sporadic .ru

end SymmetricSubgroupAsymptotics.CFSGReduction
