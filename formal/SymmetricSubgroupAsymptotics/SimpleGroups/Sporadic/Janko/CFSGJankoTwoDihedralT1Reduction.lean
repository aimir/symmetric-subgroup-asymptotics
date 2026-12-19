import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzBrayT1Reduction
import SymmetricSubgroupAsymptotics.GroupTheory.BoundedSharpJankoTwoHeisenbergSingerCompleteCFSG
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoBinaryRecoveryMatrixEquality
import SymmetricSubgroupAsymptotics.GroupTheory.InvertingBinaryCyclicJoin

/-! Successor removes ONLY J2 from Good13. Three published bundles, the
original CFSG classification input, and the numerical21 callback are unchanged.
The J2 recovery is supplied internally by whole-matrix certificates, with
inherited simplicity on the exact OLD presentation carrier. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterJankoTwoDihedral (i : CFSG.Index) : Prop :=
  RemainingGoodSylowIndexAfterSuzBray i ∧ i ≠ .sporadic .j2

end SymmetricSubgroupAsymptotics.CFSGReduction
