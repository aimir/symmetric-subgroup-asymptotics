import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.CFSGSevenTargetsONBinaryGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGPrimitiveSubquadraticCount
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGUniformPrimitiveWreathFamilyCount
import SymmetricSubgroupAsymptotics.Counting.LabelledTransitiveBlockCodeCardinality
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoOneBinaryFrameGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGYBinaryDerivedFrames

/-! Two concrete binary frames generate the original J1 presentation and
all four pinned Y-derived simple sections. This removes precisely these
five tags from the good-Sylow callback. The three published bundles and
the independent numerical simple-index callback remain explicit inputs.
This is not a CFSG-only proof of T1. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterBinaryFrames (i : CFSG.Index) : Prop :=
  RemainingGoodSylowIndexAfterONBinary i ∧ i ≠ .sporadic .j1 ∧
    i ≠ .sporadic .fi22 ∧ i ≠ .sporadic .fi23 ∧
    i ≠ .sporadic .fi24Prime ∧ i ≠ .sporadic .babyMonster

end SymmetricSubgroupAsymptotics.CFSGReduction
