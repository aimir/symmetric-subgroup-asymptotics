import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.CFSGTwistedAUnitaryGoodSylowReduction
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoGoodSylowReduction

/-! Remove the complete twisted-A branch while preserving all previously
proved alternating, G2, exceptional-E, classical and Suzuki reductions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterUnitary : CFSG.Index → Prop
  | .twistedA _ _ _ _ => False
  | i => RemainingGoodSylowIndexWithoutClassicalSuzukiEAlternatingTwistedA2AndG2 i

theorem model_goodSylow_or_remaining_after_unitary (i : CFSG.Index)
    [Finite i.Model] [IsSimpleGroup i.Model] (hn : ¬ IsMulCommutative i.Model) :
    (∃ p, GoodSylowPrime i.Model p) ∨ RemainingGoodSylowIndexAfterUnitary i := by
  cases i <;>
    try exact model_goodSylow_or_remaining_without_classical_suzuki_E_alternating_twistedA2_G2 _ hn
  case twistedA r q hr hsmall hfinite hsimple =>
    exact Or.inl ⟨q.prime, twistedA_goodSylowPrime r hr q hsmall⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
