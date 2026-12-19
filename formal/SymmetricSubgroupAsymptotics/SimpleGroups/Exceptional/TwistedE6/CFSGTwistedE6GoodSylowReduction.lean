import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6OriginalGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourGoodSylowReduction

/-! The complete ORIGINAL twisted E6 branch leaves the good-Sylow
residual. The independent simple-index/outer-order residual is unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterTwistedE6 : CFSG.Index → Prop
  | .twistedE6 _ => False
  | i => RemainingGoodSylowIndexAfterFFour i

theorem model_goodSylow_or_remaining_after_twistedE6 (i : CFSG.Index)
    [Finite i.Model] [IsSimpleGroup i.Model] (hn : ¬ IsMulCommutative i.Model) :
    (∃ p, GoodSylowPrime i.Model p) ∨ RemainingGoodSylowIndexAfterTwistedE6 i := by
  cases i <;> try exact model_goodSylow_or_remaining_after_fFour _ hn
  case twistedE6 q hfinite hsimple =>
    letI : Finite (CFSG.Models.TwistedE6 q) := hfinite
    letI : IsSimpleGroup (CFSG.Models.TwistedE6 q) := hsimple
    exact Or.inl ⟨q.prime,CFSGTwistedE6OriginalGoodSylow.typeTwistedE6_goodSylowPrime q⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
