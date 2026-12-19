import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeG2.CFSGReeGTwoOriginalGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6GoodSylowReduction

/-! The actual original ReeG2 branch leaves the good-Sylow residual.
Its independent simple-index/outer-order obligations are not removed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterReeGTwo : CFSG.Index → Prop
  | .reeG2 _ _ => False
  | i => RemainingGoodSylowIndexAfterTwistedE6 i

theorem model_goodSylow_or_remaining_after_ReeGTwo (i : CFSG.Index)
    [Finite i.Model] [IsSimpleGroup i.Model] (hn : ¬ IsMulCommutative i.Model) :
    (∃ p, GoodSylowPrime i.Model p) ∨ RemainingGoodSylowIndexAfterReeGTwo i := by
  cases i <;> try exact model_goodSylow_or_remaining_after_twistedE6 _ hn
  case reeG2 m hm hfinite hsimple =>
    letI : Finite (CFSG.Models.ReeG2 m) := hfinite
    letI : IsSimpleGroup (CFSG.Models.ReeG2 m) := hsimple
    exact Or.inl ⟨3,CFSGReeGTwoOriginalGoodSylow.reeGTwo_goodSylowPrime m hm⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
