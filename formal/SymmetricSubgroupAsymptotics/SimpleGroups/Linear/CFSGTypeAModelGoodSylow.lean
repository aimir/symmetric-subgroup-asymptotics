import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeAGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.CFSGSuzukiNormalizerStep
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSemisimpleSocleChart
import SymmetricSubgroupAsymptotics.Markers.MarkedC4AschbacherGuralnickSolubleGeneration
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGClassificationTransport

/-! Exact classifier/Suzuki dispatch after the whole literal type-A
family is proved. All other actual finite simple model obligations stay
explicit; this file does not assert that those remaining cases are closed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

theorem typeA_goodSylowPrime (r : ℕ) (q : CFSG.PrimePower) (hr : 1 ≤ r) :
    GoodSylowPrime (CFSG.Models.A r q) q.prime := by
  exact CFSGTypeAGoodSylow.psl_goodSylowPrime q.Field q.prime (r+1) (by omega)

def RemainingGoodSylowIndexWithoutTypeA : CFSG.Index → Prop
  | .A _ _ _ _ => False
  | _ => True

theorem model_goodSylow_or_remaining_without_typeA
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (_hn : ¬ IsMulCommutative i.Model) :
    (∃ p,GoodSylowPrime i.Model p) ∨ RemainingGoodSylowIndexWithoutTypeA i := by
  cases i <;> try exact Or.inr trivial
  case A r q hr hs hfinite hsimple =>
    exact Or.inl ⟨q.prime,typeA_goodSylowPrime r q hr⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
