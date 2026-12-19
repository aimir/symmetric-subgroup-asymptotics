import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuTwentyFourGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwentyFourActualIndexSquare

/-! M24's least-index square is supplied by the literal24-action and generic
successor-degree transfer theorem. The remaining numerical M24 payload is
outer-only. The21-sporadic good-Sylow guard, all other numerical scopes,
and four published bundles remain explicit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction
open PrimitiveSocleRawStructure

def ModelBoundsAfterMathieuTwentyFourIndexSquare : CFSG.Index → Prop
  | .sporadic .m24 => ∀ ell : ℕ, LeastProperIndex CFSG.Models.Presentations.M24.Model ell →
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.Presentations.M24.Model))
  | i => ModelBoundsAfterMathieuTwentyThreeIndexSquare i

theorem modelBoundsAfterMathieu23Square_of_after_Mathieu24_square
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (h : ModelBoundsAfterMathieuTwentyFourIndexSquare i) :
    ModelBoundsAfterMathieuTwentyThreeIndexSquare i := by
  cases i <;> try exact h
  case sporadic s hfinite hsimple =>
    cases s <;> try exact h
    case m24 =>
      letI : Finite CFSG.Models.Presentations.M24.Model := hfinite
      letI : IsSimpleGroup CFSG.Models.Presentations.M24.Model := hsimple
      intro ell hell
      exact ⟨CFSGMathieuTwentyFourActualIndexSquare.index_square ell hell, h ell hell⟩

theorem simpleIndex_callback_after_Mathieu24_square
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterMathieuEleven i →
        ModelBoundsAfterMathieuTwentyFourIndexSquare i)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingSufficientSimpleIndexAfterMathieuEleven i) :
    ModelBoundsAfterMathieuTwentyThreeIndexSquare i :=
  modelBoundsAfterMathieu23Square_of_after_Mathieu24_square i (remaining i hn hi)

end SymmetricSubgroupAsymptotics.CFSGReduction
