import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Tits.CFSGSevenTargetsTitsComplete
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwentyTwoActualIndexSquare

/-! The actual M22 least-index square is supplied internally. Its SAME
remaining sporadic tag now asks only for the sufficient outer budget.
All good-Sylow obligations and four published bundles remain explicit;
this is not a CFSG-only T1 endpoint. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction
open PrimitiveSocleRawStructure

def ModelBoundsAfterMathieuTwentyTwoIndexSquare : CFSG.Index → Prop
  | .sporadic .m22 => ∀ ell : ℕ, LeastProperIndex CFSG.Models.Mathieu22 ell →
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.Mathieu22))
  | i => ModelBoundsAfterTitsIndexSquare i

theorem modelBoundsAfterTitsSquare_of_after_Mathieu22_square
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (h : ModelBoundsAfterMathieuTwentyTwoIndexSquare i) :
    ModelBoundsAfterTitsIndexSquare i := by
  cases i <;> try exact h
  case sporadic s hfinite hsimple =>
    cases s <;> try exact h
    case m22 =>
      letI : Finite CFSG.Models.Mathieu22 := hfinite
      letI : IsSimpleGroup CFSG.Models.Mathieu22 := hsimple
      intro ell hell
      exact ⟨CFSGMathieuTwentyTwoActualIndexSquare.index_square ell hell,h ell hell⟩

theorem simpleIndex_callback_after_Mathieu22_square
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterTits i →
        ModelBoundsAfterMathieuTwentyTwoIndexSquare i)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingSufficientSimpleIndexAfterTits i) :
    ModelBoundsAfterTitsIndexSquare i :=
  modelBoundsAfterTitsSquare_of_after_Mathieu22_square i (remaining i hn hi)

end SymmetricSubgroupAsymptotics.CFSGReduction
