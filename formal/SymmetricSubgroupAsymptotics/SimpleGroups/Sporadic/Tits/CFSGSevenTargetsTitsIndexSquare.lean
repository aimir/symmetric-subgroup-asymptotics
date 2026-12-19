import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGSevenTargetsReeFFourGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourIndexSquareSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourCompleteSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Tits.CFSGTitsOriginalIndexSquare

/-! The actual Tits least-index square is proved. Its remaining numerical
payload asks only for the outer-order budget; all other explicit inputs
are retained. This does not prove CFSG-only T1. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction
open PrimitiveSocleRawStructure

def ModelBoundsAfterTitsIndexSquare : CFSG.Index → Prop
  | .tits => ∀ ell : ℕ, LeastProperIndex CFSG.Models.Tits ell →
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.Tits))
  | i => ModelBoundsAfterReeFFourIndexSquare i

theorem modelBoundsAfterReeFFourSquare_of_after_Tits_square
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (h : ModelBoundsAfterTitsIndexSquare i) :
    ModelBoundsAfterReeFFourIndexSquare i := by
  cases i <;> try exact h
  case tits hfinite hsimple =>
    letI : Finite CFSG.Models.Tits := hfinite
    letI : IsSimpleGroup CFSG.Models.Tits := hsimple
    intro ell hell
    exact ⟨CFSGTitsOriginalIndexSquare.index_square hn ell hell, h ell hell⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
