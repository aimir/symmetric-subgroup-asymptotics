module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryAdmissibleIndexSquare
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGExceptionalSufficientSimpleIndexReduction

@[expose] public section

/-! After the proved unitary index squares, that residual branch asks
only for its outer-order budget. Other remaining model bounds stay
explicit and unchanged. This is not a completed CFSG reduction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction
open PrimitiveSocleRawStructure CFSGTwistedAUnitaryCoordinates

def ModelBoundsAfterUnitarySquare : CFSG.Index → Prop
  | .twistedA r q _ _ => ∀ ell : ℕ, LeastProperIndex (CFSG.Models.TwistedA r q) ell →
      SufficientOuterOrderBudget ell (Nat.card (Outer (CFSG.Models.TwistedA r q)))
  | i => ModelSufficientSimpleIndexBounds i

theorem modelSufficientSimpleIndexBounds_of_after_unitary_square (i : CFSG.Index)
    (h : ModelBoundsAfterUnitarySquare i) : ModelSufficientSimpleIndexBounds i := by
  cases i <;> try exact h
  case twistedA r q hr hsmall =>
    intro ell hell
    exact ⟨twistedA_admissible_leastIndex_square_lt r hr q hsmall ell hell, h ell hell⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
