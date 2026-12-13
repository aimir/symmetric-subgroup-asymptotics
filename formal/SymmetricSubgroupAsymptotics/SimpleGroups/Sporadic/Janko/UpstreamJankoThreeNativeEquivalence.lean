module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.UpstreamSporadicPresentationRows
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import CFSG.Sporadic.Bridge.J3Surj

public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamJankoThreeNativeEquivalence
open TauCeti UpstreamSporadicPresentationRows

private def nameEquivRow (s : SporadicName) (P : GroupPresentation)
    (h : s.presentation = P) : s.Group ≃* P.Group := by
  change s.presentation.Group ≃* P.Group
  rw [h]

/-- The actual native J3 carrier maps to the literal old rows via the complete
upstream native-to-TauCeti equivalence and the checked arity transport. -/
def j3 : CFSG.Blueprint.NativeSporadic.J3 ≃* J3.LiteralGroup :=
  ((Classical.choice CFSG.Sporadic.Bridge.J3.nonempty_mulEquiv).trans
    (nameEquivRow .J3 Sporadic.j3Presentation rfl)).trans
      J3.literalEquivTauCeti.symm

end SymmetricSubgroupAsymptotics.UpstreamJankoThreeNativeEquivalence
