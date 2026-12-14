module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoOneOriginalLiteralRowFacet
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import CFSG.Sporadic.Bridge.J1

public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamJankoOneNativeEquivalence
open TauCeti JankoOneOriginalLiteralRowFacet

private def nameEquivRow (s : SporadicName) (P : GroupPresentation)
    (h : s.presentation = P) : s.Group ≃* P.Group := by
  change s.presentation.Group ≃* P.Group
  rw [h]

def j1 : CFSG.Blueprint.NativeSporadic.J1 ≃* J1.LiteralGroup :=
  ((Classical.choice CFSG.Sporadic.Bridge.J1.nonempty_mulEquiv).trans
    (nameEquivRow .J1 Sporadic.j1Presentation rfl)).trans
      J1.literalEquivTauCeti.symm

end SymmetricSubgroupAsymptotics.UpstreamJankoOneNativeEquivalence
