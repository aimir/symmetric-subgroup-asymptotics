module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.UpstreamSporadicPresentationRows
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import CFSG.Sporadic.Bridge.HSSurj

public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamHigmanSimsNativeEquivalence
open TauCeti UpstreamSporadicPresentationRows

private def nameEquivRow (s : SporadicName) (P : GroupPresentation)
    (h : s.presentation = P) : s.Group ≃* P.Group := by
  change s.presentation.Group ≃* P.Group
  rw [h]

def equiv : CFSG.Blueprint.NativeSporadic.HS ≃* HS.LiteralGroup :=
  ((Classical.choice CFSG.Sporadic.Bridge.HS.nonempty_mulEquiv).trans
    (nameEquivRow .HS Sporadic.hsPresentation rfl)).trans HS.literalEquivTauCeti.symm

end SymmetricSubgroupAsymptotics.UpstreamHigmanSimsNativeEquivalence
