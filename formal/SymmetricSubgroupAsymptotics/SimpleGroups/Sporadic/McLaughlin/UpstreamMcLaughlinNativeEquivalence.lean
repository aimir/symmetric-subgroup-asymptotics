module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.UpstreamSporadicPresentationRows
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import CFSG.Sporadic.Presentation.McLExact

public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamMcLaughlinNativeEquivalence
open TauCeti UpstreamSporadicPresentationRows

private def nameEquivRow (s : SporadicName) (P : GroupPresentation)
    (h : s.presentation = P) : s.Group ≃* P.Group := by
  change s.presentation.Group ≃* P.Group
  -- Lean 4.35: `rw [h]` already closes this goal, so `h` is substituted instead.
  subst h
  exact MulEquiv.refl _

def equiv : CFSG.Blueprint.NativeSporadic.McL ≃* McL.LiteralGroup :=
  ((Classical.choice CFSG.Sporadic.Bridge.McL.nonempty_mulEquiv).trans
    (nameEquivRow .McL Sporadic.mclPresentation rfl)).trans McL.literalEquivTauCeti.symm

end SymmetricSubgroupAsymptotics.UpstreamMcLaughlinNativeEquivalence
