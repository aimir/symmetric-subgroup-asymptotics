module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.UpstreamSporadicPresentationRows
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import CFSG.Sporadic.Bridge.J4Surj
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoFourOuterNarrow
import all CFSG.Blueprint.NativeSporadic

public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamJankoFourNativeEquivalence
open TauCeti UpstreamSporadicPresentationRows

private def nameEquivRow (s : SporadicName) (P : GroupPresentation)
    (h : s.presentation = P) : s.Group ≃* P.Group := by
  change s.presentation.Group ≃* P.Group
  rw [h]

def j4 : CFSG.Blueprint.NativeSporadic.J4 ≃* J4.LiteralGroup :=
  ((Classical.choice CFSG.Sporadic.Bridge.J4.nonempty_mulEquiv).trans
    (nameEquivRow .J4 Sporadic.j4Presentation rfl)).trans
      J4.literalEquivTauCeti.symm

theorem outer_card_eq_one :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer
      CFSG.Blueprint.NativeSporadic.J4) = 1 :=
  -- `CFSG.AGLEmbedding.card_outer_J4`, copied with J4-only imports (its module reaches the O'Nan
  -- data modules, which exceed the compiler wall limit); changed 2026-12-06.
  JankoFourOuterNarrow.card_outer_J4

end SymmetricSubgroupAsymptotics.UpstreamJankoFourNativeEquivalence
