import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.FiveNormalizerPresentationRows
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.CFSGHeldTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoFourTauCetiPresentationEquiv
import CFSG.Sporadic.Bridge.HeSurj
import CFSG.Sporadic.Bridge.J4Surj
import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HeldJankoFourOriginalNativeNormalizerEquivalences
open TauCeti


def held : CFSG.Models.Presentations.He.Model ≃* CFSG.Blueprint.NativeSporadic.He :=
  CFSGHeldTauCetiPresentationEquiv.oldEquivTauCeti.trans
    (((Classical.choice CFSG.Sporadic.Bridge.He.nonempty_mulEquiv).trans
      FiveNormalizerPresentationRows.held).symm)

def j4 : CFSG.Models.Presentations.J4.Model ≃* CFSG.Blueprint.NativeSporadic.J4 :=
  CFSGJankoFourTauCetiPresentationEquiv.oldEquivTauCeti.trans
    (((Classical.choice CFSG.Sporadic.Bridge.J4.nonempty_mulEquiv).trans
      FiveNormalizerPresentationRows.j4).symm)
end SymmetricSubgroupAsymptotics.HeldJankoFourOriginalNativeNormalizerEquivalences
