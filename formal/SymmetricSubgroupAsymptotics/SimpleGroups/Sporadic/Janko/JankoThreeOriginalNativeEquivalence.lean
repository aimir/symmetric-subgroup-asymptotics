import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoThreeTauCetiPresentationEquiv
import CFSG.Sporadic.Bridge.J3Surj
import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoThreeOriginalNativeEquivalence
open TauCeti

private theorem fixed_presentation_eq : SporadicName.J3.presentation = Sporadic.j3Presentation := rfl

private def fixedRow : SporadicName.J3.Group ≃* Sporadic.j3Presentation.Group := by
  change SporadicName.J3.presentation.Group ≃* Sporadic.j3Presentation.Group
  rw [fixed_presentation_eq]

def equiv : CFSG.Models.Presentations.J3.Model ≃* CFSG.Blueprint.NativeSporadic.J3 :=
  (CFSGJankoThreeTauCetiPresentationEquiv.oldEquivTauCeti.trans fixedRow.symm).trans
    (Classical.choice CFSG.Sporadic.Bridge.J3.nonempty_mulEquiv).symm

end SymmetricSubgroupAsymptotics.JankoThreeOriginalNativeEquivalence
end
