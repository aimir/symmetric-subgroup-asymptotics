module
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FiveNormalizerPresentationRows
open TauCeti
private def nameEquivRow (s : SporadicName) (P : GroupPresentation)
    (h : s.presentation = P) : s.Group ≃* P.Group := by
  change s.presentation.Group ≃* P.Group
  rw [h]
def held : SporadicName.He.Group ≃* Sporadic.hePresentation.Group :=
  nameEquivRow .He Sporadic.hePresentation rfl
def j4 : SporadicName.J4.Group ≃* Sporadic.j4Presentation.Group :=
  nameEquivRow .J4 Sporadic.j4Presentation rfl
end SymmetricSubgroupAsymptotics.FiveNormalizerPresentationRows
