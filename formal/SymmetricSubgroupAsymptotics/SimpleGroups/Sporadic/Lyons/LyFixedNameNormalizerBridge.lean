module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyTwoGroupsRelations
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LyFixedNameNormalizerBridge
open TauCeti
private def nameEquivRow (s : SporadicName) (P : GroupPresentation)
    (h : s.presentation = P) : s.Group ≃* P.Group := by
  change s.presentation.Group ≃* P.Group
  rw [h]
def fixedToName : LyTwoGroupsRelations.G ≃* SporadicName.Ly.Group :=
  (nameEquivRow .Ly Sporadic.Lyons.presentation rfl).symm
end SymmetricSubgroupAsymptotics.LyFixedNameNormalizerBridge
