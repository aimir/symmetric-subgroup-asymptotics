module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1TwoGroupsRelations
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co1FixedNameBridge
open TauCeti
private def nameEquivRow (s : SporadicName) (P : GroupPresentation)
    (h : s.presentation = P) : s.Group ≃* P.Group := by
  change s.presentation.Group ≃* P.Group
  rw [h]
def fixedToName : Co1TwoGroupsRelations.G ≃* SporadicName.Co1.Group :=
  (nameEquivRow .Co1 Sporadic.co1Presentation rfl).symm
end SymmetricSubgroupAsymptotics.Co1FixedNameBridge
