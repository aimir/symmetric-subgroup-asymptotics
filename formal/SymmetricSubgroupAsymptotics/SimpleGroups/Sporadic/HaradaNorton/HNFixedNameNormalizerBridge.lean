module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNTwoGroupsRelations
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HNFixedNameNormalizerBridge
open TauCeti
private def nameEquivRow (s : SporadicName) (P : GroupPresentation)
    (h : s.presentation = P) : s.Group ≃* P.Group := by
  change s.presentation.Group ≃* P.Group
  rw [h]
def fixedToName : HNTwoGroupsRelations.G ≃* SporadicName.HN.Group :=
  (nameEquivRow .HN Sporadic.hnPresentation rfl).symm
end SymmetricSubgroupAsymptotics.HNFixedNameNormalizerBridge
