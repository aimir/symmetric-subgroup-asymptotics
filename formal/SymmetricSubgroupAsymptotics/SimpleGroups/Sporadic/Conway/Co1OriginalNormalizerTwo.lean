import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1TwoNormalizerRow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1FixedNameBridge
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1ActualClassifiedOldEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co1OriginalNormalizerTwo
open SolubleSylowNormalizerGeneration
attribute [local irreducible] Co1FixedNameBridge.fixedToName
  Co1ActualClassifiedOldEquivalence.actualEquivOld
/-- The exact old callback carrier, with only its already inherited finite instance. -/
theorem original [Finite CFSG.Models.MatrixGroups.Co1.Model] :
    SolubleSylowNormalizerPrime CFSG.Models.MatrixGroups.Co1.Model 2 := by
  let e : Co1TwoGroupsRelations.G ≃* CFSG.Models.MatrixGroups.Co1.Model :=
    Co1FixedNameBridge.fixedToName.trans Co1ActualClassifiedOldEquivalence.actualEquivOld
  letI : Finite Co1TwoGroupsRelations.G :=
    Finite.of_equiv CFSG.Models.MatrixGroups.Co1.Model e.symm.toEquiv
  have hp : SolubleSylowNormalizerPrime Co1TwoGroupsRelations.G 2 :=
    Co1TwoNormalizerRow.fixed
  exact @SolubleSylowNormalizerGeneration.map
    Co1TwoGroupsRelations.G CFSG.Models.MatrixGroups.Co1.Model
    (inferInstance : Group Co1TwoGroupsRelations.G)
    (inferInstance : Group CFSG.Models.MatrixGroups.Co1.Model)
    (inferInstance : Finite Co1TwoGroupsRelations.G) e 2 hp
end SymmetricSubgroupAsymptotics.Co1OriginalNormalizerTwo
