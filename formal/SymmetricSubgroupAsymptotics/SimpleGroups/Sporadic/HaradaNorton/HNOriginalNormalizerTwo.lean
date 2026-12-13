import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNTwoNormalizerRow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNFixedNameNormalizerBridge
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNActualClassifiedOldEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HNOriginalNormalizerTwo
open SolubleSylowNormalizerGeneration
attribute [local irreducible] HNFixedNameNormalizerBridge.fixedToName
  HNActualClassifiedOldEquivalence.actualEquivOld

theorem original [Finite CFSG.Models.MatrixGroups.HN.Model] :
    SolubleSylowNormalizerPrime CFSG.Models.MatrixGroups.HN.Model 2 := by
  let e : HNTwoGroupsRelations.G ≃* CFSG.Models.MatrixGroups.HN.Model :=
    HNFixedNameNormalizerBridge.fixedToName.trans HNActualClassifiedOldEquivalence.actualEquivOld
  letI : Finite HNTwoGroupsRelations.G :=
    Finite.of_equiv CFSG.Models.MatrixGroups.HN.Model e.symm.toEquiv
  have hp : SolubleSylowNormalizerPrime HNTwoGroupsRelations.G 2 := HNTwoNormalizerRow.fixed
  exact @SolubleSylowNormalizerGeneration.map HNTwoGroupsRelations.G CFSG.Models.MatrixGroups.HN.Model
    (inferInstance : Group HNTwoGroupsRelations.G)
    (inferInstance : Group CFSG.Models.MatrixGroups.HN.Model)
    (inferInstance : Finite HNTwoGroupsRelations.G) e 2 hp

end SymmetricSubgroupAsymptotics.HNOriginalNormalizerTwo
