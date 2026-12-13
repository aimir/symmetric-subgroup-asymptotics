import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyTwoNormalizerRow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyFixedNameNormalizerBridge
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyActualClassifiedOldEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LyOriginalNormalizerTwo
open SolubleSylowNormalizerGeneration
attribute [local irreducible] LyFixedNameNormalizerBridge.fixedToName
  LyActualClassifiedOldEquivalence.actualEquivOld

theorem original [Finite CFSG.Models.MatrixGroups.Ly.Model] :
    SolubleSylowNormalizerPrime CFSG.Models.MatrixGroups.Ly.Model 2 := by
  let e : LyTwoGroupsRelations.G ≃* CFSG.Models.MatrixGroups.Ly.Model :=
    LyFixedNameNormalizerBridge.fixedToName.trans LyActualClassifiedOldEquivalence.actualEquivOld
  letI : Finite LyTwoGroupsRelations.G :=
    Finite.of_equiv CFSG.Models.MatrixGroups.Ly.Model e.symm.toEquiv
  have hp : SolubleSylowNormalizerPrime LyTwoGroupsRelations.G 2 := LyTwoNormalizerRow.fixed
  exact @SolubleSylowNormalizerGeneration.map LyTwoGroupsRelations.G CFSG.Models.MatrixGroups.Ly.Model
    (inferInstance : Group LyTwoGroupsRelations.G)
    (inferInstance : Group CFSG.Models.MatrixGroups.Ly.Model)
    (inferInstance : Finite LyTwoGroupsRelations.G) e 2 hp

end SymmetricSubgroupAsymptotics.LyOriginalNormalizerTwo
