import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3TwoNormalizerRow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3InjectiveExplicitHom
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoThreeActualNativeMatrixEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co3OriginalNormalizerTwo
open SolubleSylowNormalizerGeneration
attribute [local irreducible] Co3InjectiveExplicitHom.nativeToLiteral
  CoThreeActualNativeMatrixEquivalence.nativeToOld

theorem original [Finite CFSG.Models.MatrixGroups.Co3.Model] :
    SolubleSylowNormalizerPrime CFSG.Models.MatrixGroups.Co3.Model 2 := by
  let e : Co3TwoGroupsRelations.G ≃* CFSG.Models.MatrixGroups.Co3.Model :=
    Co3InjectiveExplicitHom.nativeToLiteral.symm.trans
      CoThreeActualNativeMatrixEquivalence.nativeToOld
  letI : Finite Co3TwoGroupsRelations.G :=
    Finite.of_equiv CFSG.Models.MatrixGroups.Co3.Model e.symm.toEquiv
  have hp : SolubleSylowNormalizerPrime Co3TwoGroupsRelations.G 2 := Co3TwoNormalizerRow.fixed
  exact @SolubleSylowNormalizerGeneration.map
    Co3TwoGroupsRelations.G CFSG.Models.MatrixGroups.Co3.Model
    (inferInstance : Group Co3TwoGroupsRelations.G)
    (inferInstance : Group CFSG.Models.MatrixGroups.Co3.Model)
    (inferInstance : Finite Co3TwoGroupsRelations.G) e 2 hp

end SymmetricSubgroupAsymptotics.Co3OriginalNormalizerTwo
