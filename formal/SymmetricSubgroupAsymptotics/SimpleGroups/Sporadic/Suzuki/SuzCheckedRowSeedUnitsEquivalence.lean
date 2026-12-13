import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzFirstCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzSecondCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.MatrixSeedMonoidUnitsEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SuzCheckedRowSeedUnitsEquivalence
open CFSG.Blueprint.NativeSporadic UpstreamSuzMatrixSeeds
def nativeToOld : Suz ≃* CFSG.Models.MatrixGroups.Suz.Model :=
  toLiteral.trans (MatrixSeedMonoidUnitsEquivalence.equiv_of_decoded_eq
    3 64 CFSG.Models.MatrixGroups.Suz.rows1 CFSG.Models.MatrixGroups.Suz.rows2
    (decode 3 64 1 firstSeed) (decode 3 64 1 secondSeed)
    SuzFirstCheckedRowsMatrixSpliced.matrix_eq SuzSecondCheckedRowsMatrixSpliced.matrix_eq)
end SymmetricSubgroupAsymptotics.SuzCheckedRowSeedUnitsEquivalence
