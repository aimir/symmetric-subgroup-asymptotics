import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1FirstCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1SecondCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.MatrixSeedMonoidUnitsEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co1CheckedRowSeedUnitsEquivalence
open CFSG.Blueprint.NativeSporadic UpstreamCoOneMatrixSeeds
def nativeToOld : Co1 ≃* CFSG.Models.MatrixGroups.Co1.Model :=
  toLiteral.trans (MatrixSeedMonoidUnitsEquivalence.equiv_of_decoded_eq
    2 24 CFSG.Models.MatrixGroups.Co1.rows1 CFSG.Models.MatrixGroups.Co1.rows2
    (decode 2 24 1 firstSeed) (decode 2 24 1 secondSeed)
    Co1FirstCheckedRowsMatrixSpliced.matrix_eq Co1SecondCheckedRowsMatrixSpliced.matrix_eq)
end SymmetricSubgroupAsymptotics.Co1CheckedRowSeedUnitsEquivalence
