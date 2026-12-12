import SymmetricSubgroupAsymptotics.UpstreamHaradaNortonMatrixSeeds
import SymmetricSubgroupAsymptotics.HNFirstCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.HNSecondCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.MatrixSeedMonoidUnitsEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HNCheckedRowSeedUnitsEquivalence

-- Exact same existing two-generator finite-monoid units transport as ON.
-- Both matrix_eq leaves must actually pass before this source can be dispatched.
def nativeToOld : CFSG.Blueprint.NativeSporadic.HN ≃*
    CFSG.Models.MatrixGroups.HN.Model :=
  UpstreamHaradaNortonMatrixSeeds.toLiteral.trans
    (MatrixSeedMonoidUnitsEquivalence.equiv_of_decoded_eq
      5 133 CFSG.Models.MatrixGroups.HN.rows1 CFSG.Models.MatrixGroups.HN.rows2
      (CFSG.Blueprint.NativeSporadic.decode 5 133 1 UpstreamHaradaNortonMatrixSeeds.firstSeed)
      (CFSG.Blueprint.NativeSporadic.decode 5 133 1 UpstreamHaradaNortonMatrixSeeds.secondSeed)
      HNFirstCheckedRowsMatrixSpliced.matrix_eq HNSecondCheckedRowsMatrixSpliced.matrix_eq)
end SymmetricSubgroupAsymptotics.HNCheckedRowSeedUnitsEquivalence
