import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyFirstCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LySecondCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.MatrixSeedMonoidUnitsEquivalence
import CFSG.Blueprint.NativeSporadic
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LyCheckedRowSeedUnitsEquivalence
open CFSG.Blueprint.NativeSporadic UpstreamLyonsMatrixSeeds

-- Exact construction from the original guarded terminal Units emitter.
-- Matrix evidence comes only from the bounded owner-aware Spliced terminals.
def nativeToOld : Ly ≃* CFSG.Models.MatrixGroups.Ly.Model :=
  toLiteral.trans (MatrixSeedMonoidUnitsEquivalence.equiv_of_decoded_eq
    5 111 CFSG.Models.MatrixGroups.Ly.rows1 CFSG.Models.MatrixGroups.Ly.rows2
    (decode 5 111 1 firstSeed) (decode 5 111 1 secondSeed)
    LyFirstCheckedRowsMatrixSpliced.matrix_eq LySecondCheckedRowsMatrixSpliced.matrix_eq)

end SymmetricSubgroupAsymptotics.LyCheckedRowSeedUnitsEquivalence
