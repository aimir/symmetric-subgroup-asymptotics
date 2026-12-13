import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanFirstCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanSecondCheckedRowsMatrixSpliced
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.MatrixSeedMonoidUnitsEquivalence
import CFSG.Blueprint.NativeSporadic
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ONanCheckedRowSeedUnitsEquivalence
open CFSG.Blueprint.NativeSporadic UpstreamONanMatrixSeeds

-- Exact construction from the original guarded terminal Units emitter.
-- Matrix evidence comes only from the bounded owner-aware Spliced terminals.
def nativeToOld : ON ≃* CFSG.Models.MatrixGroups.ON.Model :=
  toLiteral.trans (MatrixSeedMonoidUnitsEquivalence.equiv_of_decoded_eq
    3 154 CFSG.Models.MatrixGroups.ON.rows1 CFSG.Models.MatrixGroups.ON.rows2
    (decode 3 154 1 firstSeed) (decode 3 154 1 secondSeed)
    ONanFirstCheckedRowsMatrixSpliced.matrix_eq ONanSecondCheckedRowsMatrixSpliced.matrix_eq)

end SymmetricSubgroupAsymptotics.ONanCheckedRowSeedUnitsEquivalence
