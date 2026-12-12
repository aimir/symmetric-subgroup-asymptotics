import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.ModeOneSeedRows
import SymmetricSubgroupAsymptotics.LySecondGlobalCharStream
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0000_0007
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0008_0015
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0016_0023
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0024_0031
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0032_0039
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0040_0047
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0048_0055
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0056_0063
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0064_0071
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0072_0079
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0080_0087
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0088_0095
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0096_0103
import SymmetricSubgroupAsymptotics.LySecondRowsBundled0104_0110
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
namespace SymmetricSubgroupAsymptotics.LySecondCheckedRowsMatrixSpliced
open ModeOneSeedRows ActualNativeModeOneMatrixEquivalence UpstreamLyonsMatrixSeeds
def rowArray : Array String := #[LySecondGlobalCharStream.row000,LySecondGlobalCharStream.row001,LySecondGlobalCharStream.row002,LySecondGlobalCharStream.row003,LySecondGlobalCharStream.row004,LySecondGlobalCharStream.row005,LySecondGlobalCharStream.row006,LySecondGlobalCharStream.row007,LySecondGlobalCharStream.row008,LySecondGlobalCharStream.row009,LySecondGlobalCharStream.row010,LySecondGlobalCharStream.row011,LySecondGlobalCharStream.row012,LySecondGlobalCharStream.row013,LySecondGlobalCharStream.row014,LySecondGlobalCharStream.row015,LySecondGlobalCharStream.row016,LySecondGlobalCharStream.row017,LySecondGlobalCharStream.row018,LySecondGlobalCharStream.row019,LySecondGlobalCharStream.row020,LySecondGlobalCharStream.row021,LySecondGlobalCharStream.row022,LySecondGlobalCharStream.row023,LySecondGlobalCharStream.row024,LySecondGlobalCharStream.row025,LySecondGlobalCharStream.row026,LySecondGlobalCharStream.row027,LySecondGlobalCharStream.row028,LySecondGlobalCharStream.row029,LySecondGlobalCharStream.row030,LySecondGlobalCharStream.row031,LySecondGlobalCharStream.row032,LySecondGlobalCharStream.row033,LySecondGlobalCharStream.row034,LySecondGlobalCharStream.row035,LySecondGlobalCharStream.row036,LySecondGlobalCharStream.row037,LySecondGlobalCharStream.row038,LySecondGlobalCharStream.row039,LySecondGlobalCharStream.row040,LySecondGlobalCharStream.row041,LySecondGlobalCharStream.row042,LySecondGlobalCharStream.row043,LySecondGlobalCharStream.row044,LySecondGlobalCharStream.row045,LySecondGlobalCharStream.row046,LySecondGlobalCharStream.row047,LySecondGlobalCharStream.row048,LySecondGlobalCharStream.row049,LySecondGlobalCharStream.row050,LySecondGlobalCharStream.row051,LySecondGlobalCharStream.row052,LySecondGlobalCharStream.row053,LySecondGlobalCharStream.row054,LySecondGlobalCharStream.row055,LySecondGlobalCharStream.row056,LySecondGlobalCharStream.row057,LySecondGlobalCharStream.row058,LySecondGlobalCharStream.row059,LySecondGlobalCharStream.row060,LySecondGlobalCharStream.row061,LySecondGlobalCharStream.row062,LySecondGlobalCharStream.row063,LySecondGlobalCharStream.row064,LySecondGlobalCharStream.row065,LySecondGlobalCharStream.row066,LySecondGlobalCharStream.row067,LySecondGlobalCharStream.row068,LySecondGlobalCharStream.row069,LySecondGlobalCharStream.row070,LySecondGlobalCharStream.row071,LySecondGlobalCharStream.row072,LySecondGlobalCharStream.row073,LySecondGlobalCharStream.row074,LySecondGlobalCharStream.row075,LySecondGlobalCharStream.row076,LySecondGlobalCharStream.row077,LySecondGlobalCharStream.row078,LySecondGlobalCharStream.row079,LySecondGlobalCharStream.row080,LySecondGlobalCharStream.row081,LySecondGlobalCharStream.row082,LySecondGlobalCharStream.row083,LySecondGlobalCharStream.row084,LySecondGlobalCharStream.row085,LySecondGlobalCharStream.row086,LySecondGlobalCharStream.row087,LySecondGlobalCharStream.row088,LySecondGlobalCharStream.row089,LySecondGlobalCharStream.row090,LySecondGlobalCharStream.row091,LySecondGlobalCharStream.row092,LySecondGlobalCharStream.row093,LySecondGlobalCharStream.row094,LySecondGlobalCharStream.row095,LySecondGlobalCharStream.row096,LySecondGlobalCharStream.row097,LySecondGlobalCharStream.row098,LySecondGlobalCharStream.row099,LySecondGlobalCharStream.row100,LySecondGlobalCharStream.row101,LySecondGlobalCharStream.row102,LySecondGlobalCharStream.row103,LySecondGlobalCharStream.row104,LySecondGlobalCharStream.row105,LySecondGlobalCharStream.row106,LySecondGlobalCharStream.row107,LySecondGlobalCharStream.row108,LySecondGlobalCharStream.row109,LySecondGlobalCharStream.row110]
def literalRows (i : Fin 111) : String := rowArray[i.val]!
theorem row_refs : List.ofFn literalRows = LySecondGlobalCharStream.rows := by rfl
theorem decomposition : secondSeed = LySecondGlobalCharStream.header ++ "\n" ++ rowStream (List.ofFn literalRows) ++ "" := by
  rw [row_refs]
  exact LySecondGlobalCharStream.decomposition
theorem header_ok : ∀ c ∈ LySecondGlobalCharStream.header.toList, c ≠ '\n' := by
  have hn : '\n' ∉ LySecondGlobalCharStream.header.toList := by decide +kernel
  intro c hc h
  exact hn (h ▸ hc)
theorem row_equations (i : Fin 111) : ModeOneSeedStream.entries (literalRows i).toList =
    List.ofFn (fun j : Fin 111 => nativeEntry CFSG.Models.MatrixGroups.Ly.rows2 i.val j.val) := by
  fin_cases i
  · exact LySecondRow0000.row_eq
  · exact LySecondRow0001.row_eq
  · exact LySecondRow0002.row_eq
  · exact LySecondRow0003.row_eq
  · exact LySecondRow0004.row_eq
  · exact LySecondRow0005.row_eq
  · exact LySecondRow0006.row_eq
  · exact LySecondRow0007.row_eq
  · exact LySecondRow0008.row_eq
  · exact LySecondRow0009.row_eq
  · exact LySecondRow0010.row_eq
  · exact LySecondRow0011.row_eq
  · exact LySecondRow0012.row_eq
  · exact LySecondRow0013.row_eq
  · exact LySecondRow0014.row_eq
  · exact LySecondRow0015.row_eq
  · exact LySecondRow0016.row_eq
  · exact LySecondRow0017.row_eq
  · exact LySecondRow0018.row_eq
  · exact LySecondRow0019.row_eq
  · exact LySecondRow0020.row_eq
  · exact LySecondRow0021.row_eq
  · exact LySecondRow0022.row_eq
  · exact LySecondRow0023.row_eq
  · exact LySecondRow0024.row_eq
  · exact LySecondRow0025.row_eq
  · exact LySecondRow0026.row_eq
  · exact LySecondRow0027.row_eq
  · exact LySecondRow0028.row_eq
  · exact LySecondRow0029.row_eq
  · exact LySecondRow0030.row_eq
  · exact LySecondRow0031.row_eq
  · exact LySecondRow0032.row_eq
  · exact LySecondRow0033.row_eq
  · exact LySecondRow0034.row_eq
  · exact LySecondRow0035.row_eq
  · exact LySecondRow0036.row_eq
  · exact LySecondRow0037.row_eq
  · exact LySecondRow0038.row_eq
  · exact LySecondRow0039.row_eq
  · exact LySecondRow0040.row_eq
  · exact LySecondRow0041.row_eq
  · exact LySecondRow0042.row_eq
  · exact LySecondRow0043.row_eq
  · exact LySecondRow0044.row_eq
  · exact LySecondRow0045.row_eq
  · exact LySecondRow0046.row_eq
  · exact LySecondRow0047.row_eq
  · exact LySecondRow0048.row_eq
  · exact LySecondRow0049.row_eq
  · exact LySecondRow0050.row_eq
  · exact LySecondRow0051.row_eq
  · exact LySecondRow0052.row_eq
  · exact LySecondRow0053.row_eq
  · exact LySecondRow0054.row_eq
  · exact LySecondRow0055.row_eq
  · exact LySecondRow0056.row_eq
  · exact LySecondRow0057.row_eq
  · exact LySecondRow0058.row_eq
  · exact LySecondRow0059.row_eq
  · exact LySecondRow0060.row_eq
  · exact LySecondRow0061.row_eq
  · exact LySecondRow0062.row_eq
  · exact LySecondRow0063.row_eq
  · exact LySecondRow0064.row_eq
  · exact LySecondRow0065.row_eq
  · exact LySecondRow0066.row_eq
  · exact LySecondRow0067.row_eq
  · exact LySecondRow0068.row_eq
  · exact LySecondRow0069.row_eq
  · exact LySecondRow0070.row_eq
  · exact LySecondRow0071.row_eq
  · exact LySecondRow0072.row_eq
  · exact LySecondRow0073.row_eq
  · exact LySecondRow0074.row_eq
  · exact LySecondRow0075.row_eq
  · exact LySecondRow0076.row_eq
  · exact LySecondRow0077.row_eq
  · exact LySecondRow0078.row_eq
  · exact LySecondRow0079.row_eq
  · exact LySecondRow0080.row_eq
  · exact LySecondRow0081.row_eq
  · exact LySecondRow0082.row_eq
  · exact LySecondRow0083.row_eq
  · exact LySecondRow0084.row_eq
  · exact LySecondRow0085.row_eq
  · exact LySecondRow0086.row_eq
  · exact LySecondRow0087.row_eq
  · exact LySecondRow0088.row_eq
  · exact LySecondRow0089.row_eq
  · exact LySecondRow0090.row_eq
  · exact LySecondRow0091.row_eq
  · exact LySecondRow0092.row_eq
  · exact LySecondRow0093.row_eq
  · exact LySecondRow0094.row_eq
  · exact LySecondRow0095.row_eq
  · exact LySecondRow0096.row_eq
  · exact LySecondRow0097.row_eq
  · exact LySecondRow0098.row_eq
  · exact LySecondRow0099.row_eq
  · exact LySecondRow0100.row_eq
  · exact LySecondRow0101.row_eq
  · exact LySecondRow0102.row_eq
  · exact LySecondRow0103.row_eq
  · exact LySecondRow0104.row_eq
  · exact LySecondRow0105.row_eq
  · exact LySecondRow0106.row_eq
  · exact LySecondRow0107.row_eq
  · exact LySecondRow0108.row_eq
  · exact LySecondRow0109.row_eq
  · exact LySecondRow0110.row_eq
theorem matrix_eq : CFSG.Blueprint.NativeSporadic.decode 5 111 1 secondSeed =
    CFSG.Models.MatrixData.matrix 5 111 CFSG.Models.MatrixGroups.Ly.rows2 :=
  matrix_eq_of_rows 5 111 (by decide) secondSeed LySecondGlobalCharStream.header literalRows CFSG.Models.MatrixGroups.Ly.rows2
    decomposition header_ok row_equations
end SymmetricSubgroupAsymptotics.LySecondCheckedRowsMatrixSpliced
