import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.ModeOneSeedRows
import SymmetricSubgroupAsymptotics.LyFirstGlobalCharStream
import SymmetricSubgroupAsymptotics.LyFirstRow0000
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0001_0008
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0009_0016
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0017_0024
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0025_0032
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0033_0040
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0041_0048
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0049_0056
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0057_0064
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0065_0072
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0073_0080
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0081_0088
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0089_0096
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0097_0104
import SymmetricSubgroupAsymptotics.LyFirstRowsBundled0105_0110
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
namespace SymmetricSubgroupAsymptotics.LyFirstCheckedRowsMatrixSpliced
open ModeOneSeedRows ActualNativeModeOneMatrixEquivalence UpstreamLyonsMatrixSeeds
def rowArray : Array String := #[LyFirstGlobalCharStream.row000,LyFirstGlobalCharStream.row001,LyFirstGlobalCharStream.row002,LyFirstGlobalCharStream.row003,LyFirstGlobalCharStream.row004,LyFirstGlobalCharStream.row005,LyFirstGlobalCharStream.row006,LyFirstGlobalCharStream.row007,LyFirstGlobalCharStream.row008,LyFirstGlobalCharStream.row009,LyFirstGlobalCharStream.row010,LyFirstGlobalCharStream.row011,LyFirstGlobalCharStream.row012,LyFirstGlobalCharStream.row013,LyFirstGlobalCharStream.row014,LyFirstGlobalCharStream.row015,LyFirstGlobalCharStream.row016,LyFirstGlobalCharStream.row017,LyFirstGlobalCharStream.row018,LyFirstGlobalCharStream.row019,LyFirstGlobalCharStream.row020,LyFirstGlobalCharStream.row021,LyFirstGlobalCharStream.row022,LyFirstGlobalCharStream.row023,LyFirstGlobalCharStream.row024,LyFirstGlobalCharStream.row025,LyFirstGlobalCharStream.row026,LyFirstGlobalCharStream.row027,LyFirstGlobalCharStream.row028,LyFirstGlobalCharStream.row029,LyFirstGlobalCharStream.row030,LyFirstGlobalCharStream.row031,LyFirstGlobalCharStream.row032,LyFirstGlobalCharStream.row033,LyFirstGlobalCharStream.row034,LyFirstGlobalCharStream.row035,LyFirstGlobalCharStream.row036,LyFirstGlobalCharStream.row037,LyFirstGlobalCharStream.row038,LyFirstGlobalCharStream.row039,LyFirstGlobalCharStream.row040,LyFirstGlobalCharStream.row041,LyFirstGlobalCharStream.row042,LyFirstGlobalCharStream.row043,LyFirstGlobalCharStream.row044,LyFirstGlobalCharStream.row045,LyFirstGlobalCharStream.row046,LyFirstGlobalCharStream.row047,LyFirstGlobalCharStream.row048,LyFirstGlobalCharStream.row049,LyFirstGlobalCharStream.row050,LyFirstGlobalCharStream.row051,LyFirstGlobalCharStream.row052,LyFirstGlobalCharStream.row053,LyFirstGlobalCharStream.row054,LyFirstGlobalCharStream.row055,LyFirstGlobalCharStream.row056,LyFirstGlobalCharStream.row057,LyFirstGlobalCharStream.row058,LyFirstGlobalCharStream.row059,LyFirstGlobalCharStream.row060,LyFirstGlobalCharStream.row061,LyFirstGlobalCharStream.row062,LyFirstGlobalCharStream.row063,LyFirstGlobalCharStream.row064,LyFirstGlobalCharStream.row065,LyFirstGlobalCharStream.row066,LyFirstGlobalCharStream.row067,LyFirstGlobalCharStream.row068,LyFirstGlobalCharStream.row069,LyFirstGlobalCharStream.row070,LyFirstGlobalCharStream.row071,LyFirstGlobalCharStream.row072,LyFirstGlobalCharStream.row073,LyFirstGlobalCharStream.row074,LyFirstGlobalCharStream.row075,LyFirstGlobalCharStream.row076,LyFirstGlobalCharStream.row077,LyFirstGlobalCharStream.row078,LyFirstGlobalCharStream.row079,LyFirstGlobalCharStream.row080,LyFirstGlobalCharStream.row081,LyFirstGlobalCharStream.row082,LyFirstGlobalCharStream.row083,LyFirstGlobalCharStream.row084,LyFirstGlobalCharStream.row085,LyFirstGlobalCharStream.row086,LyFirstGlobalCharStream.row087,LyFirstGlobalCharStream.row088,LyFirstGlobalCharStream.row089,LyFirstGlobalCharStream.row090,LyFirstGlobalCharStream.row091,LyFirstGlobalCharStream.row092,LyFirstGlobalCharStream.row093,LyFirstGlobalCharStream.row094,LyFirstGlobalCharStream.row095,LyFirstGlobalCharStream.row096,LyFirstGlobalCharStream.row097,LyFirstGlobalCharStream.row098,LyFirstGlobalCharStream.row099,LyFirstGlobalCharStream.row100,LyFirstGlobalCharStream.row101,LyFirstGlobalCharStream.row102,LyFirstGlobalCharStream.row103,LyFirstGlobalCharStream.row104,LyFirstGlobalCharStream.row105,LyFirstGlobalCharStream.row106,LyFirstGlobalCharStream.row107,LyFirstGlobalCharStream.row108,LyFirstGlobalCharStream.row109,LyFirstGlobalCharStream.row110]
def literalRows (i : Fin 111) : String := rowArray[i.val]!
theorem row_refs : List.ofFn literalRows = LyFirstGlobalCharStream.rows := by rfl
theorem decomposition : firstSeed = LyFirstGlobalCharStream.header ++ "\n" ++ rowStream (List.ofFn literalRows) ++ "" := by
  rw [row_refs]
  exact LyFirstGlobalCharStream.decomposition
theorem header_ok : ∀ c ∈ LyFirstGlobalCharStream.header.toList, c ≠ '\n' := by
  have hn : '\n' ∉ LyFirstGlobalCharStream.header.toList := by decide +kernel
  intro c hc h
  exact hn (h ▸ hc)
theorem row_equations (i : Fin 111) : ModeOneSeedStream.entries (literalRows i).toList =
    List.ofFn (fun j : Fin 111 => nativeEntry CFSG.Models.MatrixGroups.Ly.rows1 i.val j.val) := by
  fin_cases i
  · exact LyFirstRow0000.row_eq
  · exact LyFirstRow0001.row_eq
  · exact LyFirstRow0002.row_eq
  · exact LyFirstRow0003.row_eq
  · exact LyFirstRow0004.row_eq
  · exact LyFirstRow0005.row_eq
  · exact LyFirstRow0006.row_eq
  · exact LyFirstRow0007.row_eq
  · exact LyFirstRow0008.row_eq
  · exact LyFirstRow0009.row_eq
  · exact LyFirstRow0010.row_eq
  · exact LyFirstRow0011.row_eq
  · exact LyFirstRow0012.row_eq
  · exact LyFirstRow0013.row_eq
  · exact LyFirstRow0014.row_eq
  · exact LyFirstRow0015.row_eq
  · exact LyFirstRow0016.row_eq
  · exact LyFirstRow0017.row_eq
  · exact LyFirstRow0018.row_eq
  · exact LyFirstRow0019.row_eq
  · exact LyFirstRow0020.row_eq
  · exact LyFirstRow0021.row_eq
  · exact LyFirstRow0022.row_eq
  · exact LyFirstRow0023.row_eq
  · exact LyFirstRow0024.row_eq
  · exact LyFirstRow0025.row_eq
  · exact LyFirstRow0026.row_eq
  · exact LyFirstRow0027.row_eq
  · exact LyFirstRow0028.row_eq
  · exact LyFirstRow0029.row_eq
  · exact LyFirstRow0030.row_eq
  · exact LyFirstRow0031.row_eq
  · exact LyFirstRow0032.row_eq
  · exact LyFirstRow0033.row_eq
  · exact LyFirstRow0034.row_eq
  · exact LyFirstRow0035.row_eq
  · exact LyFirstRow0036.row_eq
  · exact LyFirstRow0037.row_eq
  · exact LyFirstRow0038.row_eq
  · exact LyFirstRow0039.row_eq
  · exact LyFirstRow0040.row_eq
  · exact LyFirstRow0041.row_eq
  · exact LyFirstRow0042.row_eq
  · exact LyFirstRow0043.row_eq
  · exact LyFirstRow0044.row_eq
  · exact LyFirstRow0045.row_eq
  · exact LyFirstRow0046.row_eq
  · exact LyFirstRow0047.row_eq
  · exact LyFirstRow0048.row_eq
  · exact LyFirstRow0049.row_eq
  · exact LyFirstRow0050.row_eq
  · exact LyFirstRow0051.row_eq
  · exact LyFirstRow0052.row_eq
  · exact LyFirstRow0053.row_eq
  · exact LyFirstRow0054.row_eq
  · exact LyFirstRow0055.row_eq
  · exact LyFirstRow0056.row_eq
  · exact LyFirstRow0057.row_eq
  · exact LyFirstRow0058.row_eq
  · exact LyFirstRow0059.row_eq
  · exact LyFirstRow0060.row_eq
  · exact LyFirstRow0061.row_eq
  · exact LyFirstRow0062.row_eq
  · exact LyFirstRow0063.row_eq
  · exact LyFirstRow0064.row_eq
  · exact LyFirstRow0065.row_eq
  · exact LyFirstRow0066.row_eq
  · exact LyFirstRow0067.row_eq
  · exact LyFirstRow0068.row_eq
  · exact LyFirstRow0069.row_eq
  · exact LyFirstRow0070.row_eq
  · exact LyFirstRow0071.row_eq
  · exact LyFirstRow0072.row_eq
  · exact LyFirstRow0073.row_eq
  · exact LyFirstRow0074.row_eq
  · exact LyFirstRow0075.row_eq
  · exact LyFirstRow0076.row_eq
  · exact LyFirstRow0077.row_eq
  · exact LyFirstRow0078.row_eq
  · exact LyFirstRow0079.row_eq
  · exact LyFirstRow0080.row_eq
  · exact LyFirstRow0081.row_eq
  · exact LyFirstRow0082.row_eq
  · exact LyFirstRow0083.row_eq
  · exact LyFirstRow0084.row_eq
  · exact LyFirstRow0085.row_eq
  · exact LyFirstRow0086.row_eq
  · exact LyFirstRow0087.row_eq
  · exact LyFirstRow0088.row_eq
  · exact LyFirstRow0089.row_eq
  · exact LyFirstRow0090.row_eq
  · exact LyFirstRow0091.row_eq
  · exact LyFirstRow0092.row_eq
  · exact LyFirstRow0093.row_eq
  · exact LyFirstRow0094.row_eq
  · exact LyFirstRow0095.row_eq
  · exact LyFirstRow0096.row_eq
  · exact LyFirstRow0097.row_eq
  · exact LyFirstRow0098.row_eq
  · exact LyFirstRow0099.row_eq
  · exact LyFirstRow0100.row_eq
  · exact LyFirstRow0101.row_eq
  · exact LyFirstRow0102.row_eq
  · exact LyFirstRow0103.row_eq
  · exact LyFirstRow0104.row_eq
  · exact LyFirstRow0105.row_eq
  · exact LyFirstRow0106.row_eq
  · exact LyFirstRow0107.row_eq
  · exact LyFirstRow0108.row_eq
  · exact LyFirstRow0109.row_eq
  · exact LyFirstRow0110.row_eq
theorem matrix_eq : CFSG.Blueprint.NativeSporadic.decode 5 111 1 firstSeed =
    CFSG.Models.MatrixData.matrix 5 111 CFSG.Models.MatrixGroups.Ly.rows1 :=
  matrix_eq_of_rows 5 111 (by decide) firstSeed LyFirstGlobalCharStream.header literalRows CFSG.Models.MatrixGroups.Ly.rows1
    decomposition header_ok row_equations
end SymmetricSubgroupAsymptotics.LyFirstCheckedRowsMatrixSpliced
