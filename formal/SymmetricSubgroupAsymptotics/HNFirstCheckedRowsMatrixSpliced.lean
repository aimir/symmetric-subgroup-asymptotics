import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.ModeOneSeedRows
import SymmetricSubgroupAsymptotics.HNFirstGlobalCharStream
import SymmetricSubgroupAsymptotics.HNFirstRow0000
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0001_0008
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0009_0016
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0017_0024
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0025_0032
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0033_0040
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0041_0048
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0049_0056
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0057_0064
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0065_0072
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0073_0080
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0081_0088
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0089_0096
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0097_0104
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0105_0112
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0113_0120
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0121_0128
import SymmetricSubgroupAsymptotics.HNFirstRowsBundled0129_0132
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
namespace SymmetricSubgroupAsymptotics.HNFirstCheckedRowsMatrixSpliced
open ModeOneSeedRows ActualNativeModeOneMatrixEquivalence UpstreamHaradaNortonMatrixSeeds
def rowArray : Array String := #[HNFirstGlobalCharStream.row000,HNFirstGlobalCharStream.row001,HNFirstGlobalCharStream.row002,HNFirstGlobalCharStream.row003,HNFirstGlobalCharStream.row004,HNFirstGlobalCharStream.row005,HNFirstGlobalCharStream.row006,HNFirstGlobalCharStream.row007,HNFirstGlobalCharStream.row008,HNFirstGlobalCharStream.row009,HNFirstGlobalCharStream.row010,HNFirstGlobalCharStream.row011,HNFirstGlobalCharStream.row012,HNFirstGlobalCharStream.row013,HNFirstGlobalCharStream.row014,HNFirstGlobalCharStream.row015,HNFirstGlobalCharStream.row016,HNFirstGlobalCharStream.row017,HNFirstGlobalCharStream.row018,HNFirstGlobalCharStream.row019,HNFirstGlobalCharStream.row020,HNFirstGlobalCharStream.row021,HNFirstGlobalCharStream.row022,HNFirstGlobalCharStream.row023,HNFirstGlobalCharStream.row024,HNFirstGlobalCharStream.row025,HNFirstGlobalCharStream.row026,HNFirstGlobalCharStream.row027,HNFirstGlobalCharStream.row028,HNFirstGlobalCharStream.row029,HNFirstGlobalCharStream.row030,HNFirstGlobalCharStream.row031,HNFirstGlobalCharStream.row032,HNFirstGlobalCharStream.row033,HNFirstGlobalCharStream.row034,HNFirstGlobalCharStream.row035,HNFirstGlobalCharStream.row036,HNFirstGlobalCharStream.row037,HNFirstGlobalCharStream.row038,HNFirstGlobalCharStream.row039,HNFirstGlobalCharStream.row040,HNFirstGlobalCharStream.row041,HNFirstGlobalCharStream.row042,HNFirstGlobalCharStream.row043,HNFirstGlobalCharStream.row044,HNFirstGlobalCharStream.row045,HNFirstGlobalCharStream.row046,HNFirstGlobalCharStream.row047,HNFirstGlobalCharStream.row048,HNFirstGlobalCharStream.row049,HNFirstGlobalCharStream.row050,HNFirstGlobalCharStream.row051,HNFirstGlobalCharStream.row052,HNFirstGlobalCharStream.row053,HNFirstGlobalCharStream.row054,HNFirstGlobalCharStream.row055,HNFirstGlobalCharStream.row056,HNFirstGlobalCharStream.row057,HNFirstGlobalCharStream.row058,HNFirstGlobalCharStream.row059,HNFirstGlobalCharStream.row060,HNFirstGlobalCharStream.row061,HNFirstGlobalCharStream.row062,HNFirstGlobalCharStream.row063,HNFirstGlobalCharStream.row064,HNFirstGlobalCharStream.row065,HNFirstGlobalCharStream.row066,HNFirstGlobalCharStream.row067,HNFirstGlobalCharStream.row068,HNFirstGlobalCharStream.row069,HNFirstGlobalCharStream.row070,HNFirstGlobalCharStream.row071,HNFirstGlobalCharStream.row072,HNFirstGlobalCharStream.row073,HNFirstGlobalCharStream.row074,HNFirstGlobalCharStream.row075,HNFirstGlobalCharStream.row076,HNFirstGlobalCharStream.row077,HNFirstGlobalCharStream.row078,HNFirstGlobalCharStream.row079,HNFirstGlobalCharStream.row080,HNFirstGlobalCharStream.row081,HNFirstGlobalCharStream.row082,HNFirstGlobalCharStream.row083,HNFirstGlobalCharStream.row084,HNFirstGlobalCharStream.row085,HNFirstGlobalCharStream.row086,HNFirstGlobalCharStream.row087,HNFirstGlobalCharStream.row088,HNFirstGlobalCharStream.row089,HNFirstGlobalCharStream.row090,HNFirstGlobalCharStream.row091,HNFirstGlobalCharStream.row092,HNFirstGlobalCharStream.row093,HNFirstGlobalCharStream.row094,HNFirstGlobalCharStream.row095,HNFirstGlobalCharStream.row096,HNFirstGlobalCharStream.row097,HNFirstGlobalCharStream.row098,HNFirstGlobalCharStream.row099,HNFirstGlobalCharStream.row100,HNFirstGlobalCharStream.row101,HNFirstGlobalCharStream.row102,HNFirstGlobalCharStream.row103,HNFirstGlobalCharStream.row104,HNFirstGlobalCharStream.row105,HNFirstGlobalCharStream.row106,HNFirstGlobalCharStream.row107,HNFirstGlobalCharStream.row108,HNFirstGlobalCharStream.row109,HNFirstGlobalCharStream.row110,HNFirstGlobalCharStream.row111,HNFirstGlobalCharStream.row112,HNFirstGlobalCharStream.row113,HNFirstGlobalCharStream.row114,HNFirstGlobalCharStream.row115,HNFirstGlobalCharStream.row116,HNFirstGlobalCharStream.row117,HNFirstGlobalCharStream.row118,HNFirstGlobalCharStream.row119,HNFirstGlobalCharStream.row120,HNFirstGlobalCharStream.row121,HNFirstGlobalCharStream.row122,HNFirstGlobalCharStream.row123,HNFirstGlobalCharStream.row124,HNFirstGlobalCharStream.row125,HNFirstGlobalCharStream.row126,HNFirstGlobalCharStream.row127,HNFirstGlobalCharStream.row128,HNFirstGlobalCharStream.row129,HNFirstGlobalCharStream.row130,HNFirstGlobalCharStream.row131,HNFirstGlobalCharStream.row132]
def literalRows (i : Fin 133) : String := rowArray[i.val]!
theorem row_refs : List.ofFn literalRows = HNFirstGlobalCharStream.rows := by rfl
theorem decomposition : firstSeed = HNFirstGlobalCharStream.header ++ "\n" ++ rowStream (List.ofFn literalRows) ++ "" := by
  rw [row_refs]
  exact HNFirstGlobalCharStream.decomposition
theorem header_ok : ∀ c ∈ HNFirstGlobalCharStream.header.toList, c ≠ '\n' := by
  have hn : '\n' ∉ HNFirstGlobalCharStream.header.toList := by decide +kernel
  intro c hc h
  exact hn (h ▸ hc)
theorem row_equations (i : Fin 133) : ModeOneSeedStream.entries (literalRows i).toList =
    List.ofFn (fun j : Fin 133 => nativeEntry CFSG.Models.MatrixGroups.HN.rows1 i.val j.val) := by
  fin_cases i
  · exact HNFirstRow0000.row_eq
  · exact HNFirstRow0001.row_eq
  · exact HNFirstRow0002.row_eq
  · exact HNFirstRow0003.row_eq
  · exact HNFirstRow0004.row_eq
  · exact HNFirstRow0005.row_eq
  · exact HNFirstRow0006.row_eq
  · exact HNFirstRow0007.row_eq
  · exact HNFirstRow0008.row_eq
  · exact HNFirstRow0009.row_eq
  · exact HNFirstRow0010.row_eq
  · exact HNFirstRow0011.row_eq
  · exact HNFirstRow0012.row_eq
  · exact HNFirstRow0013.row_eq
  · exact HNFirstRow0014.row_eq
  · exact HNFirstRow0015.row_eq
  · exact HNFirstRow0016.row_eq
  · exact HNFirstRow0017.row_eq
  · exact HNFirstRow0018.row_eq
  · exact HNFirstRow0019.row_eq
  · exact HNFirstRow0020.row_eq
  · exact HNFirstRow0021.row_eq
  · exact HNFirstRow0022.row_eq
  · exact HNFirstRow0023.row_eq
  · exact HNFirstRow0024.row_eq
  · exact HNFirstRow0025.row_eq
  · exact HNFirstRow0026.row_eq
  · exact HNFirstRow0027.row_eq
  · exact HNFirstRow0028.row_eq
  · exact HNFirstRow0029.row_eq
  · exact HNFirstRow0030.row_eq
  · exact HNFirstRow0031.row_eq
  · exact HNFirstRow0032.row_eq
  · exact HNFirstRow0033.row_eq
  · exact HNFirstRow0034.row_eq
  · exact HNFirstRow0035.row_eq
  · exact HNFirstRow0036.row_eq
  · exact HNFirstRow0037.row_eq
  · exact HNFirstRow0038.row_eq
  · exact HNFirstRow0039.row_eq
  · exact HNFirstRow0040.row_eq
  · exact HNFirstRow0041.row_eq
  · exact HNFirstRow0042.row_eq
  · exact HNFirstRow0043.row_eq
  · exact HNFirstRow0044.row_eq
  · exact HNFirstRow0045.row_eq
  · exact HNFirstRow0046.row_eq
  · exact HNFirstRow0047.row_eq
  · exact HNFirstRow0048.row_eq
  · exact HNFirstRow0049.row_eq
  · exact HNFirstRow0050.row_eq
  · exact HNFirstRow0051.row_eq
  · exact HNFirstRow0052.row_eq
  · exact HNFirstRow0053.row_eq
  · exact HNFirstRow0054.row_eq
  · exact HNFirstRow0055.row_eq
  · exact HNFirstRow0056.row_eq
  · exact HNFirstRow0057.row_eq
  · exact HNFirstRow0058.row_eq
  · exact HNFirstRow0059.row_eq
  · exact HNFirstRow0060.row_eq
  · exact HNFirstRow0061.row_eq
  · exact HNFirstRow0062.row_eq
  · exact HNFirstRow0063.row_eq
  · exact HNFirstRow0064.row_eq
  · exact HNFirstRow0065.row_eq
  · exact HNFirstRow0066.row_eq
  · exact HNFirstRow0067.row_eq
  · exact HNFirstRow0068.row_eq
  · exact HNFirstRow0069.row_eq
  · exact HNFirstRow0070.row_eq
  · exact HNFirstRow0071.row_eq
  · exact HNFirstRow0072.row_eq
  · exact HNFirstRow0073.row_eq
  · exact HNFirstRow0074.row_eq
  · exact HNFirstRow0075.row_eq
  · exact HNFirstRow0076.row_eq
  · exact HNFirstRow0077.row_eq
  · exact HNFirstRow0078.row_eq
  · exact HNFirstRow0079.row_eq
  · exact HNFirstRow0080.row_eq
  · exact HNFirstRow0081.row_eq
  · exact HNFirstRow0082.row_eq
  · exact HNFirstRow0083.row_eq
  · exact HNFirstRow0084.row_eq
  · exact HNFirstRow0085.row_eq
  · exact HNFirstRow0086.row_eq
  · exact HNFirstRow0087.row_eq
  · exact HNFirstRow0088.row_eq
  · exact HNFirstRow0089.row_eq
  · exact HNFirstRow0090.row_eq
  · exact HNFirstRow0091.row_eq
  · exact HNFirstRow0092.row_eq
  · exact HNFirstRow0093.row_eq
  · exact HNFirstRow0094.row_eq
  · exact HNFirstRow0095.row_eq
  · exact HNFirstRow0096.row_eq
  · exact HNFirstRow0097.row_eq
  · exact HNFirstRow0098.row_eq
  · exact HNFirstRow0099.row_eq
  · exact HNFirstRow0100.row_eq
  · exact HNFirstRow0101.row_eq
  · exact HNFirstRow0102.row_eq
  · exact HNFirstRow0103.row_eq
  · exact HNFirstRow0104.row_eq
  · exact HNFirstRow0105.row_eq
  · exact HNFirstRow0106.row_eq
  · exact HNFirstRow0107.row_eq
  · exact HNFirstRow0108.row_eq
  · exact HNFirstRow0109.row_eq
  · exact HNFirstRow0110.row_eq
  · exact HNFirstRow0111.row_eq
  · exact HNFirstRow0112.row_eq
  · exact HNFirstRow0113.row_eq
  · exact HNFirstRow0114.row_eq
  · exact HNFirstRow0115.row_eq
  · exact HNFirstRow0116.row_eq
  · exact HNFirstRow0117.row_eq
  · exact HNFirstRow0118.row_eq
  · exact HNFirstRow0119.row_eq
  · exact HNFirstRow0120.row_eq
  · exact HNFirstRow0121.row_eq
  · exact HNFirstRow0122.row_eq
  · exact HNFirstRow0123.row_eq
  · exact HNFirstRow0124.row_eq
  · exact HNFirstRow0125.row_eq
  · exact HNFirstRow0126.row_eq
  · exact HNFirstRow0127.row_eq
  · exact HNFirstRow0128.row_eq
  · exact HNFirstRow0129.row_eq
  · exact HNFirstRow0130.row_eq
  · exact HNFirstRow0131.row_eq
  · exact HNFirstRow0132.row_eq
theorem matrix_eq : CFSG.Blueprint.NativeSporadic.decode 5 133 1 firstSeed =
    CFSG.Models.MatrixData.matrix 5 133 CFSG.Models.MatrixGroups.HN.rows1 :=
  matrix_eq_of_rows 5 133 (by decide) firstSeed HNFirstGlobalCharStream.header literalRows CFSG.Models.MatrixGroups.HN.rows1
    decomposition header_ok row_equations
end SymmetricSubgroupAsymptotics.HNFirstCheckedRowsMatrixSpliced
