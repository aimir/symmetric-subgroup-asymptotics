import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.ModeOneSeedRows
import SymmetricSubgroupAsymptotics.HNSecondGlobalCharStream
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0000_0007
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0008_0015
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0016_0023
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0024_0031
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0032_0039
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0040_0047
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0048_0055
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0056_0063
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0064_0071
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0072_0079
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0080_0087
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0088_0095
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0096_0103
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0104_0111
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0112_0119
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0120_0127
import SymmetricSubgroupAsymptotics.HNSecondRowsBundled0128_0132
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
namespace SymmetricSubgroupAsymptotics.HNSecondCheckedRowsMatrixSpliced
open ModeOneSeedRows ActualNativeModeOneMatrixEquivalence UpstreamHaradaNortonMatrixSeeds
def rowArray : Array String := #[HNSecondGlobalCharStream.row000,HNSecondGlobalCharStream.row001,HNSecondGlobalCharStream.row002,HNSecondGlobalCharStream.row003,HNSecondGlobalCharStream.row004,HNSecondGlobalCharStream.row005,HNSecondGlobalCharStream.row006,HNSecondGlobalCharStream.row007,HNSecondGlobalCharStream.row008,HNSecondGlobalCharStream.row009,HNSecondGlobalCharStream.row010,HNSecondGlobalCharStream.row011,HNSecondGlobalCharStream.row012,HNSecondGlobalCharStream.row013,HNSecondGlobalCharStream.row014,HNSecondGlobalCharStream.row015,HNSecondGlobalCharStream.row016,HNSecondGlobalCharStream.row017,HNSecondGlobalCharStream.row018,HNSecondGlobalCharStream.row019,HNSecondGlobalCharStream.row020,HNSecondGlobalCharStream.row021,HNSecondGlobalCharStream.row022,HNSecondGlobalCharStream.row023,HNSecondGlobalCharStream.row024,HNSecondGlobalCharStream.row025,HNSecondGlobalCharStream.row026,HNSecondGlobalCharStream.row027,HNSecondGlobalCharStream.row028,HNSecondGlobalCharStream.row029,HNSecondGlobalCharStream.row030,HNSecondGlobalCharStream.row031,HNSecondGlobalCharStream.row032,HNSecondGlobalCharStream.row033,HNSecondGlobalCharStream.row034,HNSecondGlobalCharStream.row035,HNSecondGlobalCharStream.row036,HNSecondGlobalCharStream.row037,HNSecondGlobalCharStream.row038,HNSecondGlobalCharStream.row039,HNSecondGlobalCharStream.row040,HNSecondGlobalCharStream.row041,HNSecondGlobalCharStream.row042,HNSecondGlobalCharStream.row043,HNSecondGlobalCharStream.row044,HNSecondGlobalCharStream.row045,HNSecondGlobalCharStream.row046,HNSecondGlobalCharStream.row047,HNSecondGlobalCharStream.row048,HNSecondGlobalCharStream.row049,HNSecondGlobalCharStream.row050,HNSecondGlobalCharStream.row051,HNSecondGlobalCharStream.row052,HNSecondGlobalCharStream.row053,HNSecondGlobalCharStream.row054,HNSecondGlobalCharStream.row055,HNSecondGlobalCharStream.row056,HNSecondGlobalCharStream.row057,HNSecondGlobalCharStream.row058,HNSecondGlobalCharStream.row059,HNSecondGlobalCharStream.row060,HNSecondGlobalCharStream.row061,HNSecondGlobalCharStream.row062,HNSecondGlobalCharStream.row063,HNSecondGlobalCharStream.row064,HNSecondGlobalCharStream.row065,HNSecondGlobalCharStream.row066,HNSecondGlobalCharStream.row067,HNSecondGlobalCharStream.row068,HNSecondGlobalCharStream.row069,HNSecondGlobalCharStream.row070,HNSecondGlobalCharStream.row071,HNSecondGlobalCharStream.row072,HNSecondGlobalCharStream.row073,HNSecondGlobalCharStream.row074,HNSecondGlobalCharStream.row075,HNSecondGlobalCharStream.row076,HNSecondGlobalCharStream.row077,HNSecondGlobalCharStream.row078,HNSecondGlobalCharStream.row079,HNSecondGlobalCharStream.row080,HNSecondGlobalCharStream.row081,HNSecondGlobalCharStream.row082,HNSecondGlobalCharStream.row083,HNSecondGlobalCharStream.row084,HNSecondGlobalCharStream.row085,HNSecondGlobalCharStream.row086,HNSecondGlobalCharStream.row087,HNSecondGlobalCharStream.row088,HNSecondGlobalCharStream.row089,HNSecondGlobalCharStream.row090,HNSecondGlobalCharStream.row091,HNSecondGlobalCharStream.row092,HNSecondGlobalCharStream.row093,HNSecondGlobalCharStream.row094,HNSecondGlobalCharStream.row095,HNSecondGlobalCharStream.row096,HNSecondGlobalCharStream.row097,HNSecondGlobalCharStream.row098,HNSecondGlobalCharStream.row099,HNSecondGlobalCharStream.row100,HNSecondGlobalCharStream.row101,HNSecondGlobalCharStream.row102,HNSecondGlobalCharStream.row103,HNSecondGlobalCharStream.row104,HNSecondGlobalCharStream.row105,HNSecondGlobalCharStream.row106,HNSecondGlobalCharStream.row107,HNSecondGlobalCharStream.row108,HNSecondGlobalCharStream.row109,HNSecondGlobalCharStream.row110,HNSecondGlobalCharStream.row111,HNSecondGlobalCharStream.row112,HNSecondGlobalCharStream.row113,HNSecondGlobalCharStream.row114,HNSecondGlobalCharStream.row115,HNSecondGlobalCharStream.row116,HNSecondGlobalCharStream.row117,HNSecondGlobalCharStream.row118,HNSecondGlobalCharStream.row119,HNSecondGlobalCharStream.row120,HNSecondGlobalCharStream.row121,HNSecondGlobalCharStream.row122,HNSecondGlobalCharStream.row123,HNSecondGlobalCharStream.row124,HNSecondGlobalCharStream.row125,HNSecondGlobalCharStream.row126,HNSecondGlobalCharStream.row127,HNSecondGlobalCharStream.row128,HNSecondGlobalCharStream.row129,HNSecondGlobalCharStream.row130,HNSecondGlobalCharStream.row131,HNSecondGlobalCharStream.row132]
def literalRows (i : Fin 133) : String := rowArray[i.val]!
theorem row_refs : List.ofFn literalRows = HNSecondGlobalCharStream.rows := by rfl
theorem decomposition : secondSeed = HNSecondGlobalCharStream.header ++ "\n" ++ rowStream (List.ofFn literalRows) ++ "" := by
  rw [row_refs]
  exact HNSecondGlobalCharStream.decomposition
theorem header_ok : ∀ c ∈ HNSecondGlobalCharStream.header.toList, c ≠ '\n' := by
  have hn : '\n' ∉ HNSecondGlobalCharStream.header.toList := by decide +kernel
  intro c hc h
  exact hn (h ▸ hc)
theorem row_equations (i : Fin 133) : ModeOneSeedStream.entries (literalRows i).toList =
    List.ofFn (fun j : Fin 133 => nativeEntry CFSG.Models.MatrixGroups.HN.rows2 i.val j.val) := by
  fin_cases i
  · exact HNSecondRow0000.row_eq
  · exact HNSecondRow0001.row_eq
  · exact HNSecondRow0002.row_eq
  · exact HNSecondRow0003.row_eq
  · exact HNSecondRow0004.row_eq
  · exact HNSecondRow0005.row_eq
  · exact HNSecondRow0006.row_eq
  · exact HNSecondRow0007.row_eq
  · exact HNSecondRow0008.row_eq
  · exact HNSecondRow0009.row_eq
  · exact HNSecondRow0010.row_eq
  · exact HNSecondRow0011.row_eq
  · exact HNSecondRow0012.row_eq
  · exact HNSecondRow0013.row_eq
  · exact HNSecondRow0014.row_eq
  · exact HNSecondRow0015.row_eq
  · exact HNSecondRow0016.row_eq
  · exact HNSecondRow0017.row_eq
  · exact HNSecondRow0018.row_eq
  · exact HNSecondRow0019.row_eq
  · exact HNSecondRow0020.row_eq
  · exact HNSecondRow0021.row_eq
  · exact HNSecondRow0022.row_eq
  · exact HNSecondRow0023.row_eq
  · exact HNSecondRow0024.row_eq
  · exact HNSecondRow0025.row_eq
  · exact HNSecondRow0026.row_eq
  · exact HNSecondRow0027.row_eq
  · exact HNSecondRow0028.row_eq
  · exact HNSecondRow0029.row_eq
  · exact HNSecondRow0030.row_eq
  · exact HNSecondRow0031.row_eq
  · exact HNSecondRow0032.row_eq
  · exact HNSecondRow0033.row_eq
  · exact HNSecondRow0034.row_eq
  · exact HNSecondRow0035.row_eq
  · exact HNSecondRow0036.row_eq
  · exact HNSecondRow0037.row_eq
  · exact HNSecondRow0038.row_eq
  · exact HNSecondRow0039.row_eq
  · exact HNSecondRow0040.row_eq
  · exact HNSecondRow0041.row_eq
  · exact HNSecondRow0042.row_eq
  · exact HNSecondRow0043.row_eq
  · exact HNSecondRow0044.row_eq
  · exact HNSecondRow0045.row_eq
  · exact HNSecondRow0046.row_eq
  · exact HNSecondRow0047.row_eq
  · exact HNSecondRow0048.row_eq
  · exact HNSecondRow0049.row_eq
  · exact HNSecondRow0050.row_eq
  · exact HNSecondRow0051.row_eq
  · exact HNSecondRow0052.row_eq
  · exact HNSecondRow0053.row_eq
  · exact HNSecondRow0054.row_eq
  · exact HNSecondRow0055.row_eq
  · exact HNSecondRow0056.row_eq
  · exact HNSecondRow0057.row_eq
  · exact HNSecondRow0058.row_eq
  · exact HNSecondRow0059.row_eq
  · exact HNSecondRow0060.row_eq
  · exact HNSecondRow0061.row_eq
  · exact HNSecondRow0062.row_eq
  · exact HNSecondRow0063.row_eq
  · exact HNSecondRow0064.row_eq
  · exact HNSecondRow0065.row_eq
  · exact HNSecondRow0066.row_eq
  · exact HNSecondRow0067.row_eq
  · exact HNSecondRow0068.row_eq
  · exact HNSecondRow0069.row_eq
  · exact HNSecondRow0070.row_eq
  · exact HNSecondRow0071.row_eq
  · exact HNSecondRow0072.row_eq
  · exact HNSecondRow0073.row_eq
  · exact HNSecondRow0074.row_eq
  · exact HNSecondRow0075.row_eq
  · exact HNSecondRow0076.row_eq
  · exact HNSecondRow0077.row_eq
  · exact HNSecondRow0078.row_eq
  · exact HNSecondRow0079.row_eq
  · exact HNSecondRow0080.row_eq
  · exact HNSecondRow0081.row_eq
  · exact HNSecondRow0082.row_eq
  · exact HNSecondRow0083.row_eq
  · exact HNSecondRow0084.row_eq
  · exact HNSecondRow0085.row_eq
  · exact HNSecondRow0086.row_eq
  · exact HNSecondRow0087.row_eq
  · exact HNSecondRow0088.row_eq
  · exact HNSecondRow0089.row_eq
  · exact HNSecondRow0090.row_eq
  · exact HNSecondRow0091.row_eq
  · exact HNSecondRow0092.row_eq
  · exact HNSecondRow0093.row_eq
  · exact HNSecondRow0094.row_eq
  · exact HNSecondRow0095.row_eq
  · exact HNSecondRow0096.row_eq
  · exact HNSecondRow0097.row_eq
  · exact HNSecondRow0098.row_eq
  · exact HNSecondRow0099.row_eq
  · exact HNSecondRow0100.row_eq
  · exact HNSecondRow0101.row_eq
  · exact HNSecondRow0102.row_eq
  · exact HNSecondRow0103.row_eq
  · exact HNSecondRow0104.row_eq
  · exact HNSecondRow0105.row_eq
  · exact HNSecondRow0106.row_eq
  · exact HNSecondRow0107.row_eq
  · exact HNSecondRow0108.row_eq
  · exact HNSecondRow0109.row_eq
  · exact HNSecondRow0110.row_eq
  · exact HNSecondRow0111.row_eq
  · exact HNSecondRow0112.row_eq
  · exact HNSecondRow0113.row_eq
  · exact HNSecondRow0114.row_eq
  · exact HNSecondRow0115.row_eq
  · exact HNSecondRow0116.row_eq
  · exact HNSecondRow0117.row_eq
  · exact HNSecondRow0118.row_eq
  · exact HNSecondRow0119.row_eq
  · exact HNSecondRow0120.row_eq
  · exact HNSecondRow0121.row_eq
  · exact HNSecondRow0122.row_eq
  · exact HNSecondRow0123.row_eq
  · exact HNSecondRow0124.row_eq
  · exact HNSecondRow0125.row_eq
  · exact HNSecondRow0126.row_eq
  · exact HNSecondRow0127.row_eq
  · exact HNSecondRow0128.row_eq
  · exact HNSecondRow0129.row_eq
  · exact HNSecondRow0130.row_eq
  · exact HNSecondRow0131.row_eq
  · exact HNSecondRow0132.row_eq
theorem matrix_eq : CFSG.Blueprint.NativeSporadic.decode 5 133 1 secondSeed =
    CFSG.Models.MatrixData.matrix 5 133 CFSG.Models.MatrixGroups.HN.rows2 :=
  matrix_eq_of_rows 5 133 (by decide) secondSeed HNSecondGlobalCharStream.header literalRows CFSG.Models.MatrixGroups.HN.rows2
    decomposition header_ok row_equations
end SymmetricSubgroupAsymptotics.HNSecondCheckedRowsMatrixSpliced
