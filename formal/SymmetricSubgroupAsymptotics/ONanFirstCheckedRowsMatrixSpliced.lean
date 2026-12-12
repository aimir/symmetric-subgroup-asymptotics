import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.ModeOneSeedRows
import SymmetricSubgroupAsymptotics.ONFirstGlobalCharStream
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0000_0001_0002_0003_0004_0005_0006_0007
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0008_0009_0010_0011_0012_0013_0014_0015
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0016_0017_0018_0019_0020_0021_0022_0023
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0024_0025_0026_0027_0028_0029_0030_0031
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0032_0033_0034_0035_0036_0037_0038_0039
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0040_0041_0042_0043_0044_0045_0046_0047
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0048_0049_0050_0051_0052_0053_0054_0055
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0056_0057_0058_0059_0060_0061_0062_0063
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0064_0065_0066_0067_0068_0069_0070_0071
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0072_0073_0074_0075_0076_0077_0078_0079
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0080_0081_0082_0083_0084_0085_0086_0087
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0088_0089_0090_0091_0092_0093_0094_0095
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0096_0097_0098_0099_0100_0101_0102_0103
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0104_0105_0106_0107_0108_0109_0110_0111
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0112_0113_0114_0115_0116_0117_0118_0119
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0120_0121_0122_0123_0124_0125_0126_0127
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0128_0129_0130_0131_0132_0133_0134_0135
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0136_0137_0138_0139_0140_0141_0142_0143
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0144_0145_0146_0147_0148_0149_0150_0151
import SymmetricSubgroupAsymptotics.ONanFirstRowsProofBatch0152_0153
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
namespace SymmetricSubgroupAsymptotics.ONanFirstCheckedRowsMatrixSpliced
open ModeOneSeedRows ActualNativeModeOneMatrixEquivalence UpstreamONanMatrixSeeds
def rowArray : Array String := #[ONFirstGlobalCharStream.row000,ONFirstGlobalCharStream.row001,ONFirstGlobalCharStream.row002,ONFirstGlobalCharStream.row003,ONFirstGlobalCharStream.row004,ONFirstGlobalCharStream.row005,ONFirstGlobalCharStream.row006,ONFirstGlobalCharStream.row007,ONFirstGlobalCharStream.row008,ONFirstGlobalCharStream.row009,ONFirstGlobalCharStream.row010,ONFirstGlobalCharStream.row011,ONFirstGlobalCharStream.row012,ONFirstGlobalCharStream.row013,ONFirstGlobalCharStream.row014,ONFirstGlobalCharStream.row015,ONFirstGlobalCharStream.row016,ONFirstGlobalCharStream.row017,ONFirstGlobalCharStream.row018,ONFirstGlobalCharStream.row019,ONFirstGlobalCharStream.row020,ONFirstGlobalCharStream.row021,ONFirstGlobalCharStream.row022,ONFirstGlobalCharStream.row023,ONFirstGlobalCharStream.row024,ONFirstGlobalCharStream.row025,ONFirstGlobalCharStream.row026,ONFirstGlobalCharStream.row027,ONFirstGlobalCharStream.row028,ONFirstGlobalCharStream.row029,ONFirstGlobalCharStream.row030,ONFirstGlobalCharStream.row031,ONFirstGlobalCharStream.row032,ONFirstGlobalCharStream.row033,ONFirstGlobalCharStream.row034,ONFirstGlobalCharStream.row035,ONFirstGlobalCharStream.row036,ONFirstGlobalCharStream.row037,ONFirstGlobalCharStream.row038,ONFirstGlobalCharStream.row039,ONFirstGlobalCharStream.row040,ONFirstGlobalCharStream.row041,ONFirstGlobalCharStream.row042,ONFirstGlobalCharStream.row043,ONFirstGlobalCharStream.row044,ONFirstGlobalCharStream.row045,ONFirstGlobalCharStream.row046,ONFirstGlobalCharStream.row047,ONFirstGlobalCharStream.row048,ONFirstGlobalCharStream.row049,ONFirstGlobalCharStream.row050,ONFirstGlobalCharStream.row051,ONFirstGlobalCharStream.row052,ONFirstGlobalCharStream.row053,ONFirstGlobalCharStream.row054,ONFirstGlobalCharStream.row055,ONFirstGlobalCharStream.row056,ONFirstGlobalCharStream.row057,ONFirstGlobalCharStream.row058,ONFirstGlobalCharStream.row059,ONFirstGlobalCharStream.row060,ONFirstGlobalCharStream.row061,ONFirstGlobalCharStream.row062,ONFirstGlobalCharStream.row063,ONFirstGlobalCharStream.row064,ONFirstGlobalCharStream.row065,ONFirstGlobalCharStream.row066,ONFirstGlobalCharStream.row067,ONFirstGlobalCharStream.row068,ONFirstGlobalCharStream.row069,ONFirstGlobalCharStream.row070,ONFirstGlobalCharStream.row071,ONFirstGlobalCharStream.row072,ONFirstGlobalCharStream.row073,ONFirstGlobalCharStream.row074,ONFirstGlobalCharStream.row075,ONFirstGlobalCharStream.row076,ONFirstGlobalCharStream.row077,ONFirstGlobalCharStream.row078,ONFirstGlobalCharStream.row079,ONFirstGlobalCharStream.row080,ONFirstGlobalCharStream.row081,ONFirstGlobalCharStream.row082,ONFirstGlobalCharStream.row083,ONFirstGlobalCharStream.row084,ONFirstGlobalCharStream.row085,ONFirstGlobalCharStream.row086,ONFirstGlobalCharStream.row087,ONFirstGlobalCharStream.row088,ONFirstGlobalCharStream.row089,ONFirstGlobalCharStream.row090,ONFirstGlobalCharStream.row091,ONFirstGlobalCharStream.row092,ONFirstGlobalCharStream.row093,ONFirstGlobalCharStream.row094,ONFirstGlobalCharStream.row095,ONFirstGlobalCharStream.row096,ONFirstGlobalCharStream.row097,ONFirstGlobalCharStream.row098,ONFirstGlobalCharStream.row099,ONFirstGlobalCharStream.row100,ONFirstGlobalCharStream.row101,ONFirstGlobalCharStream.row102,ONFirstGlobalCharStream.row103,ONFirstGlobalCharStream.row104,ONFirstGlobalCharStream.row105,ONFirstGlobalCharStream.row106,ONFirstGlobalCharStream.row107,ONFirstGlobalCharStream.row108,ONFirstGlobalCharStream.row109,ONFirstGlobalCharStream.row110,ONFirstGlobalCharStream.row111,ONFirstGlobalCharStream.row112,ONFirstGlobalCharStream.row113,ONFirstGlobalCharStream.row114,ONFirstGlobalCharStream.row115,ONFirstGlobalCharStream.row116,ONFirstGlobalCharStream.row117,ONFirstGlobalCharStream.row118,ONFirstGlobalCharStream.row119,ONFirstGlobalCharStream.row120,ONFirstGlobalCharStream.row121,ONFirstGlobalCharStream.row122,ONFirstGlobalCharStream.row123,ONFirstGlobalCharStream.row124,ONFirstGlobalCharStream.row125,ONFirstGlobalCharStream.row126,ONFirstGlobalCharStream.row127,ONFirstGlobalCharStream.row128,ONFirstGlobalCharStream.row129,ONFirstGlobalCharStream.row130,ONFirstGlobalCharStream.row131,ONFirstGlobalCharStream.row132,ONFirstGlobalCharStream.row133,ONFirstGlobalCharStream.row134,ONFirstGlobalCharStream.row135,ONFirstGlobalCharStream.row136,ONFirstGlobalCharStream.row137,ONFirstGlobalCharStream.row138,ONFirstGlobalCharStream.row139,ONFirstGlobalCharStream.row140,ONFirstGlobalCharStream.row141,ONFirstGlobalCharStream.row142,ONFirstGlobalCharStream.row143,ONFirstGlobalCharStream.row144,ONFirstGlobalCharStream.row145,ONFirstGlobalCharStream.row146,ONFirstGlobalCharStream.row147,ONFirstGlobalCharStream.row148,ONFirstGlobalCharStream.row149,ONFirstGlobalCharStream.row150,ONFirstGlobalCharStream.row151,ONFirstGlobalCharStream.row152,ONFirstGlobalCharStream.row153]
def literalRows (i : Fin 154) : String := rowArray[i.val]!
theorem row_refs : List.ofFn literalRows = ONFirstGlobalCharStream.rows := by rfl
theorem decomposition : firstSeed = ONFirstGlobalCharStream.header ++ "\n" ++ rowStream (List.ofFn literalRows) ++ "" := by
  rw [row_refs]
  exact ONFirstGlobalCharStream.decomposition
theorem header_ok : ∀ c ∈ ONFirstGlobalCharStream.header.toList, c ≠ '\n' := by
  have hn : '\n' ∉ ONFirstGlobalCharStream.header.toList := by decide +kernel
  intro c hc h
  exact hn (h ▸ hc)
theorem row_equations (i : Fin 154) : ModeOneSeedStream.entries (literalRows i).toList =
    List.ofFn (fun j : Fin 154 => nativeEntry CFSG.Models.MatrixGroups.ON.rows1 i.val j.val) := by
  fin_cases i
  · exact ONanFirstRow0000.row_eq
  · exact ONanFirstRow0001.row_eq
  · exact ONanFirstRow0002.row_eq
  · exact ONanFirstRow0003.row_eq
  · exact ONanFirstRow0004.row_eq
  · exact ONanFirstRow0005.row_eq
  · exact ONanFirstRow0006.row_eq
  · exact ONanFirstRow0007.row_eq
  · exact ONanFirstRow0008.row_eq
  · exact ONanFirstRow0009.row_eq
  · exact ONanFirstRow0010.row_eq
  · exact ONanFirstRow0011.row_eq
  · exact ONanFirstRow0012.row_eq
  · exact ONanFirstRow0013.row_eq
  · exact ONanFirstRow0014.row_eq
  · exact ONanFirstRow0015.row_eq
  · exact ONanFirstRow0016.row_eq
  · exact ONanFirstRow0017.row_eq
  · exact ONanFirstRow0018.row_eq
  · exact ONanFirstRow0019.row_eq
  · exact ONanFirstRow0020.row_eq
  · exact ONanFirstRow0021.row_eq
  · exact ONanFirstRow0022.row_eq
  · exact ONanFirstRow0023.row_eq
  · exact ONanFirstRow0024.row_eq
  · exact ONanFirstRow0025.row_eq
  · exact ONanFirstRow0026.row_eq
  · exact ONanFirstRow0027.row_eq
  · exact ONanFirstRow0028.row_eq
  · exact ONanFirstRow0029.row_eq
  · exact ONanFirstRow0030.row_eq
  · exact ONanFirstRow0031.row_eq
  · exact ONanFirstRow0032.row_eq
  · exact ONanFirstRow0033.row_eq
  · exact ONanFirstRow0034.row_eq
  · exact ONanFirstRow0035.row_eq
  · exact ONanFirstRow0036.row_eq
  · exact ONanFirstRow0037.row_eq
  · exact ONanFirstRow0038.row_eq
  · exact ONanFirstRow0039.row_eq
  · exact ONanFirstRow0040.row_eq
  · exact ONanFirstRow0041.row_eq
  · exact ONanFirstRow0042.row_eq
  · exact ONanFirstRow0043.row_eq
  · exact ONanFirstRow0044.row_eq
  · exact ONanFirstRow0045.row_eq
  · exact ONanFirstRow0046.row_eq
  · exact ONanFirstRow0047.row_eq
  · exact ONanFirstRow0048.row_eq
  · exact ONanFirstRow0049.row_eq
  · exact ONanFirstRow0050.row_eq
  · exact ONanFirstRow0051.row_eq
  · exact ONanFirstRow0052.row_eq
  · exact ONanFirstRow0053.row_eq
  · exact ONanFirstRow0054.row_eq
  · exact ONanFirstRow0055.row_eq
  · exact ONanFirstRow0056.row_eq
  · exact ONanFirstRow0057.row_eq
  · exact ONanFirstRow0058.row_eq
  · exact ONanFirstRow0059.row_eq
  · exact ONanFirstRow0060.row_eq
  · exact ONanFirstRow0061.row_eq
  · exact ONanFirstRow0062.row_eq
  · exact ONanFirstRow0063.row_eq
  · exact ONanFirstRow0064.row_eq
  · exact ONanFirstRow0065.row_eq
  · exact ONanFirstRow0066.row_eq
  · exact ONanFirstRow0067.row_eq
  · exact ONanFirstRow0068.row_eq
  · exact ONanFirstRow0069.row_eq
  · exact ONanFirstRow0070.row_eq
  · exact ONanFirstRow0071.row_eq
  · exact ONanFirstRow0072.row_eq
  · exact ONanFirstRow0073.row_eq
  · exact ONanFirstRow0074.row_eq
  · exact ONanFirstRow0075.row_eq
  · exact ONanFirstRow0076.row_eq
  · exact ONanFirstRow0077.row_eq
  · exact ONanFirstRow0078.row_eq
  · exact ONanFirstRow0079.row_eq
  · exact ONanFirstRow0080.row_eq
  · exact ONanFirstRow0081.row_eq
  · exact ONanFirstRow0082.row_eq
  · exact ONanFirstRow0083.row_eq
  · exact ONanFirstRow0084.row_eq
  · exact ONanFirstRow0085.row_eq
  · exact ONanFirstRow0086.row_eq
  · exact ONanFirstRow0087.row_eq
  · exact ONanFirstRow0088.row_eq
  · exact ONanFirstRow0089.row_eq
  · exact ONanFirstRow0090.row_eq
  · exact ONanFirstRow0091.row_eq
  · exact ONanFirstRow0092.row_eq
  · exact ONanFirstRow0093.row_eq
  · exact ONanFirstRow0094.row_eq
  · exact ONanFirstRow0095.row_eq
  · exact ONanFirstRow0096.row_eq
  · exact ONanFirstRow0097.row_eq
  · exact ONanFirstRow0098.row_eq
  · exact ONanFirstRow0099.row_eq
  · exact ONanFirstRow0100.row_eq
  · exact ONanFirstRow0101.row_eq
  · exact ONanFirstRow0102.row_eq
  · exact ONanFirstRow0103.row_eq
  · exact ONanFirstRow0104.row_eq
  · exact ONanFirstRow0105.row_eq
  · exact ONanFirstRow0106.row_eq
  · exact ONanFirstRow0107.row_eq
  · exact ONanFirstRow0108.row_eq
  · exact ONanFirstRow0109.row_eq
  · exact ONanFirstRow0110.row_eq
  · exact ONanFirstRow0111.row_eq
  · exact ONanFirstRow0112.row_eq
  · exact ONanFirstRow0113.row_eq
  · exact ONanFirstRow0114.row_eq
  · exact ONanFirstRow0115.row_eq
  · exact ONanFirstRow0116.row_eq
  · exact ONanFirstRow0117.row_eq
  · exact ONanFirstRow0118.row_eq
  · exact ONanFirstRow0119.row_eq
  · exact ONanFirstRow0120.row_eq
  · exact ONanFirstRow0121.row_eq
  · exact ONanFirstRow0122.row_eq
  · exact ONanFirstRow0123.row_eq
  · exact ONanFirstRow0124.row_eq
  · exact ONanFirstRow0125.row_eq
  · exact ONanFirstRow0126.row_eq
  · exact ONanFirstRow0127.row_eq
  · exact ONanFirstRow0128.row_eq
  · exact ONanFirstRow0129.row_eq
  · exact ONanFirstRow0130.row_eq
  · exact ONanFirstRow0131.row_eq
  · exact ONanFirstRow0132.row_eq
  · exact ONanFirstRow0133.row_eq
  · exact ONanFirstRow0134.row_eq
  · exact ONanFirstRow0135.row_eq
  · exact ONanFirstRow0136.row_eq
  · exact ONanFirstRow0137.row_eq
  · exact ONanFirstRow0138.row_eq
  · exact ONanFirstRow0139.row_eq
  · exact ONanFirstRow0140.row_eq
  · exact ONanFirstRow0141.row_eq
  · exact ONanFirstRow0142.row_eq
  · exact ONanFirstRow0143.row_eq
  · exact ONanFirstRow0144.row_eq
  · exact ONanFirstRow0145.row_eq
  · exact ONanFirstRow0146.row_eq
  · exact ONanFirstRow0147.row_eq
  · exact ONanFirstRow0148.row_eq
  · exact ONanFirstRow0149.row_eq
  · exact ONanFirstRow0150.row_eq
  · exact ONanFirstRow0151.row_eq
  · exact ONanFirstRow0152.row_eq
  · exact ONanFirstRow0153.row_eq
theorem matrix_eq : CFSG.Blueprint.NativeSporadic.decode 3 154 1 firstSeed =
    CFSG.Models.MatrixData.matrix 3 154 CFSG.Models.MatrixGroups.ON.rows1 :=
  matrix_eq_of_rows 3 154 (by decide) firstSeed ONFirstGlobalCharStream.header literalRows CFSG.Models.MatrixGroups.ON.rows1
    decomposition header_ok row_equations
end SymmetricSubgroupAsymptotics.ONanFirstCheckedRowsMatrixSpliced
