import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.ModeOneSeedRows
import SymmetricSubgroupAsymptotics.ONSecondGlobalCharStream
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0000_0001_0002_0003_0004_0005_0006_0007
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0008_0009_0010_0011_0012_0013_0014_0015
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0016_0017_0018_0019_0020_0021_0022_0023
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0024_0025_0026_0027_0028_0029_0030_0031
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0032_0033_0034_0035_0036_0037_0038_0039
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0040_0041_0042_0043_0044_0045_0046_0047
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0048_0049_0050_0051_0052_0053_0054_0055
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0056_0057_0058_0059_0060_0061_0062_0063
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0064_0065_0066_0067_0068_0069_0070_0071
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0072_0073_0074_0075_0076_0077_0078_0079
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0080_0081_0082_0083_0084_0085_0086_0087
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0088_0089_0090_0091_0092_0093_0094_0095
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0096_0097_0098_0099_0100_0101_0102_0103
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0104_0105_0106_0107_0108_0109_0110_0111
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0112_0113_0114_0115_0116_0117_0118_0119
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0120_0121_0122_0123_0124_0125_0126_0127
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0128_0129_0130_0131_0132_0133_0134_0135
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0136_0137_0138_0139_0140_0141_0142_0143
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0144_0145_0146_0147_0148_0149_0150_0151
import SymmetricSubgroupAsymptotics.ONanSecondRowsProofBatch0152_0153
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
namespace SymmetricSubgroupAsymptotics.ONanSecondCheckedRowsMatrixSpliced
open ModeOneSeedRows ActualNativeModeOneMatrixEquivalence UpstreamONanMatrixSeeds
def rowArray : Array String := #[ONSecondGlobalCharStream.row000,ONSecondGlobalCharStream.row001,ONSecondGlobalCharStream.row002,ONSecondGlobalCharStream.row003,ONSecondGlobalCharStream.row004,ONSecondGlobalCharStream.row005,ONSecondGlobalCharStream.row006,ONSecondGlobalCharStream.row007,ONSecondGlobalCharStream.row008,ONSecondGlobalCharStream.row009,ONSecondGlobalCharStream.row010,ONSecondGlobalCharStream.row011,ONSecondGlobalCharStream.row012,ONSecondGlobalCharStream.row013,ONSecondGlobalCharStream.row014,ONSecondGlobalCharStream.row015,ONSecondGlobalCharStream.row016,ONSecondGlobalCharStream.row017,ONSecondGlobalCharStream.row018,ONSecondGlobalCharStream.row019,ONSecondGlobalCharStream.row020,ONSecondGlobalCharStream.row021,ONSecondGlobalCharStream.row022,ONSecondGlobalCharStream.row023,ONSecondGlobalCharStream.row024,ONSecondGlobalCharStream.row025,ONSecondGlobalCharStream.row026,ONSecondGlobalCharStream.row027,ONSecondGlobalCharStream.row028,ONSecondGlobalCharStream.row029,ONSecondGlobalCharStream.row030,ONSecondGlobalCharStream.row031,ONSecondGlobalCharStream.row032,ONSecondGlobalCharStream.row033,ONSecondGlobalCharStream.row034,ONSecondGlobalCharStream.row035,ONSecondGlobalCharStream.row036,ONSecondGlobalCharStream.row037,ONSecondGlobalCharStream.row038,ONSecondGlobalCharStream.row039,ONSecondGlobalCharStream.row040,ONSecondGlobalCharStream.row041,ONSecondGlobalCharStream.row042,ONSecondGlobalCharStream.row043,ONSecondGlobalCharStream.row044,ONSecondGlobalCharStream.row045,ONSecondGlobalCharStream.row046,ONSecondGlobalCharStream.row047,ONSecondGlobalCharStream.row048,ONSecondGlobalCharStream.row049,ONSecondGlobalCharStream.row050,ONSecondGlobalCharStream.row051,ONSecondGlobalCharStream.row052,ONSecondGlobalCharStream.row053,ONSecondGlobalCharStream.row054,ONSecondGlobalCharStream.row055,ONSecondGlobalCharStream.row056,ONSecondGlobalCharStream.row057,ONSecondGlobalCharStream.row058,ONSecondGlobalCharStream.row059,ONSecondGlobalCharStream.row060,ONSecondGlobalCharStream.row061,ONSecondGlobalCharStream.row062,ONSecondGlobalCharStream.row063,ONSecondGlobalCharStream.row064,ONSecondGlobalCharStream.row065,ONSecondGlobalCharStream.row066,ONSecondGlobalCharStream.row067,ONSecondGlobalCharStream.row068,ONSecondGlobalCharStream.row069,ONSecondGlobalCharStream.row070,ONSecondGlobalCharStream.row071,ONSecondGlobalCharStream.row072,ONSecondGlobalCharStream.row073,ONSecondGlobalCharStream.row074,ONSecondGlobalCharStream.row075,ONSecondGlobalCharStream.row076,ONSecondGlobalCharStream.row077,ONSecondGlobalCharStream.row078,ONSecondGlobalCharStream.row079,ONSecondGlobalCharStream.row080,ONSecondGlobalCharStream.row081,ONSecondGlobalCharStream.row082,ONSecondGlobalCharStream.row083,ONSecondGlobalCharStream.row084,ONSecondGlobalCharStream.row085,ONSecondGlobalCharStream.row086,ONSecondGlobalCharStream.row087,ONSecondGlobalCharStream.row088,ONSecondGlobalCharStream.row089,ONSecondGlobalCharStream.row090,ONSecondGlobalCharStream.row091,ONSecondGlobalCharStream.row092,ONSecondGlobalCharStream.row093,ONSecondGlobalCharStream.row094,ONSecondGlobalCharStream.row095,ONSecondGlobalCharStream.row096,ONSecondGlobalCharStream.row097,ONSecondGlobalCharStream.row098,ONSecondGlobalCharStream.row099,ONSecondGlobalCharStream.row100,ONSecondGlobalCharStream.row101,ONSecondGlobalCharStream.row102,ONSecondGlobalCharStream.row103,ONSecondGlobalCharStream.row104,ONSecondGlobalCharStream.row105,ONSecondGlobalCharStream.row106,ONSecondGlobalCharStream.row107,ONSecondGlobalCharStream.row108,ONSecondGlobalCharStream.row109,ONSecondGlobalCharStream.row110,ONSecondGlobalCharStream.row111,ONSecondGlobalCharStream.row112,ONSecondGlobalCharStream.row113,ONSecondGlobalCharStream.row114,ONSecondGlobalCharStream.row115,ONSecondGlobalCharStream.row116,ONSecondGlobalCharStream.row117,ONSecondGlobalCharStream.row118,ONSecondGlobalCharStream.row119,ONSecondGlobalCharStream.row120,ONSecondGlobalCharStream.row121,ONSecondGlobalCharStream.row122,ONSecondGlobalCharStream.row123,ONSecondGlobalCharStream.row124,ONSecondGlobalCharStream.row125,ONSecondGlobalCharStream.row126,ONSecondGlobalCharStream.row127,ONSecondGlobalCharStream.row128,ONSecondGlobalCharStream.row129,ONSecondGlobalCharStream.row130,ONSecondGlobalCharStream.row131,ONSecondGlobalCharStream.row132,ONSecondGlobalCharStream.row133,ONSecondGlobalCharStream.row134,ONSecondGlobalCharStream.row135,ONSecondGlobalCharStream.row136,ONSecondGlobalCharStream.row137,ONSecondGlobalCharStream.row138,ONSecondGlobalCharStream.row139,ONSecondGlobalCharStream.row140,ONSecondGlobalCharStream.row141,ONSecondGlobalCharStream.row142,ONSecondGlobalCharStream.row143,ONSecondGlobalCharStream.row144,ONSecondGlobalCharStream.row145,ONSecondGlobalCharStream.row146,ONSecondGlobalCharStream.row147,ONSecondGlobalCharStream.row148,ONSecondGlobalCharStream.row149,ONSecondGlobalCharStream.row150,ONSecondGlobalCharStream.row151,ONSecondGlobalCharStream.row152,ONSecondGlobalCharStream.row153]
def literalRows (i : Fin 154) : String := rowArray[i.val]!
theorem row_refs : List.ofFn literalRows = ONSecondGlobalCharStream.rows := by rfl
theorem decomposition : secondSeed = ONSecondGlobalCharStream.header ++ "\n" ++ rowStream (List.ofFn literalRows) ++ "" := by
  rw [row_refs]
  exact ONSecondGlobalCharStream.decomposition
theorem header_ok : ∀ c ∈ ONSecondGlobalCharStream.header.toList, c ≠ '\n' := by
  have hn : '\n' ∉ ONSecondGlobalCharStream.header.toList := by decide +kernel
  intro c hc h
  exact hn (h ▸ hc)
theorem row_equations (i : Fin 154) : ModeOneSeedStream.entries (literalRows i).toList =
    List.ofFn (fun j : Fin 154 => nativeEntry CFSG.Models.MatrixGroups.ON.rows2 i.val j.val) := by
  fin_cases i
  · exact ONanSecondRow0000.row_eq
  · exact ONanSecondRow0001.row_eq
  · exact ONanSecondRow0002.row_eq
  · exact ONanSecondRow0003.row_eq
  · exact ONanSecondRow0004.row_eq
  · exact ONanSecondRow0005.row_eq
  · exact ONanSecondRow0006.row_eq
  · exact ONanSecondRow0007.row_eq
  · exact ONanSecondRow0008.row_eq
  · exact ONanSecondRow0009.row_eq
  · exact ONanSecondRow0010.row_eq
  · exact ONanSecondRow0011.row_eq
  · exact ONanSecondRow0012.row_eq
  · exact ONanSecondRow0013.row_eq
  · exact ONanSecondRow0014.row_eq
  · exact ONanSecondRow0015.row_eq
  · exact ONanSecondRow0016.row_eq
  · exact ONanSecondRow0017.row_eq
  · exact ONanSecondRow0018.row_eq
  · exact ONanSecondRow0019.row_eq
  · exact ONanSecondRow0020.row_eq
  · exact ONanSecondRow0021.row_eq
  · exact ONanSecondRow0022.row_eq
  · exact ONanSecondRow0023.row_eq
  · exact ONanSecondRow0024.row_eq
  · exact ONanSecondRow0025.row_eq
  · exact ONanSecondRow0026.row_eq
  · exact ONanSecondRow0027.row_eq
  · exact ONanSecondRow0028.row_eq
  · exact ONanSecondRow0029.row_eq
  · exact ONanSecondRow0030.row_eq
  · exact ONanSecondRow0031.row_eq
  · exact ONanSecondRow0032.row_eq
  · exact ONanSecondRow0033.row_eq
  · exact ONanSecondRow0034.row_eq
  · exact ONanSecondRow0035.row_eq
  · exact ONanSecondRow0036.row_eq
  · exact ONanSecondRow0037.row_eq
  · exact ONanSecondRow0038.row_eq
  · exact ONanSecondRow0039.row_eq
  · exact ONanSecondRow0040.row_eq
  · exact ONanSecondRow0041.row_eq
  · exact ONanSecondRow0042.row_eq
  · exact ONanSecondRow0043.row_eq
  · exact ONanSecondRow0044.row_eq
  · exact ONanSecondRow0045.row_eq
  · exact ONanSecondRow0046.row_eq
  · exact ONanSecondRow0047.row_eq
  · exact ONanSecondRow0048.row_eq
  · exact ONanSecondRow0049.row_eq
  · exact ONanSecondRow0050.row_eq
  · exact ONanSecondRow0051.row_eq
  · exact ONanSecondRow0052.row_eq
  · exact ONanSecondRow0053.row_eq
  · exact ONanSecondRow0054.row_eq
  · exact ONanSecondRow0055.row_eq
  · exact ONanSecondRow0056.row_eq
  · exact ONanSecondRow0057.row_eq
  · exact ONanSecondRow0058.row_eq
  · exact ONanSecondRow0059.row_eq
  · exact ONanSecondRow0060.row_eq
  · exact ONanSecondRow0061.row_eq
  · exact ONanSecondRow0062.row_eq
  · exact ONanSecondRow0063.row_eq
  · exact ONanSecondRow0064.row_eq
  · exact ONanSecondRow0065.row_eq
  · exact ONanSecondRow0066.row_eq
  · exact ONanSecondRow0067.row_eq
  · exact ONanSecondRow0068.row_eq
  · exact ONanSecondRow0069.row_eq
  · exact ONanSecondRow0070.row_eq
  · exact ONanSecondRow0071.row_eq
  · exact ONanSecondRow0072.row_eq
  · exact ONanSecondRow0073.row_eq
  · exact ONanSecondRow0074.row_eq
  · exact ONanSecondRow0075.row_eq
  · exact ONanSecondRow0076.row_eq
  · exact ONanSecondRow0077.row_eq
  · exact ONanSecondRow0078.row_eq
  · exact ONanSecondRow0079.row_eq
  · exact ONanSecondRow0080.row_eq
  · exact ONanSecondRow0081.row_eq
  · exact ONanSecondRow0082.row_eq
  · exact ONanSecondRow0083.row_eq
  · exact ONanSecondRow0084.row_eq
  · exact ONanSecondRow0085.row_eq
  · exact ONanSecondRow0086.row_eq
  · exact ONanSecondRow0087.row_eq
  · exact ONanSecondRow0088.row_eq
  · exact ONanSecondRow0089.row_eq
  · exact ONanSecondRow0090.row_eq
  · exact ONanSecondRow0091.row_eq
  · exact ONanSecondRow0092.row_eq
  · exact ONanSecondRow0093.row_eq
  · exact ONanSecondRow0094.row_eq
  · exact ONanSecondRow0095.row_eq
  · exact ONanSecondRow0096.row_eq
  · exact ONanSecondRow0097.row_eq
  · exact ONanSecondRow0098.row_eq
  · exact ONanSecondRow0099.row_eq
  · exact ONanSecondRow0100.row_eq
  · exact ONanSecondRow0101.row_eq
  · exact ONanSecondRow0102.row_eq
  · exact ONanSecondRow0103.row_eq
  · exact ONanSecondRow0104.row_eq
  · exact ONanSecondRow0105.row_eq
  · exact ONanSecondRow0106.row_eq
  · exact ONanSecondRow0107.row_eq
  · exact ONanSecondRow0108.row_eq
  · exact ONanSecondRow0109.row_eq
  · exact ONanSecondRow0110.row_eq
  · exact ONanSecondRow0111.row_eq
  · exact ONanSecondRow0112.row_eq
  · exact ONanSecondRow0113.row_eq
  · exact ONanSecondRow0114.row_eq
  · exact ONanSecondRow0115.row_eq
  · exact ONanSecondRow0116.row_eq
  · exact ONanSecondRow0117.row_eq
  · exact ONanSecondRow0118.row_eq
  · exact ONanSecondRow0119.row_eq
  · exact ONanSecondRow0120.row_eq
  · exact ONanSecondRow0121.row_eq
  · exact ONanSecondRow0122.row_eq
  · exact ONanSecondRow0123.row_eq
  · exact ONanSecondRow0124.row_eq
  · exact ONanSecondRow0125.row_eq
  · exact ONanSecondRow0126.row_eq
  · exact ONanSecondRow0127.row_eq
  · exact ONanSecondRow0128.row_eq
  · exact ONanSecondRow0129.row_eq
  · exact ONanSecondRow0130.row_eq
  · exact ONanSecondRow0131.row_eq
  · exact ONanSecondRow0132.row_eq
  · exact ONanSecondRow0133.row_eq
  · exact ONanSecondRow0134.row_eq
  · exact ONanSecondRow0135.row_eq
  · exact ONanSecondRow0136.row_eq
  · exact ONanSecondRow0137.row_eq
  · exact ONanSecondRow0138.row_eq
  · exact ONanSecondRow0139.row_eq
  · exact ONanSecondRow0140.row_eq
  · exact ONanSecondRow0141.row_eq
  · exact ONanSecondRow0142.row_eq
  · exact ONanSecondRow0143.row_eq
  · exact ONanSecondRow0144.row_eq
  · exact ONanSecondRow0145.row_eq
  · exact ONanSecondRow0146.row_eq
  · exact ONanSecondRow0147.row_eq
  · exact ONanSecondRow0148.row_eq
  · exact ONanSecondRow0149.row_eq
  · exact ONanSecondRow0150.row_eq
  · exact ONanSecondRow0151.row_eq
  · exact ONanSecondRow0152.row_eq
  · exact ONanSecondRow0153.row_eq
theorem matrix_eq : CFSG.Blueprint.NativeSporadic.decode 3 154 1 secondSeed =
    CFSG.Models.MatrixData.matrix 3 154 CFSG.Models.MatrixGroups.ON.rows2 :=
  matrix_eq_of_rows 3 154 (by decide) secondSeed ONSecondGlobalCharStream.header literalRows CFSG.Models.MatrixGroups.ON.rows2
    decomposition header_ok row_equations
end SymmetricSubgroupAsymptotics.ONanSecondCheckedRowsMatrixSpliced
