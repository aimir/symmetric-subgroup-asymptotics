import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.MatrixKroneckerProductReflection
import Mathlib.Tactic.FinCases
section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches00
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def B3_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1114132
  | 1 => 1638402
  | 2 => 1638534
  | 3 => 1641984
  | 4 => 1114118
  | 5 => 1645568
  | 6 => 9216
  | 7 => 1638407
  | 8 => 1132544
  | 9 => 1674240
  | 10 => 1246208
  | 11 => 1902592
  | 12 => 1641480
  | 13 => 1639424
  | 14 => 1640448
  | 15 => 1641504
  | 16 => 2686976
  | 17 => 1639488
  | 18 => 2304
  | 19 => 1114112
  | 20 => 65536
  | 21 => 1572864
  | _ => 0

def B3_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 34359738368
  | 1 => 34360788000
  | 2 => 34360787969
  | 3 => 1152921504606846976
  | 4 => 1
  | 5 => 37778931862957161709568
  | 6 => 38685626227668133590597632
  | 7 => 1024
  | 8 => 1237940039285380274899124224
  | 9 => 32768
  | 10 => 38723443207101828164517888
  | 11 => 1237978999997850535015251968
  | 12 => 33554432
  | 13 => 1073741824
  | 14 => 1099511627776
  | 15 => 35184372088832
  | 16 => 1307304615035015937398043345953
  | 17 => 1125899906842624
  | 18 => 36028797018963968
  | 19 => 40564859140852994087999651218464
  | 20 => 40604472013184307769166668006433
  | 21 => 1208925819614629174706176
  | _ => 0

def B3_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 39652766883359836930396127264
  | 1 => 1267650600228229401496736760864
  | 2 => 1307264682665953191010920039456
  | 3 => 1190076201566209056
  | 4 => 1307264681485361570293508735008
  | 5 => 37189881331450912
  | 6 => 36029896530591744
  | 7 => 41872083888788702418188011308064
  | 8 => 1125934300135456
  | 9 => 37154698033103904
  | 10 => 36028797053567008
  | 11 => 1125899940430880
  | 12 => 1237940039322534971858486304
  | 13 => 36028797052519456
  | 14 => 1125899940398112
  | 15 => 1208925856769326134068256
  | 16 => 33555457
  | 17 => 37778967891754214229024
  | 18 => 36894614047325945856
  | 19 => 33554464
  | 20 => 33554432
  | 21 => 1056
  | _ => 0

def B3_digit (i j : Fin 22) : ℕ := packedDigit 1 (B3_lowColumnCode j) i.val

private theorem B3_bound_00 : ∀ j : Fin 22,B3_digit 0 j<2 := by decide +kernel

private theorem B3_bound_01 : ∀ j : Fin 22,B3_digit 1 j<2 := by decide +kernel

private theorem B3_bound_02 : ∀ j : Fin 22,B3_digit 2 j<2 := by decide +kernel

private theorem B3_bound_03 : ∀ j : Fin 22,B3_digit 3 j<2 := by decide +kernel

private theorem B3_bound_04 : ∀ j : Fin 22,B3_digit 4 j<2 := by decide +kernel

private theorem B3_bound_05 : ∀ j : Fin 22,B3_digit 5 j<2 := by decide +kernel

private theorem B3_bound_06 : ∀ j : Fin 22,B3_digit 6 j<2 := by decide +kernel

private theorem B3_bound_07 : ∀ j : Fin 22,B3_digit 7 j<2 := by decide +kernel

private theorem B3_bound_08 : ∀ j : Fin 22,B3_digit 8 j<2 := by decide +kernel

private theorem B3_bound_09 : ∀ j : Fin 22,B3_digit 9 j<2 := by decide +kernel

private theorem B3_bound_10 : ∀ j : Fin 22,B3_digit 10 j<2 := by decide +kernel

private theorem B3_bound_11 : ∀ j : Fin 22,B3_digit 11 j<2 := by decide +kernel

private theorem B3_bound_12 : ∀ j : Fin 22,B3_digit 12 j<2 := by decide +kernel

private theorem B3_bound_13 : ∀ j : Fin 22,B3_digit 13 j<2 := by decide +kernel

private theorem B3_bound_14 : ∀ j : Fin 22,B3_digit 14 j<2 := by decide +kernel

private theorem B3_bound_15 : ∀ j : Fin 22,B3_digit 15 j<2 := by decide +kernel

private theorem B3_bound_16 : ∀ j : Fin 22,B3_digit 16 j<2 := by decide +kernel

private theorem B3_bound_17 : ∀ j : Fin 22,B3_digit 17 j<2 := by decide +kernel

private theorem B3_bound_18 : ∀ j : Fin 22,B3_digit 18 j<2 := by decide +kernel

private theorem B3_bound_19 : ∀ j : Fin 22,B3_digit 19 j<2 := by decide +kernel

private theorem B3_bound_20 : ∀ j : Fin 22,B3_digit 20 j<2 := by decide +kernel

private theorem B3_bound_21 : ∀ j : Fin 22,B3_digit 21 j<2 := by decide +kernel

theorem B3_bound : ∀ i j : Fin 22,B3_digit i j<2 := by
  intro i j
  fin_cases i
  · exact B3_bound_00 j
  · exact B3_bound_01 j
  · exact B3_bound_02 j
  · exact B3_bound_03 j
  · exact B3_bound_04 j
  · exact B3_bound_05 j
  · exact B3_bound_06 j
  · exact B3_bound_07 j
  · exact B3_bound_08 j
  · exact B3_bound_09 j
  · exact B3_bound_10 j
  · exact B3_bound_11 j
  · exact B3_bound_12 j
  · exact B3_bound_13 j
  · exact B3_bound_14 j
  · exact B3_bound_15 j
  · exact B3_bound_16 j
  · exact B3_bound_17 j
  · exact B3_bound_18 j
  · exact B3_bound_19 j
  · exact B3_bound_20 j
  · exact B3_bound_21 j

private theorem B3_row_00 : pack 32 (B3_digit 0)=B3_rowCode 0 := by decide +kernel

private theorem B3_row_01 : pack 32 (B3_digit 1)=B3_rowCode 1 := by decide +kernel

private theorem B3_row_02 : pack 32 (B3_digit 2)=B3_rowCode 2 := by decide +kernel

private theorem B3_row_03 : pack 32 (B3_digit 3)=B3_rowCode 3 := by decide +kernel

private theorem B3_row_04 : pack 32 (B3_digit 4)=B3_rowCode 4 := by decide +kernel

private theorem B3_row_05 : pack 32 (B3_digit 5)=B3_rowCode 5 := by decide +kernel

private theorem B3_row_06 : pack 32 (B3_digit 6)=B3_rowCode 6 := by decide +kernel

private theorem B3_row_07 : pack 32 (B3_digit 7)=B3_rowCode 7 := by decide +kernel

private theorem B3_row_08 : pack 32 (B3_digit 8)=B3_rowCode 8 := by decide +kernel

private theorem B3_row_09 : pack 32 (B3_digit 9)=B3_rowCode 9 := by decide +kernel

private theorem B3_row_10 : pack 32 (B3_digit 10)=B3_rowCode 10 := by decide +kernel

private theorem B3_row_11 : pack 32 (B3_digit 11)=B3_rowCode 11 := by decide +kernel

private theorem B3_row_12 : pack 32 (B3_digit 12)=B3_rowCode 12 := by decide +kernel

private theorem B3_row_13 : pack 32 (B3_digit 13)=B3_rowCode 13 := by decide +kernel

private theorem B3_row_14 : pack 32 (B3_digit 14)=B3_rowCode 14 := by decide +kernel

private theorem B3_row_15 : pack 32 (B3_digit 15)=B3_rowCode 15 := by decide +kernel

private theorem B3_row_16 : pack 32 (B3_digit 16)=B3_rowCode 16 := by decide +kernel

private theorem B3_row_17 : pack 32 (B3_digit 17)=B3_rowCode 17 := by decide +kernel

private theorem B3_row_18 : pack 32 (B3_digit 18)=B3_rowCode 18 := by decide +kernel

private theorem B3_row_19 : pack 32 (B3_digit 19)=B3_rowCode 19 := by decide +kernel

private theorem B3_row_20 : pack 32 (B3_digit 20)=B3_rowCode 20 := by decide +kernel

private theorem B3_row_21 : pack 32 (B3_digit 21)=B3_rowCode 21 := by decide +kernel

theorem B3_row_binding : ∀ i : Fin 22,pack 32 (B3_digit i)=B3_rowCode i := by
  intro i
  fin_cases i
  · exact B3_row_00
  · exact B3_row_01
  · exact B3_row_02
  · exact B3_row_03
  · exact B3_row_04
  · exact B3_row_05
  · exact B3_row_06
  · exact B3_row_07
  · exact B3_row_08
  · exact B3_row_09
  · exact B3_row_10
  · exact B3_row_11
  · exact B3_row_12
  · exact B3_row_13
  · exact B3_row_14
  · exact B3_row_15
  · exact B3_row_16
  · exact B3_row_17
  · exact B3_row_18
  · exact B3_row_19
  · exact B3_row_20
  · exact B3_row_21

private theorem B3_column_00 : reversePack 32 (fun j : Fin 22 => B3_digit j 0)=B3_columnCode 0 := by decide +kernel

private theorem B3_column_01 : reversePack 32 (fun j : Fin 22 => B3_digit j 1)=B3_columnCode 1 := by decide +kernel

private theorem B3_column_02 : reversePack 32 (fun j : Fin 22 => B3_digit j 2)=B3_columnCode 2 := by decide +kernel

private theorem B3_column_03 : reversePack 32 (fun j : Fin 22 => B3_digit j 3)=B3_columnCode 3 := by decide +kernel

private theorem B3_column_04 : reversePack 32 (fun j : Fin 22 => B3_digit j 4)=B3_columnCode 4 := by decide +kernel

private theorem B3_column_05 : reversePack 32 (fun j : Fin 22 => B3_digit j 5)=B3_columnCode 5 := by decide +kernel

private theorem B3_column_06 : reversePack 32 (fun j : Fin 22 => B3_digit j 6)=B3_columnCode 6 := by decide +kernel

private theorem B3_column_07 : reversePack 32 (fun j : Fin 22 => B3_digit j 7)=B3_columnCode 7 := by decide +kernel

private theorem B3_column_08 : reversePack 32 (fun j : Fin 22 => B3_digit j 8)=B3_columnCode 8 := by decide +kernel

private theorem B3_column_09 : reversePack 32 (fun j : Fin 22 => B3_digit j 9)=B3_columnCode 9 := by decide +kernel

private theorem B3_column_10 : reversePack 32 (fun j : Fin 22 => B3_digit j 10)=B3_columnCode 10 := by decide +kernel

private theorem B3_column_11 : reversePack 32 (fun j : Fin 22 => B3_digit j 11)=B3_columnCode 11 := by decide +kernel

private theorem B3_column_12 : reversePack 32 (fun j : Fin 22 => B3_digit j 12)=B3_columnCode 12 := by decide +kernel

private theorem B3_column_13 : reversePack 32 (fun j : Fin 22 => B3_digit j 13)=B3_columnCode 13 := by decide +kernel

private theorem B3_column_14 : reversePack 32 (fun j : Fin 22 => B3_digit j 14)=B3_columnCode 14 := by decide +kernel

private theorem B3_column_15 : reversePack 32 (fun j : Fin 22 => B3_digit j 15)=B3_columnCode 15 := by decide +kernel

private theorem B3_column_16 : reversePack 32 (fun j : Fin 22 => B3_digit j 16)=B3_columnCode 16 := by decide +kernel

private theorem B3_column_17 : reversePack 32 (fun j : Fin 22 => B3_digit j 17)=B3_columnCode 17 := by decide +kernel

private theorem B3_column_18 : reversePack 32 (fun j : Fin 22 => B3_digit j 18)=B3_columnCode 18 := by decide +kernel

private theorem B3_column_19 : reversePack 32 (fun j : Fin 22 => B3_digit j 19)=B3_columnCode 19 := by decide +kernel

private theorem B3_column_20 : reversePack 32 (fun j : Fin 22 => B3_digit j 20)=B3_columnCode 20 := by decide +kernel

private theorem B3_column_21 : reversePack 32 (fun j : Fin 22 => B3_digit j 21)=B3_columnCode 21 := by decide +kernel

theorem B3_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => B3_digit j i)=B3_columnCode i := by
  intro i
  fin_cases i
  · exact B3_column_00
  · exact B3_column_01
  · exact B3_column_02
  · exact B3_column_03
  · exact B3_column_04
  · exact B3_column_05
  · exact B3_column_06
  · exact B3_column_07
  · exact B3_column_08
  · exact B3_column_09
  · exact B3_column_10
  · exact B3_column_11
  · exact B3_column_12
  · exact B3_column_13
  · exact B3_column_14
  · exact B3_column_15
  · exact B3_column_16
  · exact B3_column_17
  · exact B3_column_18
  · exact B3_column_19
  · exact B3_column_20
  · exact B3_column_21

def B3_data : PackedData 22 2 32 where
  raw := B3_digit
  digit_lt := B3_bound
  rowCode := B3_rowCode
  columnCode := B3_columnCode
  row_binding := B3_row_binding
  column_binding := B3_column_binding

def R03p01_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3201088
  | 1 => 1065473
  | 2 => 1088193
  | 3 => 348160
  | 4 => 3561667
  | 5 => 737280
  | 6 => 3604480
  | 7 => 2152648
  | 8 => 3424256
  | 9 => 1392644
  | 10 => 327680
  | 11 => 3162112
  | 12 => 3494784
  | 13 => 219280
  | 14 => 447136
  | 15 => 344576
  | 16 => 1048576
  | 17 => 230400
  | 18 => 18432
  | 19 => 3571712
  | 20 => 1474560
  | 21 => 1220608
  | _ => 0

def R03p01_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1049632
  | 1 => 1048576
  | 2 => 35184372088832
  | 3 => 34359738368
  | 4 => 36893488147419103232
  | 5 => 1180591620717411303424
  | 6 => 34360787969
  | 7 => 1218638030403798041600
  | 8 => 1152921504606846976
  | 9 => 38960676405179179861024
  | 10 => 38685626227668133590597632
  | 11 => 1237940076178868456679015425
  | 12 => 1218638030403798074369
  | 13 => 40564819207303340847894502572032
  | 14 => 1237979036891338716795142177
  | 15 => 41872122575595521707073339393025
  | 16 => 38723443207101828164517888
  | 17 => 41872122575632415195187507101696
  | 18 => 1307264720446039137657520422912
  | 19 => 33554432
  | 20 => 41872085097715711019403736777761
  | 21 => 39614081258321120233343942657
  | _ => 0

def R03p01_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 37778933024076874121249
  | 1 => 40564819207304493769433469157408
  | 2 => 40564819246264018414159035105312
  | 3 => 35218765414400
  | 4 => 41832469846491094894184418541601
  | 5 => 34394342400
  | 6 => 34635809
  | 7 => 1237978998810025069184548865
  | 8 => 34359771169
  | 9 => 39614081257132168831165300768
  | 10 => 33587200
  | 11 => 34359738401
  | 12 => 1218638065588202668065
  | 13 => 38686806820449969675173888
  | 14 => 1210107564192070999506944
  | 15 => 1152921539000172544
  | 16 => 32
  | 17 => 36028798127308800
  | 18 => 1125934266580992
  | 19 => 1074823201
  | 20 => 1074823200
  | 21 => 1100586418208
  | _ => 0

def R03p01_digit (i j : Fin 22) : ℕ := packedDigit 1 (R03p01_lowColumnCode j) i.val

private theorem R03p01_bound_00 : ∀ j : Fin 22,R03p01_digit 0 j<2 := by decide +kernel

private theorem R03p01_bound_01 : ∀ j : Fin 22,R03p01_digit 1 j<2 := by decide +kernel

private theorem R03p01_bound_02 : ∀ j : Fin 22,R03p01_digit 2 j<2 := by decide +kernel

private theorem R03p01_bound_03 : ∀ j : Fin 22,R03p01_digit 3 j<2 := by decide +kernel

private theorem R03p01_bound_04 : ∀ j : Fin 22,R03p01_digit 4 j<2 := by decide +kernel

private theorem R03p01_bound_05 : ∀ j : Fin 22,R03p01_digit 5 j<2 := by decide +kernel

private theorem R03p01_bound_06 : ∀ j : Fin 22,R03p01_digit 6 j<2 := by decide +kernel

private theorem R03p01_bound_07 : ∀ j : Fin 22,R03p01_digit 7 j<2 := by decide +kernel

private theorem R03p01_bound_08 : ∀ j : Fin 22,R03p01_digit 8 j<2 := by decide +kernel

private theorem R03p01_bound_09 : ∀ j : Fin 22,R03p01_digit 9 j<2 := by decide +kernel

private theorem R03p01_bound_10 : ∀ j : Fin 22,R03p01_digit 10 j<2 := by decide +kernel

private theorem R03p01_bound_11 : ∀ j : Fin 22,R03p01_digit 11 j<2 := by decide +kernel

private theorem R03p01_bound_12 : ∀ j : Fin 22,R03p01_digit 12 j<2 := by decide +kernel

private theorem R03p01_bound_13 : ∀ j : Fin 22,R03p01_digit 13 j<2 := by decide +kernel

private theorem R03p01_bound_14 : ∀ j : Fin 22,R03p01_digit 14 j<2 := by decide +kernel

private theorem R03p01_bound_15 : ∀ j : Fin 22,R03p01_digit 15 j<2 := by decide +kernel

private theorem R03p01_bound_16 : ∀ j : Fin 22,R03p01_digit 16 j<2 := by decide +kernel

private theorem R03p01_bound_17 : ∀ j : Fin 22,R03p01_digit 17 j<2 := by decide +kernel

private theorem R03p01_bound_18 : ∀ j : Fin 22,R03p01_digit 18 j<2 := by decide +kernel

private theorem R03p01_bound_19 : ∀ j : Fin 22,R03p01_digit 19 j<2 := by decide +kernel

private theorem R03p01_bound_20 : ∀ j : Fin 22,R03p01_digit 20 j<2 := by decide +kernel

private theorem R03p01_bound_21 : ∀ j : Fin 22,R03p01_digit 21 j<2 := by decide +kernel

theorem R03p01_bound : ∀ i j : Fin 22,R03p01_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R03p01_bound_00 j
  · exact R03p01_bound_01 j
  · exact R03p01_bound_02 j
  · exact R03p01_bound_03 j
  · exact R03p01_bound_04 j
  · exact R03p01_bound_05 j
  · exact R03p01_bound_06 j
  · exact R03p01_bound_07 j
  · exact R03p01_bound_08 j
  · exact R03p01_bound_09 j
  · exact R03p01_bound_10 j
  · exact R03p01_bound_11 j
  · exact R03p01_bound_12 j
  · exact R03p01_bound_13 j
  · exact R03p01_bound_14 j
  · exact R03p01_bound_15 j
  · exact R03p01_bound_16 j
  · exact R03p01_bound_17 j
  · exact R03p01_bound_18 j
  · exact R03p01_bound_19 j
  · exact R03p01_bound_20 j
  · exact R03p01_bound_21 j

private theorem R03p01_row_00 : pack 32 (R03p01_digit 0)=R03p01_rowCode 0 := by decide +kernel

private theorem R03p01_row_01 : pack 32 (R03p01_digit 1)=R03p01_rowCode 1 := by decide +kernel

private theorem R03p01_row_02 : pack 32 (R03p01_digit 2)=R03p01_rowCode 2 := by decide +kernel

private theorem R03p01_row_03 : pack 32 (R03p01_digit 3)=R03p01_rowCode 3 := by decide +kernel

private theorem R03p01_row_04 : pack 32 (R03p01_digit 4)=R03p01_rowCode 4 := by decide +kernel

private theorem R03p01_row_05 : pack 32 (R03p01_digit 5)=R03p01_rowCode 5 := by decide +kernel

private theorem R03p01_row_06 : pack 32 (R03p01_digit 6)=R03p01_rowCode 6 := by decide +kernel

private theorem R03p01_row_07 : pack 32 (R03p01_digit 7)=R03p01_rowCode 7 := by decide +kernel

private theorem R03p01_row_08 : pack 32 (R03p01_digit 8)=R03p01_rowCode 8 := by decide +kernel

private theorem R03p01_row_09 : pack 32 (R03p01_digit 9)=R03p01_rowCode 9 := by decide +kernel

private theorem R03p01_row_10 : pack 32 (R03p01_digit 10)=R03p01_rowCode 10 := by decide +kernel

private theorem R03p01_row_11 : pack 32 (R03p01_digit 11)=R03p01_rowCode 11 := by decide +kernel

private theorem R03p01_row_12 : pack 32 (R03p01_digit 12)=R03p01_rowCode 12 := by decide +kernel

private theorem R03p01_row_13 : pack 32 (R03p01_digit 13)=R03p01_rowCode 13 := by decide +kernel

private theorem R03p01_row_14 : pack 32 (R03p01_digit 14)=R03p01_rowCode 14 := by decide +kernel

private theorem R03p01_row_15 : pack 32 (R03p01_digit 15)=R03p01_rowCode 15 := by decide +kernel

private theorem R03p01_row_16 : pack 32 (R03p01_digit 16)=R03p01_rowCode 16 := by decide +kernel

private theorem R03p01_row_17 : pack 32 (R03p01_digit 17)=R03p01_rowCode 17 := by decide +kernel

private theorem R03p01_row_18 : pack 32 (R03p01_digit 18)=R03p01_rowCode 18 := by decide +kernel

private theorem R03p01_row_19 : pack 32 (R03p01_digit 19)=R03p01_rowCode 19 := by decide +kernel

private theorem R03p01_row_20 : pack 32 (R03p01_digit 20)=R03p01_rowCode 20 := by decide +kernel

private theorem R03p01_row_21 : pack 32 (R03p01_digit 21)=R03p01_rowCode 21 := by decide +kernel

theorem R03p01_row_binding : ∀ i : Fin 22,pack 32 (R03p01_digit i)=R03p01_rowCode i := by
  intro i
  fin_cases i
  · exact R03p01_row_00
  · exact R03p01_row_01
  · exact R03p01_row_02
  · exact R03p01_row_03
  · exact R03p01_row_04
  · exact R03p01_row_05
  · exact R03p01_row_06
  · exact R03p01_row_07
  · exact R03p01_row_08
  · exact R03p01_row_09
  · exact R03p01_row_10
  · exact R03p01_row_11
  · exact R03p01_row_12
  · exact R03p01_row_13
  · exact R03p01_row_14
  · exact R03p01_row_15
  · exact R03p01_row_16
  · exact R03p01_row_17
  · exact R03p01_row_18
  · exact R03p01_row_19
  · exact R03p01_row_20
  · exact R03p01_row_21

private theorem R03p01_column_00 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 0)=R03p01_columnCode 0 := by decide +kernel

private theorem R03p01_column_01 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 1)=R03p01_columnCode 1 := by decide +kernel

private theorem R03p01_column_02 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 2)=R03p01_columnCode 2 := by decide +kernel

private theorem R03p01_column_03 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 3)=R03p01_columnCode 3 := by decide +kernel

private theorem R03p01_column_04 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 4)=R03p01_columnCode 4 := by decide +kernel

private theorem R03p01_column_05 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 5)=R03p01_columnCode 5 := by decide +kernel

private theorem R03p01_column_06 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 6)=R03p01_columnCode 6 := by decide +kernel

private theorem R03p01_column_07 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 7)=R03p01_columnCode 7 := by decide +kernel

private theorem R03p01_column_08 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 8)=R03p01_columnCode 8 := by decide +kernel

private theorem R03p01_column_09 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 9)=R03p01_columnCode 9 := by decide +kernel

private theorem R03p01_column_10 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 10)=R03p01_columnCode 10 := by decide +kernel

private theorem R03p01_column_11 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 11)=R03p01_columnCode 11 := by decide +kernel

private theorem R03p01_column_12 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 12)=R03p01_columnCode 12 := by decide +kernel

private theorem R03p01_column_13 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 13)=R03p01_columnCode 13 := by decide +kernel

private theorem R03p01_column_14 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 14)=R03p01_columnCode 14 := by decide +kernel

private theorem R03p01_column_15 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 15)=R03p01_columnCode 15 := by decide +kernel

private theorem R03p01_column_16 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 16)=R03p01_columnCode 16 := by decide +kernel

private theorem R03p01_column_17 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 17)=R03p01_columnCode 17 := by decide +kernel

private theorem R03p01_column_18 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 18)=R03p01_columnCode 18 := by decide +kernel

private theorem R03p01_column_19 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 19)=R03p01_columnCode 19 := by decide +kernel

private theorem R03p01_column_20 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 20)=R03p01_columnCode 20 := by decide +kernel

private theorem R03p01_column_21 : reversePack 32 (fun j : Fin 22 => R03p01_digit j 21)=R03p01_columnCode 21 := by decide +kernel

theorem R03p01_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R03p01_digit j i)=R03p01_columnCode i := by
  intro i
  fin_cases i
  · exact R03p01_column_00
  · exact R03p01_column_01
  · exact R03p01_column_02
  · exact R03p01_column_03
  · exact R03p01_column_04
  · exact R03p01_column_05
  · exact R03p01_column_06
  · exact R03p01_column_07
  · exact R03p01_column_08
  · exact R03p01_column_09
  · exact R03p01_column_10
  · exact R03p01_column_11
  · exact R03p01_column_12
  · exact R03p01_column_13
  · exact R03p01_column_14
  · exact R03p01_column_15
  · exact R03p01_column_16
  · exact R03p01_column_17
  · exact R03p01_column_18
  · exact R03p01_column_19
  · exact R03p01_column_20
  · exact R03p01_column_21

def R03p01_data : PackedData 22 2 32 where
  raw := R03p01_digit
  digit_lt := R03p01_bound
  rowCode := R03p01_rowCode
  columnCode := R03p01_columnCode
  row_binding := R03p01_row_binding
  column_binding := R03p01_column_binding

def R03e02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3515168
  | 1 => 3525348
  | 2 => 2396428
  | 3 => 2345248
  | 4 => 3370921
  | 5 => 2348704
  | 6 => 1567744
  | 7 => 437224
  | 8 => 178848
  | 9 => 1081441
  | 10 => 1067008
  | 11 => 193184
  | 12 => 2503148
  | 13 => 443691
  | 14 => 776172
  | 15 => 252580
  | 16 => 1474560
  | 17 => 1295872
  | 18 => 3576480
  | 19 => 175616
  | 20 => 1052160
  | 21 => 1253008
  | _ => 0

def R03e02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 36893523331792240640
  | 1 => 36893488147419103232
  | 2 => 38960676405179179861024
  | 3 => 1218638030403798041600
  | 4 => 40564819207303340847894502572032
  | 5 => 1237979036891338716795142177
  | 6 => 1181744577440749977632
  | 7 => 40566057186303338663279506489376
  | 8 => 1218638030403798074369
  | 9 => 41873360553413774980201965420577
  | 10 => 41872122575632415195187507101696
  | 11 => 41872083926567635408179992494112
  | 12 => 40566057186303338663245145703424
  | 13 => 39614081258321120233343942657
  | 14 => 38724622681794653616898080
  | 15 => 40891954844917868772798268449
  | 16 => 40564857931889091999703774560289
  | 17 => 40605711162149411602987536646144
  | 18 => 1239149003151404591533261857
  | 19 => 1180591620717411303424
  | 20 => 41833747642122904073514223927329
  | 21 => 1237940040438301779540608033
  | _ => 0

def R03e02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1208963866025381819613217
  | 1 => 39615329143629314540500451361
  | 2 => 40852021333311072404536066049
  | 3 => 1208962714228711968735233
  | 4 => 40566058357487121028998845431841
  | 5 => 1210107600220868051992577
  | 6 => 37155831905550368
  | 7 => 1239187962676015231166087168
  | 8 => 1210107565319036058206208
  | 9 => 40564820454008092325481912729632
  | 10 => 1125934266581024
  | 11 => 1210107564193170511101952
  | 12 => 40853269218654171806722719745
  | 13 => 41833708956533604761275152236544
  | 14 => 40853269219843121044303905792
  | 15 => 39615291364697486767711846400
  | 16 => 1074823200
  | 17 => 1188950337093894176
  | 18 => 1210107564192036639768609
  | 19 => 1190077302119071744
  | 20 => 1190076201532653600
  | 21 => 38686808009400236941246496
  | _ => 0

def R03e02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R03e02_lowColumnCode j) i.val

private theorem R03e02_bound_00 : ∀ j : Fin 22,R03e02_digit 0 j<2 := by decide +kernel

private theorem R03e02_bound_01 : ∀ j : Fin 22,R03e02_digit 1 j<2 := by decide +kernel

private theorem R03e02_bound_02 : ∀ j : Fin 22,R03e02_digit 2 j<2 := by decide +kernel

private theorem R03e02_bound_03 : ∀ j : Fin 22,R03e02_digit 3 j<2 := by decide +kernel

private theorem R03e02_bound_04 : ∀ j : Fin 22,R03e02_digit 4 j<2 := by decide +kernel

private theorem R03e02_bound_05 : ∀ j : Fin 22,R03e02_digit 5 j<2 := by decide +kernel

private theorem R03e02_bound_06 : ∀ j : Fin 22,R03e02_digit 6 j<2 := by decide +kernel

private theorem R03e02_bound_07 : ∀ j : Fin 22,R03e02_digit 7 j<2 := by decide +kernel

private theorem R03e02_bound_08 : ∀ j : Fin 22,R03e02_digit 8 j<2 := by decide +kernel

private theorem R03e02_bound_09 : ∀ j : Fin 22,R03e02_digit 9 j<2 := by decide +kernel

private theorem R03e02_bound_10 : ∀ j : Fin 22,R03e02_digit 10 j<2 := by decide +kernel

private theorem R03e02_bound_11 : ∀ j : Fin 22,R03e02_digit 11 j<2 := by decide +kernel

private theorem R03e02_bound_12 : ∀ j : Fin 22,R03e02_digit 12 j<2 := by decide +kernel

private theorem R03e02_bound_13 : ∀ j : Fin 22,R03e02_digit 13 j<2 := by decide +kernel

private theorem R03e02_bound_14 : ∀ j : Fin 22,R03e02_digit 14 j<2 := by decide +kernel

private theorem R03e02_bound_15 : ∀ j : Fin 22,R03e02_digit 15 j<2 := by decide +kernel

private theorem R03e02_bound_16 : ∀ j : Fin 22,R03e02_digit 16 j<2 := by decide +kernel

private theorem R03e02_bound_17 : ∀ j : Fin 22,R03e02_digit 17 j<2 := by decide +kernel

private theorem R03e02_bound_18 : ∀ j : Fin 22,R03e02_digit 18 j<2 := by decide +kernel

private theorem R03e02_bound_19 : ∀ j : Fin 22,R03e02_digit 19 j<2 := by decide +kernel

private theorem R03e02_bound_20 : ∀ j : Fin 22,R03e02_digit 20 j<2 := by decide +kernel

private theorem R03e02_bound_21 : ∀ j : Fin 22,R03e02_digit 21 j<2 := by decide +kernel

theorem R03e02_bound : ∀ i j : Fin 22,R03e02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R03e02_bound_00 j
  · exact R03e02_bound_01 j
  · exact R03e02_bound_02 j
  · exact R03e02_bound_03 j
  · exact R03e02_bound_04 j
  · exact R03e02_bound_05 j
  · exact R03e02_bound_06 j
  · exact R03e02_bound_07 j
  · exact R03e02_bound_08 j
  · exact R03e02_bound_09 j
  · exact R03e02_bound_10 j
  · exact R03e02_bound_11 j
  · exact R03e02_bound_12 j
  · exact R03e02_bound_13 j
  · exact R03e02_bound_14 j
  · exact R03e02_bound_15 j
  · exact R03e02_bound_16 j
  · exact R03e02_bound_17 j
  · exact R03e02_bound_18 j
  · exact R03e02_bound_19 j
  · exact R03e02_bound_20 j
  · exact R03e02_bound_21 j

private theorem R03e02_row_00 : pack 32 (R03e02_digit 0)=R03e02_rowCode 0 := by decide +kernel

private theorem R03e02_row_01 : pack 32 (R03e02_digit 1)=R03e02_rowCode 1 := by decide +kernel

private theorem R03e02_row_02 : pack 32 (R03e02_digit 2)=R03e02_rowCode 2 := by decide +kernel

private theorem R03e02_row_03 : pack 32 (R03e02_digit 3)=R03e02_rowCode 3 := by decide +kernel

private theorem R03e02_row_04 : pack 32 (R03e02_digit 4)=R03e02_rowCode 4 := by decide +kernel

private theorem R03e02_row_05 : pack 32 (R03e02_digit 5)=R03e02_rowCode 5 := by decide +kernel

private theorem R03e02_row_06 : pack 32 (R03e02_digit 6)=R03e02_rowCode 6 := by decide +kernel

private theorem R03e02_row_07 : pack 32 (R03e02_digit 7)=R03e02_rowCode 7 := by decide +kernel

private theorem R03e02_row_08 : pack 32 (R03e02_digit 8)=R03e02_rowCode 8 := by decide +kernel

private theorem R03e02_row_09 : pack 32 (R03e02_digit 9)=R03e02_rowCode 9 := by decide +kernel

private theorem R03e02_row_10 : pack 32 (R03e02_digit 10)=R03e02_rowCode 10 := by decide +kernel

private theorem R03e02_row_11 : pack 32 (R03e02_digit 11)=R03e02_rowCode 11 := by decide +kernel

private theorem R03e02_row_12 : pack 32 (R03e02_digit 12)=R03e02_rowCode 12 := by decide +kernel

private theorem R03e02_row_13 : pack 32 (R03e02_digit 13)=R03e02_rowCode 13 := by decide +kernel

private theorem R03e02_row_14 : pack 32 (R03e02_digit 14)=R03e02_rowCode 14 := by decide +kernel

private theorem R03e02_row_15 : pack 32 (R03e02_digit 15)=R03e02_rowCode 15 := by decide +kernel

private theorem R03e02_row_16 : pack 32 (R03e02_digit 16)=R03e02_rowCode 16 := by decide +kernel

private theorem R03e02_row_17 : pack 32 (R03e02_digit 17)=R03e02_rowCode 17 := by decide +kernel

private theorem R03e02_row_18 : pack 32 (R03e02_digit 18)=R03e02_rowCode 18 := by decide +kernel

private theorem R03e02_row_19 : pack 32 (R03e02_digit 19)=R03e02_rowCode 19 := by decide +kernel

private theorem R03e02_row_20 : pack 32 (R03e02_digit 20)=R03e02_rowCode 20 := by decide +kernel

private theorem R03e02_row_21 : pack 32 (R03e02_digit 21)=R03e02_rowCode 21 := by decide +kernel

theorem R03e02_row_binding : ∀ i : Fin 22,pack 32 (R03e02_digit i)=R03e02_rowCode i := by
  intro i
  fin_cases i
  · exact R03e02_row_00
  · exact R03e02_row_01
  · exact R03e02_row_02
  · exact R03e02_row_03
  · exact R03e02_row_04
  · exact R03e02_row_05
  · exact R03e02_row_06
  · exact R03e02_row_07
  · exact R03e02_row_08
  · exact R03e02_row_09
  · exact R03e02_row_10
  · exact R03e02_row_11
  · exact R03e02_row_12
  · exact R03e02_row_13
  · exact R03e02_row_14
  · exact R03e02_row_15
  · exact R03e02_row_16
  · exact R03e02_row_17
  · exact R03e02_row_18
  · exact R03e02_row_19
  · exact R03e02_row_20
  · exact R03e02_row_21

private theorem R03e02_column_00 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 0)=R03e02_columnCode 0 := by decide +kernel

private theorem R03e02_column_01 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 1)=R03e02_columnCode 1 := by decide +kernel

private theorem R03e02_column_02 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 2)=R03e02_columnCode 2 := by decide +kernel

private theorem R03e02_column_03 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 3)=R03e02_columnCode 3 := by decide +kernel

private theorem R03e02_column_04 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 4)=R03e02_columnCode 4 := by decide +kernel

private theorem R03e02_column_05 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 5)=R03e02_columnCode 5 := by decide +kernel

private theorem R03e02_column_06 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 6)=R03e02_columnCode 6 := by decide +kernel

private theorem R03e02_column_07 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 7)=R03e02_columnCode 7 := by decide +kernel

private theorem R03e02_column_08 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 8)=R03e02_columnCode 8 := by decide +kernel

private theorem R03e02_column_09 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 9)=R03e02_columnCode 9 := by decide +kernel

private theorem R03e02_column_10 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 10)=R03e02_columnCode 10 := by decide +kernel

private theorem R03e02_column_11 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 11)=R03e02_columnCode 11 := by decide +kernel

private theorem R03e02_column_12 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 12)=R03e02_columnCode 12 := by decide +kernel

private theorem R03e02_column_13 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 13)=R03e02_columnCode 13 := by decide +kernel

private theorem R03e02_column_14 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 14)=R03e02_columnCode 14 := by decide +kernel

private theorem R03e02_column_15 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 15)=R03e02_columnCode 15 := by decide +kernel

private theorem R03e02_column_16 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 16)=R03e02_columnCode 16 := by decide +kernel

private theorem R03e02_column_17 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 17)=R03e02_columnCode 17 := by decide +kernel

private theorem R03e02_column_18 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 18)=R03e02_columnCode 18 := by decide +kernel

private theorem R03e02_column_19 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 19)=R03e02_columnCode 19 := by decide +kernel

private theorem R03e02_column_20 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 20)=R03e02_columnCode 20 := by decide +kernel

private theorem R03e02_column_21 : reversePack 32 (fun j : Fin 22 => R03e02_digit j 21)=R03e02_columnCode 21 := by decide +kernel

theorem R03e02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R03e02_digit j i)=R03e02_columnCode i := by
  intro i
  fin_cases i
  · exact R03e02_column_00
  · exact R03e02_column_01
  · exact R03e02_column_02
  · exact R03e02_column_03
  · exact R03e02_column_04
  · exact R03e02_column_05
  · exact R03e02_column_06
  · exact R03e02_column_07
  · exact R03e02_column_08
  · exact R03e02_column_09
  · exact R03e02_column_10
  · exact R03e02_column_11
  · exact R03e02_column_12
  · exact R03e02_column_13
  · exact R03e02_column_14
  · exact R03e02_column_15
  · exact R03e02_column_16
  · exact R03e02_column_17
  · exact R03e02_column_18
  · exact R03e02_column_19
  · exact R03e02_column_20
  · exact R03e02_column_21

def R03e02_data : PackedData 22 2 32 where
  raw := R03e02_digit
  digit_lt := R03e02_bound
  rowCode := R03e02_rowCode
  columnCode := R03e02_columnCode
  row_binding := R03e02_row_binding
  column_binding := R03e02_column_binding

def R03e04_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1569246
  | 1 => 3112445
  | 2 => 361972
  | 3 => 4049784
  | 4 => 3724158
  | 5 => 1954077
  | 6 => 4171875
  | 7 => 2218790
  | 8 => 518122
  | 9 => 1199396
  | 10 => 1649484
  | 11 => 967334
  | 12 => 2215219
  | 13 => 4185356
  | 14 => 1994497
  | 15 => 3728417
  | 16 => 3571716
  | 17 => 1936681
  | 18 => 3560017
  | 19 => 1368910
  | 20 => 1193153
  | 21 => 296812
  | _ => 0

def R03e04_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1268927264854418855085480083488
  | 1 => 39614081258321120233343942657
  | 2 => 40604434497523223309383560594465
  | 3 => 40604471974223595299971737354273
  | 4 => 1237940040438301779540608033
  | 5 => 40564857930709689365606198969376
  | 6 => 41873321828827988925463370171425
  | 7 => 1267650600228265431393233798177
  | 8 => 40604471975405339877412487332897
  | 9 => 40605671229780387173514383228928
  | 10 => 41832508532155367847135279055904
  | 11 => 38686844866859622740295712
  | 12 => 1268888540304408269953415774241
  | 13 => 1307264720444886180968540405793
  | 14 => 40852060294023507513567117345
  | 15 => 40604473220929534601995226219521
  | 16 => 38685664275204820502086689
  | 17 => 1268889750410855570347583864865
  | 18 => 40605711124369326818491407303713
  | 19 => 38724622681794653616898080
  | 20 => 1308542555073112366238519033857
  | 21 => 1239186782083267548696051744
  | _ => 0

def R03e04_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1308541346147291626843308851232
  | 1 => 40605711162148259842566134989825
  | 2 => 39654014805632452179655688192
  | 3 => 1277872408312061582225998881
  | 4 => 1308542553893672541160132838433
  | 5 => 40605709914262879588467022529568
  | 6 => 41832471054236322853978069042209
  | 7 => 1307265890449228755694421803009
  | 8 => 1268889788190940319659374706688
  | 9 => 39615290219882426304652378144
  | 10 => 40852059113396948680310785056
  | 11 => 1307265891592925727180102599680
  | 12 => 41832509702120548175033783025665
  | 13 => 40852021333348227135856215073
  | 14 => 40564819207341424413377326777376
  | 15 => 40564820416229196492455641351201
  | 16 => 39614081257132168797846798369
  | 17 => 40566058356305376485644028642336
  | 18 => 40564857930709653335708594634785
  | 19 => 1308502659341625224312507105312
  | 20 => 40564819246262900396649979314208
  | 21 => 40853268039251465108126203904
  | _ => 0

def R03e04_digit (i j : Fin 22) : ℕ := packedDigit 1 (R03e04_lowColumnCode j) i.val

private theorem R03e04_bound_00 : ∀ j : Fin 22,R03e04_digit 0 j<2 := by decide +kernel

private theorem R03e04_bound_01 : ∀ j : Fin 22,R03e04_digit 1 j<2 := by decide +kernel

private theorem R03e04_bound_02 : ∀ j : Fin 22,R03e04_digit 2 j<2 := by decide +kernel

private theorem R03e04_bound_03 : ∀ j : Fin 22,R03e04_digit 3 j<2 := by decide +kernel

private theorem R03e04_bound_04 : ∀ j : Fin 22,R03e04_digit 4 j<2 := by decide +kernel

private theorem R03e04_bound_05 : ∀ j : Fin 22,R03e04_digit 5 j<2 := by decide +kernel

private theorem R03e04_bound_06 : ∀ j : Fin 22,R03e04_digit 6 j<2 := by decide +kernel

private theorem R03e04_bound_07 : ∀ j : Fin 22,R03e04_digit 7 j<2 := by decide +kernel

private theorem R03e04_bound_08 : ∀ j : Fin 22,R03e04_digit 8 j<2 := by decide +kernel

private theorem R03e04_bound_09 : ∀ j : Fin 22,R03e04_digit 9 j<2 := by decide +kernel

private theorem R03e04_bound_10 : ∀ j : Fin 22,R03e04_digit 10 j<2 := by decide +kernel

private theorem R03e04_bound_11 : ∀ j : Fin 22,R03e04_digit 11 j<2 := by decide +kernel

private theorem R03e04_bound_12 : ∀ j : Fin 22,R03e04_digit 12 j<2 := by decide +kernel

private theorem R03e04_bound_13 : ∀ j : Fin 22,R03e04_digit 13 j<2 := by decide +kernel

private theorem R03e04_bound_14 : ∀ j : Fin 22,R03e04_digit 14 j<2 := by decide +kernel

private theorem R03e04_bound_15 : ∀ j : Fin 22,R03e04_digit 15 j<2 := by decide +kernel

private theorem R03e04_bound_16 : ∀ j : Fin 22,R03e04_digit 16 j<2 := by decide +kernel

private theorem R03e04_bound_17 : ∀ j : Fin 22,R03e04_digit 17 j<2 := by decide +kernel

private theorem R03e04_bound_18 : ∀ j : Fin 22,R03e04_digit 18 j<2 := by decide +kernel

private theorem R03e04_bound_19 : ∀ j : Fin 22,R03e04_digit 19 j<2 := by decide +kernel

private theorem R03e04_bound_20 : ∀ j : Fin 22,R03e04_digit 20 j<2 := by decide +kernel

private theorem R03e04_bound_21 : ∀ j : Fin 22,R03e04_digit 21 j<2 := by decide +kernel

theorem R03e04_bound : ∀ i j : Fin 22,R03e04_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R03e04_bound_00 j
  · exact R03e04_bound_01 j
  · exact R03e04_bound_02 j
  · exact R03e04_bound_03 j
  · exact R03e04_bound_04 j
  · exact R03e04_bound_05 j
  · exact R03e04_bound_06 j
  · exact R03e04_bound_07 j
  · exact R03e04_bound_08 j
  · exact R03e04_bound_09 j
  · exact R03e04_bound_10 j
  · exact R03e04_bound_11 j
  · exact R03e04_bound_12 j
  · exact R03e04_bound_13 j
  · exact R03e04_bound_14 j
  · exact R03e04_bound_15 j
  · exact R03e04_bound_16 j
  · exact R03e04_bound_17 j
  · exact R03e04_bound_18 j
  · exact R03e04_bound_19 j
  · exact R03e04_bound_20 j
  · exact R03e04_bound_21 j

private theorem R03e04_row_00 : pack 32 (R03e04_digit 0)=R03e04_rowCode 0 := by decide +kernel

private theorem R03e04_row_01 : pack 32 (R03e04_digit 1)=R03e04_rowCode 1 := by decide +kernel

private theorem R03e04_row_02 : pack 32 (R03e04_digit 2)=R03e04_rowCode 2 := by decide +kernel

private theorem R03e04_row_03 : pack 32 (R03e04_digit 3)=R03e04_rowCode 3 := by decide +kernel

private theorem R03e04_row_04 : pack 32 (R03e04_digit 4)=R03e04_rowCode 4 := by decide +kernel

private theorem R03e04_row_05 : pack 32 (R03e04_digit 5)=R03e04_rowCode 5 := by decide +kernel

private theorem R03e04_row_06 : pack 32 (R03e04_digit 6)=R03e04_rowCode 6 := by decide +kernel

private theorem R03e04_row_07 : pack 32 (R03e04_digit 7)=R03e04_rowCode 7 := by decide +kernel

private theorem R03e04_row_08 : pack 32 (R03e04_digit 8)=R03e04_rowCode 8 := by decide +kernel

private theorem R03e04_row_09 : pack 32 (R03e04_digit 9)=R03e04_rowCode 9 := by decide +kernel

private theorem R03e04_row_10 : pack 32 (R03e04_digit 10)=R03e04_rowCode 10 := by decide +kernel

private theorem R03e04_row_11 : pack 32 (R03e04_digit 11)=R03e04_rowCode 11 := by decide +kernel

private theorem R03e04_row_12 : pack 32 (R03e04_digit 12)=R03e04_rowCode 12 := by decide +kernel

private theorem R03e04_row_13 : pack 32 (R03e04_digit 13)=R03e04_rowCode 13 := by decide +kernel

private theorem R03e04_row_14 : pack 32 (R03e04_digit 14)=R03e04_rowCode 14 := by decide +kernel

private theorem R03e04_row_15 : pack 32 (R03e04_digit 15)=R03e04_rowCode 15 := by decide +kernel

private theorem R03e04_row_16 : pack 32 (R03e04_digit 16)=R03e04_rowCode 16 := by decide +kernel

private theorem R03e04_row_17 : pack 32 (R03e04_digit 17)=R03e04_rowCode 17 := by decide +kernel

private theorem R03e04_row_18 : pack 32 (R03e04_digit 18)=R03e04_rowCode 18 := by decide +kernel

private theorem R03e04_row_19 : pack 32 (R03e04_digit 19)=R03e04_rowCode 19 := by decide +kernel

private theorem R03e04_row_20 : pack 32 (R03e04_digit 20)=R03e04_rowCode 20 := by decide +kernel

private theorem R03e04_row_21 : pack 32 (R03e04_digit 21)=R03e04_rowCode 21 := by decide +kernel

theorem R03e04_row_binding : ∀ i : Fin 22,pack 32 (R03e04_digit i)=R03e04_rowCode i := by
  intro i
  fin_cases i
  · exact R03e04_row_00
  · exact R03e04_row_01
  · exact R03e04_row_02
  · exact R03e04_row_03
  · exact R03e04_row_04
  · exact R03e04_row_05
  · exact R03e04_row_06
  · exact R03e04_row_07
  · exact R03e04_row_08
  · exact R03e04_row_09
  · exact R03e04_row_10
  · exact R03e04_row_11
  · exact R03e04_row_12
  · exact R03e04_row_13
  · exact R03e04_row_14
  · exact R03e04_row_15
  · exact R03e04_row_16
  · exact R03e04_row_17
  · exact R03e04_row_18
  · exact R03e04_row_19
  · exact R03e04_row_20
  · exact R03e04_row_21

private theorem R03e04_column_00 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 0)=R03e04_columnCode 0 := by decide +kernel

private theorem R03e04_column_01 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 1)=R03e04_columnCode 1 := by decide +kernel

private theorem R03e04_column_02 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 2)=R03e04_columnCode 2 := by decide +kernel

private theorem R03e04_column_03 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 3)=R03e04_columnCode 3 := by decide +kernel

private theorem R03e04_column_04 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 4)=R03e04_columnCode 4 := by decide +kernel

private theorem R03e04_column_05 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 5)=R03e04_columnCode 5 := by decide +kernel

private theorem R03e04_column_06 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 6)=R03e04_columnCode 6 := by decide +kernel

private theorem R03e04_column_07 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 7)=R03e04_columnCode 7 := by decide +kernel

private theorem R03e04_column_08 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 8)=R03e04_columnCode 8 := by decide +kernel

private theorem R03e04_column_09 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 9)=R03e04_columnCode 9 := by decide +kernel

private theorem R03e04_column_10 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 10)=R03e04_columnCode 10 := by decide +kernel

private theorem R03e04_column_11 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 11)=R03e04_columnCode 11 := by decide +kernel

private theorem R03e04_column_12 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 12)=R03e04_columnCode 12 := by decide +kernel

private theorem R03e04_column_13 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 13)=R03e04_columnCode 13 := by decide +kernel

private theorem R03e04_column_14 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 14)=R03e04_columnCode 14 := by decide +kernel

private theorem R03e04_column_15 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 15)=R03e04_columnCode 15 := by decide +kernel

private theorem R03e04_column_16 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 16)=R03e04_columnCode 16 := by decide +kernel

private theorem R03e04_column_17 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 17)=R03e04_columnCode 17 := by decide +kernel

private theorem R03e04_column_18 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 18)=R03e04_columnCode 18 := by decide +kernel

private theorem R03e04_column_19 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 19)=R03e04_columnCode 19 := by decide +kernel

private theorem R03e04_column_20 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 20)=R03e04_columnCode 20 := by decide +kernel

private theorem R03e04_column_21 : reversePack 32 (fun j : Fin 22 => R03e04_digit j 21)=R03e04_columnCode 21 := by decide +kernel

theorem R03e04_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R03e04_digit j i)=R03e04_columnCode i := by
  intro i
  fin_cases i
  · exact R03e04_column_00
  · exact R03e04_column_01
  · exact R03e04_column_02
  · exact R03e04_column_03
  · exact R03e04_column_04
  · exact R03e04_column_05
  · exact R03e04_column_06
  · exact R03e04_column_07
  · exact R03e04_column_08
  · exact R03e04_column_09
  · exact R03e04_column_10
  · exact R03e04_column_11
  · exact R03e04_column_12
  · exact R03e04_column_13
  · exact R03e04_column_14
  · exact R03e04_column_15
  · exact R03e04_column_16
  · exact R03e04_column_17
  · exact R03e04_column_18
  · exact R03e04_column_19
  · exact R03e04_column_20
  · exact R03e04_column_21

def R03e04_data : PackedData 22 2 32 where
  raw := R03e04_digit
  digit_lt := R03e04_bound
  rowCode := R03e04_rowCode
  columnCode := R03e04_columnCode
  row_binding := R03e04_row_binding
  column_binding := R03e04_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches00

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches01
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R03e08_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 99330
  | 1 => 623636
  | 2 => 1576448
  | 3 => 1572998
  | 4 => 1910095
  | 5 => 1165327
  | 6 => 786761
  | 7 => 1638407
  | 8 => 1678351
  | 9 => 1674240
  | 10 => 1246208
  | 11 => 1902592
  | 12 => 1641480
  | 13 => 3148032
  | 14 => 1640448
  | 15 => 527680
  | 16 => 3328
  | 17 => 1639488
  | 18 => 2304
  | 19 => 352
  | 20 => 65536
  | 21 => 1572864
  | _ => 0

def R03e08_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1134979710976
  | 1 => 1133906001921
  | 2 => 1133906001952
  | 3 => 1152922605226819584
  | 4 => 32
  | 5 => 39614081257132168796771975168
  | 6 => 39652804662291699888599072768
  | 7 => 32768
  | 8 => 40853268038062514806501408768
  | 9 => 1024
  | 10 => 39932332133229408325469217
  | 11 => 1239187962710953311609029632
  | 12 => 1099511627776
  | 13 => 1048576
  | 14 => 33554432
  | 15 => 36283917271073
  | 16 => 1267689287036238802867515818017
  | 17 => 1125899906842624
  | 18 => 36028798093754368
  | 19 => 40564857931890280986323610272800
  | 20 => 40564857894148243737412734321664
  | 21 => 36893488147419103232
  | _ => 0

def R03e08_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267650600228265430294829465600
  | 1 => 39652766883395865728488834048
  | 2 => 1190076201532654624
  | 3 => 1307264682665953191010886485024
  | 4 => 41873321866643849179464021869600
  | 5 => 41873321828827988924398250754080
  | 6 => 40566057185158451579273982542848
  | 7 => 41872083888788702418188011308064
  | 8 => 41873321828828024988345282069536
  | 9 => 37154698033103904
  | 10 => 36028797053567008
  | 11 => 1125899940430880
  | 12 => 1237940039322534971858486304
  | 13 => 36894614047325945889
  | 14 => 1125899940398112
  | 15 => 37815862505801506620416
  | 16 => 36930642844344909824
  | 17 => 37778967891754214229024
  | 18 => 36894614047325945856
  | 19 => 1246741644965733755518976
  | 20 => 33554432
  | 21 => 1056
  | _ => 0

def R03e08_digit (i j : Fin 22) : ℕ := packedDigit 1 (R03e08_lowColumnCode j) i.val

private theorem R03e08_bound_00 : ∀ j : Fin 22,R03e08_digit 0 j<2 := by decide +kernel

private theorem R03e08_bound_01 : ∀ j : Fin 22,R03e08_digit 1 j<2 := by decide +kernel

private theorem R03e08_bound_02 : ∀ j : Fin 22,R03e08_digit 2 j<2 := by decide +kernel

private theorem R03e08_bound_03 : ∀ j : Fin 22,R03e08_digit 3 j<2 := by decide +kernel

private theorem R03e08_bound_04 : ∀ j : Fin 22,R03e08_digit 4 j<2 := by decide +kernel

private theorem R03e08_bound_05 : ∀ j : Fin 22,R03e08_digit 5 j<2 := by decide +kernel

private theorem R03e08_bound_06 : ∀ j : Fin 22,R03e08_digit 6 j<2 := by decide +kernel

private theorem R03e08_bound_07 : ∀ j : Fin 22,R03e08_digit 7 j<2 := by decide +kernel

private theorem R03e08_bound_08 : ∀ j : Fin 22,R03e08_digit 8 j<2 := by decide +kernel

private theorem R03e08_bound_09 : ∀ j : Fin 22,R03e08_digit 9 j<2 := by decide +kernel

private theorem R03e08_bound_10 : ∀ j : Fin 22,R03e08_digit 10 j<2 := by decide +kernel

private theorem R03e08_bound_11 : ∀ j : Fin 22,R03e08_digit 11 j<2 := by decide +kernel

private theorem R03e08_bound_12 : ∀ j : Fin 22,R03e08_digit 12 j<2 := by decide +kernel

private theorem R03e08_bound_13 : ∀ j : Fin 22,R03e08_digit 13 j<2 := by decide +kernel

private theorem R03e08_bound_14 : ∀ j : Fin 22,R03e08_digit 14 j<2 := by decide +kernel

private theorem R03e08_bound_15 : ∀ j : Fin 22,R03e08_digit 15 j<2 := by decide +kernel

private theorem R03e08_bound_16 : ∀ j : Fin 22,R03e08_digit 16 j<2 := by decide +kernel

private theorem R03e08_bound_17 : ∀ j : Fin 22,R03e08_digit 17 j<2 := by decide +kernel

private theorem R03e08_bound_18 : ∀ j : Fin 22,R03e08_digit 18 j<2 := by decide +kernel

private theorem R03e08_bound_19 : ∀ j : Fin 22,R03e08_digit 19 j<2 := by decide +kernel

private theorem R03e08_bound_20 : ∀ j : Fin 22,R03e08_digit 20 j<2 := by decide +kernel

private theorem R03e08_bound_21 : ∀ j : Fin 22,R03e08_digit 21 j<2 := by decide +kernel

theorem R03e08_bound : ∀ i j : Fin 22,R03e08_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R03e08_bound_00 j
  · exact R03e08_bound_01 j
  · exact R03e08_bound_02 j
  · exact R03e08_bound_03 j
  · exact R03e08_bound_04 j
  · exact R03e08_bound_05 j
  · exact R03e08_bound_06 j
  · exact R03e08_bound_07 j
  · exact R03e08_bound_08 j
  · exact R03e08_bound_09 j
  · exact R03e08_bound_10 j
  · exact R03e08_bound_11 j
  · exact R03e08_bound_12 j
  · exact R03e08_bound_13 j
  · exact R03e08_bound_14 j
  · exact R03e08_bound_15 j
  · exact R03e08_bound_16 j
  · exact R03e08_bound_17 j
  · exact R03e08_bound_18 j
  · exact R03e08_bound_19 j
  · exact R03e08_bound_20 j
  · exact R03e08_bound_21 j

private theorem R03e08_row_00 : pack 32 (R03e08_digit 0)=R03e08_rowCode 0 := by decide +kernel

private theorem R03e08_row_01 : pack 32 (R03e08_digit 1)=R03e08_rowCode 1 := by decide +kernel

private theorem R03e08_row_02 : pack 32 (R03e08_digit 2)=R03e08_rowCode 2 := by decide +kernel

private theorem R03e08_row_03 : pack 32 (R03e08_digit 3)=R03e08_rowCode 3 := by decide +kernel

private theorem R03e08_row_04 : pack 32 (R03e08_digit 4)=R03e08_rowCode 4 := by decide +kernel

private theorem R03e08_row_05 : pack 32 (R03e08_digit 5)=R03e08_rowCode 5 := by decide +kernel

private theorem R03e08_row_06 : pack 32 (R03e08_digit 6)=R03e08_rowCode 6 := by decide +kernel

private theorem R03e08_row_07 : pack 32 (R03e08_digit 7)=R03e08_rowCode 7 := by decide +kernel

private theorem R03e08_row_08 : pack 32 (R03e08_digit 8)=R03e08_rowCode 8 := by decide +kernel

private theorem R03e08_row_09 : pack 32 (R03e08_digit 9)=R03e08_rowCode 9 := by decide +kernel

private theorem R03e08_row_10 : pack 32 (R03e08_digit 10)=R03e08_rowCode 10 := by decide +kernel

private theorem R03e08_row_11 : pack 32 (R03e08_digit 11)=R03e08_rowCode 11 := by decide +kernel

private theorem R03e08_row_12 : pack 32 (R03e08_digit 12)=R03e08_rowCode 12 := by decide +kernel

private theorem R03e08_row_13 : pack 32 (R03e08_digit 13)=R03e08_rowCode 13 := by decide +kernel

private theorem R03e08_row_14 : pack 32 (R03e08_digit 14)=R03e08_rowCode 14 := by decide +kernel

private theorem R03e08_row_15 : pack 32 (R03e08_digit 15)=R03e08_rowCode 15 := by decide +kernel

private theorem R03e08_row_16 : pack 32 (R03e08_digit 16)=R03e08_rowCode 16 := by decide +kernel

private theorem R03e08_row_17 : pack 32 (R03e08_digit 17)=R03e08_rowCode 17 := by decide +kernel

private theorem R03e08_row_18 : pack 32 (R03e08_digit 18)=R03e08_rowCode 18 := by decide +kernel

private theorem R03e08_row_19 : pack 32 (R03e08_digit 19)=R03e08_rowCode 19 := by decide +kernel

private theorem R03e08_row_20 : pack 32 (R03e08_digit 20)=R03e08_rowCode 20 := by decide +kernel

private theorem R03e08_row_21 : pack 32 (R03e08_digit 21)=R03e08_rowCode 21 := by decide +kernel

theorem R03e08_row_binding : ∀ i : Fin 22,pack 32 (R03e08_digit i)=R03e08_rowCode i := by
  intro i
  fin_cases i
  · exact R03e08_row_00
  · exact R03e08_row_01
  · exact R03e08_row_02
  · exact R03e08_row_03
  · exact R03e08_row_04
  · exact R03e08_row_05
  · exact R03e08_row_06
  · exact R03e08_row_07
  · exact R03e08_row_08
  · exact R03e08_row_09
  · exact R03e08_row_10
  · exact R03e08_row_11
  · exact R03e08_row_12
  · exact R03e08_row_13
  · exact R03e08_row_14
  · exact R03e08_row_15
  · exact R03e08_row_16
  · exact R03e08_row_17
  · exact R03e08_row_18
  · exact R03e08_row_19
  · exact R03e08_row_20
  · exact R03e08_row_21

private theorem R03e08_column_00 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 0)=R03e08_columnCode 0 := by decide +kernel

private theorem R03e08_column_01 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 1)=R03e08_columnCode 1 := by decide +kernel

private theorem R03e08_column_02 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 2)=R03e08_columnCode 2 := by decide +kernel

private theorem R03e08_column_03 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 3)=R03e08_columnCode 3 := by decide +kernel

private theorem R03e08_column_04 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 4)=R03e08_columnCode 4 := by decide +kernel

private theorem R03e08_column_05 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 5)=R03e08_columnCode 5 := by decide +kernel

private theorem R03e08_column_06 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 6)=R03e08_columnCode 6 := by decide +kernel

private theorem R03e08_column_07 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 7)=R03e08_columnCode 7 := by decide +kernel

private theorem R03e08_column_08 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 8)=R03e08_columnCode 8 := by decide +kernel

private theorem R03e08_column_09 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 9)=R03e08_columnCode 9 := by decide +kernel

private theorem R03e08_column_10 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 10)=R03e08_columnCode 10 := by decide +kernel

private theorem R03e08_column_11 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 11)=R03e08_columnCode 11 := by decide +kernel

private theorem R03e08_column_12 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 12)=R03e08_columnCode 12 := by decide +kernel

private theorem R03e08_column_13 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 13)=R03e08_columnCode 13 := by decide +kernel

private theorem R03e08_column_14 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 14)=R03e08_columnCode 14 := by decide +kernel

private theorem R03e08_column_15 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 15)=R03e08_columnCode 15 := by decide +kernel

private theorem R03e08_column_16 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 16)=R03e08_columnCode 16 := by decide +kernel

private theorem R03e08_column_17 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 17)=R03e08_columnCode 17 := by decide +kernel

private theorem R03e08_column_18 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 18)=R03e08_columnCode 18 := by decide +kernel

private theorem R03e08_column_19 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 19)=R03e08_columnCode 19 := by decide +kernel

private theorem R03e08_column_20 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 20)=R03e08_columnCode 20 := by decide +kernel

private theorem R03e08_column_21 : reversePack 32 (fun j : Fin 22 => R03e08_digit j 21)=R03e08_columnCode 21 := by decide +kernel

theorem R03e08_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R03e08_digit j i)=R03e08_columnCode i := by
  intro i
  fin_cases i
  · exact R03e08_column_00
  · exact R03e08_column_01
  · exact R03e08_column_02
  · exact R03e08_column_03
  · exact R03e08_column_04
  · exact R03e08_column_05
  · exact R03e08_column_06
  · exact R03e08_column_07
  · exact R03e08_column_08
  · exact R03e08_column_09
  · exact R03e08_column_10
  · exact R03e08_column_11
  · exact R03e08_column_12
  · exact R03e08_column_13
  · exact R03e08_column_14
  · exact R03e08_column_15
  · exact R03e08_column_16
  · exact R03e08_column_17
  · exact R03e08_column_18
  · exact R03e08_column_19
  · exact R03e08_column_20
  · exact R03e08_column_21

def R03e08_data : PackedData 22 2 32 where
  raw := R03e08_digit
  digit_lt := R03e08_bound
  rowCode := R03e08_rowCode
  columnCode := R03e08_columnCode
  row_binding := R03e08_row_binding
  column_binding := R03e08_column_binding

def R04p01_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2367499
  | 1 => 1335809
  | 2 => 1358530
  | 3 => 3471792
  | 4 => 1237634
  | 5 => 321584
  | 6 => 56464
  | 7 => 1335810
  | 8 => 178848
  | 9 => 326192
  | 10 => 489616
  | 11 => 193184
  | 12 => 715312
  | 13 => 3176592
  | 14 => 12960
  | 15 => 1370676
  | 16 => 1474560
  | 17 => 3471504
  | 18 => 3576480
  | 19 => 3317760
  | 20 => 2097152
  | 21 => 3416064
  | _ => 0

def R04p01_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 33
  | 1 => 34360787969
  | 2 => 37778931862957161709568
  | 3 => 1
  | 4 => 38723443207101828164517888
  | 5 => 1237978999997850535015251968
  | 6 => 1024
  | 7 => 1276626883035313070832387072
  | 8 => 32768
  | 9 => 1237978999997850569342452768
  | 10 => 1073741824
  | 11 => 38723443207102927676146688
  | 12 => 1276626883035348255203427328
  | 13 => 40604472013184307769166668006433
  | 14 => 38723443243130659544268832
  | 15 => 40891953628585681378216018944
  | 16 => 1125899906842624
  | 17 => 40853230223427241001891135488
  | 18 => 40566097079673606535008000967713
  | 19 => 1152921504606846976
  | 20 => 40605711160967631030867880608800
  | 21 => 41873360514491108954743886610433
  | _ => 0

def R04p01_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41833707747570855630765616562177
  | 1 => 40564819207304493770532980817952
  | 2 => 1267650639188906968860747399200
  | 3 => 39895769533553846819782689
  | 4 => 1267650601409973944853667512352
  | 5 => 39894552048409797617287168
  | 6 => 38686806856478767733276672
  | 7 => 1267650600229382324135181451296
  | 8 => 1210107565319036058206208
  | 9 => 39894553201366486596222976
  | 10 => 38686806820451069186834432
  | 11 => 1210107564193170511101952
  | 12 => 39894553201331302225150976
  | 13 => 38686806820451069152198689
  | 14 => 1210107564193135076573184
  | 15 => 39653975810333500098996109344
  | 16 => 1074823200
  | 17 => 38686806820451070225973281
  | 18 => 1210107564192036639768609
  | 19 => 1100586418209
  | 20 => 1
  | 21 => 1099511660577
  | _ => 0

def R04p01_digit (i j : Fin 22) : ℕ := packedDigit 1 (R04p01_lowColumnCode j) i.val

private theorem R04p01_bound_00 : ∀ j : Fin 22,R04p01_digit 0 j<2 := by decide +kernel

private theorem R04p01_bound_01 : ∀ j : Fin 22,R04p01_digit 1 j<2 := by decide +kernel

private theorem R04p01_bound_02 : ∀ j : Fin 22,R04p01_digit 2 j<2 := by decide +kernel

private theorem R04p01_bound_03 : ∀ j : Fin 22,R04p01_digit 3 j<2 := by decide +kernel

private theorem R04p01_bound_04 : ∀ j : Fin 22,R04p01_digit 4 j<2 := by decide +kernel

private theorem R04p01_bound_05 : ∀ j : Fin 22,R04p01_digit 5 j<2 := by decide +kernel

private theorem R04p01_bound_06 : ∀ j : Fin 22,R04p01_digit 6 j<2 := by decide +kernel

private theorem R04p01_bound_07 : ∀ j : Fin 22,R04p01_digit 7 j<2 := by decide +kernel

private theorem R04p01_bound_08 : ∀ j : Fin 22,R04p01_digit 8 j<2 := by decide +kernel

private theorem R04p01_bound_09 : ∀ j : Fin 22,R04p01_digit 9 j<2 := by decide +kernel

private theorem R04p01_bound_10 : ∀ j : Fin 22,R04p01_digit 10 j<2 := by decide +kernel

private theorem R04p01_bound_11 : ∀ j : Fin 22,R04p01_digit 11 j<2 := by decide +kernel

private theorem R04p01_bound_12 : ∀ j : Fin 22,R04p01_digit 12 j<2 := by decide +kernel

private theorem R04p01_bound_13 : ∀ j : Fin 22,R04p01_digit 13 j<2 := by decide +kernel

private theorem R04p01_bound_14 : ∀ j : Fin 22,R04p01_digit 14 j<2 := by decide +kernel

private theorem R04p01_bound_15 : ∀ j : Fin 22,R04p01_digit 15 j<2 := by decide +kernel

private theorem R04p01_bound_16 : ∀ j : Fin 22,R04p01_digit 16 j<2 := by decide +kernel

private theorem R04p01_bound_17 : ∀ j : Fin 22,R04p01_digit 17 j<2 := by decide +kernel

private theorem R04p01_bound_18 : ∀ j : Fin 22,R04p01_digit 18 j<2 := by decide +kernel

private theorem R04p01_bound_19 : ∀ j : Fin 22,R04p01_digit 19 j<2 := by decide +kernel

private theorem R04p01_bound_20 : ∀ j : Fin 22,R04p01_digit 20 j<2 := by decide +kernel

private theorem R04p01_bound_21 : ∀ j : Fin 22,R04p01_digit 21 j<2 := by decide +kernel

theorem R04p01_bound : ∀ i j : Fin 22,R04p01_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R04p01_bound_00 j
  · exact R04p01_bound_01 j
  · exact R04p01_bound_02 j
  · exact R04p01_bound_03 j
  · exact R04p01_bound_04 j
  · exact R04p01_bound_05 j
  · exact R04p01_bound_06 j
  · exact R04p01_bound_07 j
  · exact R04p01_bound_08 j
  · exact R04p01_bound_09 j
  · exact R04p01_bound_10 j
  · exact R04p01_bound_11 j
  · exact R04p01_bound_12 j
  · exact R04p01_bound_13 j
  · exact R04p01_bound_14 j
  · exact R04p01_bound_15 j
  · exact R04p01_bound_16 j
  · exact R04p01_bound_17 j
  · exact R04p01_bound_18 j
  · exact R04p01_bound_19 j
  · exact R04p01_bound_20 j
  · exact R04p01_bound_21 j

private theorem R04p01_row_00 : pack 32 (R04p01_digit 0)=R04p01_rowCode 0 := by decide +kernel

private theorem R04p01_row_01 : pack 32 (R04p01_digit 1)=R04p01_rowCode 1 := by decide +kernel

private theorem R04p01_row_02 : pack 32 (R04p01_digit 2)=R04p01_rowCode 2 := by decide +kernel

private theorem R04p01_row_03 : pack 32 (R04p01_digit 3)=R04p01_rowCode 3 := by decide +kernel

private theorem R04p01_row_04 : pack 32 (R04p01_digit 4)=R04p01_rowCode 4 := by decide +kernel

private theorem R04p01_row_05 : pack 32 (R04p01_digit 5)=R04p01_rowCode 5 := by decide +kernel

private theorem R04p01_row_06 : pack 32 (R04p01_digit 6)=R04p01_rowCode 6 := by decide +kernel

private theorem R04p01_row_07 : pack 32 (R04p01_digit 7)=R04p01_rowCode 7 := by decide +kernel

private theorem R04p01_row_08 : pack 32 (R04p01_digit 8)=R04p01_rowCode 8 := by decide +kernel

private theorem R04p01_row_09 : pack 32 (R04p01_digit 9)=R04p01_rowCode 9 := by decide +kernel

private theorem R04p01_row_10 : pack 32 (R04p01_digit 10)=R04p01_rowCode 10 := by decide +kernel

private theorem R04p01_row_11 : pack 32 (R04p01_digit 11)=R04p01_rowCode 11 := by decide +kernel

private theorem R04p01_row_12 : pack 32 (R04p01_digit 12)=R04p01_rowCode 12 := by decide +kernel

private theorem R04p01_row_13 : pack 32 (R04p01_digit 13)=R04p01_rowCode 13 := by decide +kernel

private theorem R04p01_row_14 : pack 32 (R04p01_digit 14)=R04p01_rowCode 14 := by decide +kernel

private theorem R04p01_row_15 : pack 32 (R04p01_digit 15)=R04p01_rowCode 15 := by decide +kernel

private theorem R04p01_row_16 : pack 32 (R04p01_digit 16)=R04p01_rowCode 16 := by decide +kernel

private theorem R04p01_row_17 : pack 32 (R04p01_digit 17)=R04p01_rowCode 17 := by decide +kernel

private theorem R04p01_row_18 : pack 32 (R04p01_digit 18)=R04p01_rowCode 18 := by decide +kernel

private theorem R04p01_row_19 : pack 32 (R04p01_digit 19)=R04p01_rowCode 19 := by decide +kernel

private theorem R04p01_row_20 : pack 32 (R04p01_digit 20)=R04p01_rowCode 20 := by decide +kernel

private theorem R04p01_row_21 : pack 32 (R04p01_digit 21)=R04p01_rowCode 21 := by decide +kernel

theorem R04p01_row_binding : ∀ i : Fin 22,pack 32 (R04p01_digit i)=R04p01_rowCode i := by
  intro i
  fin_cases i
  · exact R04p01_row_00
  · exact R04p01_row_01
  · exact R04p01_row_02
  · exact R04p01_row_03
  · exact R04p01_row_04
  · exact R04p01_row_05
  · exact R04p01_row_06
  · exact R04p01_row_07
  · exact R04p01_row_08
  · exact R04p01_row_09
  · exact R04p01_row_10
  · exact R04p01_row_11
  · exact R04p01_row_12
  · exact R04p01_row_13
  · exact R04p01_row_14
  · exact R04p01_row_15
  · exact R04p01_row_16
  · exact R04p01_row_17
  · exact R04p01_row_18
  · exact R04p01_row_19
  · exact R04p01_row_20
  · exact R04p01_row_21

private theorem R04p01_column_00 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 0)=R04p01_columnCode 0 := by decide +kernel

private theorem R04p01_column_01 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 1)=R04p01_columnCode 1 := by decide +kernel

private theorem R04p01_column_02 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 2)=R04p01_columnCode 2 := by decide +kernel

private theorem R04p01_column_03 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 3)=R04p01_columnCode 3 := by decide +kernel

private theorem R04p01_column_04 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 4)=R04p01_columnCode 4 := by decide +kernel

private theorem R04p01_column_05 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 5)=R04p01_columnCode 5 := by decide +kernel

private theorem R04p01_column_06 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 6)=R04p01_columnCode 6 := by decide +kernel

private theorem R04p01_column_07 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 7)=R04p01_columnCode 7 := by decide +kernel

private theorem R04p01_column_08 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 8)=R04p01_columnCode 8 := by decide +kernel

private theorem R04p01_column_09 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 9)=R04p01_columnCode 9 := by decide +kernel

private theorem R04p01_column_10 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 10)=R04p01_columnCode 10 := by decide +kernel

private theorem R04p01_column_11 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 11)=R04p01_columnCode 11 := by decide +kernel

private theorem R04p01_column_12 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 12)=R04p01_columnCode 12 := by decide +kernel

private theorem R04p01_column_13 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 13)=R04p01_columnCode 13 := by decide +kernel

private theorem R04p01_column_14 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 14)=R04p01_columnCode 14 := by decide +kernel

private theorem R04p01_column_15 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 15)=R04p01_columnCode 15 := by decide +kernel

private theorem R04p01_column_16 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 16)=R04p01_columnCode 16 := by decide +kernel

private theorem R04p01_column_17 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 17)=R04p01_columnCode 17 := by decide +kernel

private theorem R04p01_column_18 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 18)=R04p01_columnCode 18 := by decide +kernel

private theorem R04p01_column_19 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 19)=R04p01_columnCode 19 := by decide +kernel

private theorem R04p01_column_20 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 20)=R04p01_columnCode 20 := by decide +kernel

private theorem R04p01_column_21 : reversePack 32 (fun j : Fin 22 => R04p01_digit j 21)=R04p01_columnCode 21 := by decide +kernel

theorem R04p01_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R04p01_digit j i)=R04p01_columnCode i := by
  intro i
  fin_cases i
  · exact R04p01_column_00
  · exact R04p01_column_01
  · exact R04p01_column_02
  · exact R04p01_column_03
  · exact R04p01_column_04
  · exact R04p01_column_05
  · exact R04p01_column_06
  · exact R04p01_column_07
  · exact R04p01_column_08
  · exact R04p01_column_09
  · exact R04p01_column_10
  · exact R04p01_column_11
  · exact R04p01_column_12
  · exact R04p01_column_13
  · exact R04p01_column_14
  · exact R04p01_column_15
  · exact R04p01_column_16
  · exact R04p01_column_17
  · exact R04p01_column_18
  · exact R04p01_column_19
  · exact R04p01_column_20
  · exact R04p01_column_21

def R04p01_data : PackedData 22 2 32 where
  raw := R04p01_digit
  digit_lt := R04p01_bound
  rowCode := R04p01_rowCode
  columnCode := R04p01_columnCode
  row_binding := R04p01_row_binding
  column_binding := R04p01_column_binding

def R04p02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2394769
  | 1 => 1362075
  | 2 => 1374640
  | 3 => 3455682
  | 4 => 2031250
  | 5 => 845986
  | 6 => 835712
  | 7 => 1335810
  | 8 => 703026
  | 9 => 326192
  | 10 => 489616
  | 11 => 193184
  | 12 => 715312
  | 13 => 3420832
  | 14 => 12960
  | 15 => 3197488
  | 16 => 1231408
  | 17 => 3471504
  | 18 => 3576480
  | 19 => 1474564
  | 20 => 2097152
  | 21 => 3416064
  | _ => 0

def R04p02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 33
  | 1 => 1133906001952
  | 2 => 39614081257132168796771975168
  | 3 => 32
  | 4 => 39932332133229408325469217
  | 5 => 1239187962710953311609029632
  | 6 => 32768
  | 7 => 1276626883035311971354313761
  | 8 => 1024
  | 9 => 1239187962710953345936293889
  | 10 => 1048576
  | 11 => 39932332133229408359056417
  | 12 => 1276626883035348254130734080
  | 13 => 40564857894148243737412734321664
  | 14 => 39932332169257141299840032
  | 15 => 40891953628585681378216018977
  | 16 => 1125899906842624
  | 17 => 40853230223427241001891135488
  | 18 => 40605709914262880714366930420769
  | 19 => 1152922605226819584
  | 20 => 40605711160967631030867880608800
  | 21 => 41833746471012908648904276344833
  | _ => 0

def R04p02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40564857894111314184151091937281
  | 1 => 41833746434377676044452447158304
  | 2 => 39895769533553846819782688
  | 3 => 1267650639188906968860747399201
  | 4 => 1267689287036238802868556039200
  | 5 => 1267651810334641763878141199360
  | 6 => 1180591620752844817408
  | 7 => 1267650600229382324135181451296
  | 8 => 1267690494781430767948940706816
  | 9 => 39894553201366486596222976
  | 10 => 38686806820451069186834432
  | 11 => 1210107564193170511101952
  | 12 => 39894553201331302225150976
  | 13 => 1210107564193135076605985
  | 14 => 1210107564193135076573184
  | 15 => 39894553201330202712473633
  | 16 => 39894553201330202713522208
  | 17 => 38686806820451070225973281
  | 18 => 1210107564192036639768609
  | 19 => 39614081257132168797846798368
  | 20 => 1
  | 21 => 1099511660577
  | _ => 0

def R04p02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R04p02_lowColumnCode j) i.val

private theorem R04p02_bound_00 : ∀ j : Fin 22,R04p02_digit 0 j<2 := by decide +kernel

private theorem R04p02_bound_01 : ∀ j : Fin 22,R04p02_digit 1 j<2 := by decide +kernel

private theorem R04p02_bound_02 : ∀ j : Fin 22,R04p02_digit 2 j<2 := by decide +kernel

private theorem R04p02_bound_03 : ∀ j : Fin 22,R04p02_digit 3 j<2 := by decide +kernel

private theorem R04p02_bound_04 : ∀ j : Fin 22,R04p02_digit 4 j<2 := by decide +kernel

private theorem R04p02_bound_05 : ∀ j : Fin 22,R04p02_digit 5 j<2 := by decide +kernel

private theorem R04p02_bound_06 : ∀ j : Fin 22,R04p02_digit 6 j<2 := by decide +kernel

private theorem R04p02_bound_07 : ∀ j : Fin 22,R04p02_digit 7 j<2 := by decide +kernel

private theorem R04p02_bound_08 : ∀ j : Fin 22,R04p02_digit 8 j<2 := by decide +kernel

private theorem R04p02_bound_09 : ∀ j : Fin 22,R04p02_digit 9 j<2 := by decide +kernel

private theorem R04p02_bound_10 : ∀ j : Fin 22,R04p02_digit 10 j<2 := by decide +kernel

private theorem R04p02_bound_11 : ∀ j : Fin 22,R04p02_digit 11 j<2 := by decide +kernel

private theorem R04p02_bound_12 : ∀ j : Fin 22,R04p02_digit 12 j<2 := by decide +kernel

private theorem R04p02_bound_13 : ∀ j : Fin 22,R04p02_digit 13 j<2 := by decide +kernel

private theorem R04p02_bound_14 : ∀ j : Fin 22,R04p02_digit 14 j<2 := by decide +kernel

private theorem R04p02_bound_15 : ∀ j : Fin 22,R04p02_digit 15 j<2 := by decide +kernel

private theorem R04p02_bound_16 : ∀ j : Fin 22,R04p02_digit 16 j<2 := by decide +kernel

private theorem R04p02_bound_17 : ∀ j : Fin 22,R04p02_digit 17 j<2 := by decide +kernel

private theorem R04p02_bound_18 : ∀ j : Fin 22,R04p02_digit 18 j<2 := by decide +kernel

private theorem R04p02_bound_19 : ∀ j : Fin 22,R04p02_digit 19 j<2 := by decide +kernel

private theorem R04p02_bound_20 : ∀ j : Fin 22,R04p02_digit 20 j<2 := by decide +kernel

private theorem R04p02_bound_21 : ∀ j : Fin 22,R04p02_digit 21 j<2 := by decide +kernel

theorem R04p02_bound : ∀ i j : Fin 22,R04p02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R04p02_bound_00 j
  · exact R04p02_bound_01 j
  · exact R04p02_bound_02 j
  · exact R04p02_bound_03 j
  · exact R04p02_bound_04 j
  · exact R04p02_bound_05 j
  · exact R04p02_bound_06 j
  · exact R04p02_bound_07 j
  · exact R04p02_bound_08 j
  · exact R04p02_bound_09 j
  · exact R04p02_bound_10 j
  · exact R04p02_bound_11 j
  · exact R04p02_bound_12 j
  · exact R04p02_bound_13 j
  · exact R04p02_bound_14 j
  · exact R04p02_bound_15 j
  · exact R04p02_bound_16 j
  · exact R04p02_bound_17 j
  · exact R04p02_bound_18 j
  · exact R04p02_bound_19 j
  · exact R04p02_bound_20 j
  · exact R04p02_bound_21 j

private theorem R04p02_row_00 : pack 32 (R04p02_digit 0)=R04p02_rowCode 0 := by decide +kernel

private theorem R04p02_row_01 : pack 32 (R04p02_digit 1)=R04p02_rowCode 1 := by decide +kernel

private theorem R04p02_row_02 : pack 32 (R04p02_digit 2)=R04p02_rowCode 2 := by decide +kernel

private theorem R04p02_row_03 : pack 32 (R04p02_digit 3)=R04p02_rowCode 3 := by decide +kernel

private theorem R04p02_row_04 : pack 32 (R04p02_digit 4)=R04p02_rowCode 4 := by decide +kernel

private theorem R04p02_row_05 : pack 32 (R04p02_digit 5)=R04p02_rowCode 5 := by decide +kernel

private theorem R04p02_row_06 : pack 32 (R04p02_digit 6)=R04p02_rowCode 6 := by decide +kernel

private theorem R04p02_row_07 : pack 32 (R04p02_digit 7)=R04p02_rowCode 7 := by decide +kernel

private theorem R04p02_row_08 : pack 32 (R04p02_digit 8)=R04p02_rowCode 8 := by decide +kernel

private theorem R04p02_row_09 : pack 32 (R04p02_digit 9)=R04p02_rowCode 9 := by decide +kernel

private theorem R04p02_row_10 : pack 32 (R04p02_digit 10)=R04p02_rowCode 10 := by decide +kernel

private theorem R04p02_row_11 : pack 32 (R04p02_digit 11)=R04p02_rowCode 11 := by decide +kernel

private theorem R04p02_row_12 : pack 32 (R04p02_digit 12)=R04p02_rowCode 12 := by decide +kernel

private theorem R04p02_row_13 : pack 32 (R04p02_digit 13)=R04p02_rowCode 13 := by decide +kernel

private theorem R04p02_row_14 : pack 32 (R04p02_digit 14)=R04p02_rowCode 14 := by decide +kernel

private theorem R04p02_row_15 : pack 32 (R04p02_digit 15)=R04p02_rowCode 15 := by decide +kernel

private theorem R04p02_row_16 : pack 32 (R04p02_digit 16)=R04p02_rowCode 16 := by decide +kernel

private theorem R04p02_row_17 : pack 32 (R04p02_digit 17)=R04p02_rowCode 17 := by decide +kernel

private theorem R04p02_row_18 : pack 32 (R04p02_digit 18)=R04p02_rowCode 18 := by decide +kernel

private theorem R04p02_row_19 : pack 32 (R04p02_digit 19)=R04p02_rowCode 19 := by decide +kernel

private theorem R04p02_row_20 : pack 32 (R04p02_digit 20)=R04p02_rowCode 20 := by decide +kernel

private theorem R04p02_row_21 : pack 32 (R04p02_digit 21)=R04p02_rowCode 21 := by decide +kernel

theorem R04p02_row_binding : ∀ i : Fin 22,pack 32 (R04p02_digit i)=R04p02_rowCode i := by
  intro i
  fin_cases i
  · exact R04p02_row_00
  · exact R04p02_row_01
  · exact R04p02_row_02
  · exact R04p02_row_03
  · exact R04p02_row_04
  · exact R04p02_row_05
  · exact R04p02_row_06
  · exact R04p02_row_07
  · exact R04p02_row_08
  · exact R04p02_row_09
  · exact R04p02_row_10
  · exact R04p02_row_11
  · exact R04p02_row_12
  · exact R04p02_row_13
  · exact R04p02_row_14
  · exact R04p02_row_15
  · exact R04p02_row_16
  · exact R04p02_row_17
  · exact R04p02_row_18
  · exact R04p02_row_19
  · exact R04p02_row_20
  · exact R04p02_row_21

private theorem R04p02_column_00 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 0)=R04p02_columnCode 0 := by decide +kernel

private theorem R04p02_column_01 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 1)=R04p02_columnCode 1 := by decide +kernel

private theorem R04p02_column_02 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 2)=R04p02_columnCode 2 := by decide +kernel

private theorem R04p02_column_03 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 3)=R04p02_columnCode 3 := by decide +kernel

private theorem R04p02_column_04 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 4)=R04p02_columnCode 4 := by decide +kernel

private theorem R04p02_column_05 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 5)=R04p02_columnCode 5 := by decide +kernel

private theorem R04p02_column_06 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 6)=R04p02_columnCode 6 := by decide +kernel

private theorem R04p02_column_07 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 7)=R04p02_columnCode 7 := by decide +kernel

private theorem R04p02_column_08 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 8)=R04p02_columnCode 8 := by decide +kernel

private theorem R04p02_column_09 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 9)=R04p02_columnCode 9 := by decide +kernel

private theorem R04p02_column_10 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 10)=R04p02_columnCode 10 := by decide +kernel

private theorem R04p02_column_11 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 11)=R04p02_columnCode 11 := by decide +kernel

private theorem R04p02_column_12 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 12)=R04p02_columnCode 12 := by decide +kernel

private theorem R04p02_column_13 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 13)=R04p02_columnCode 13 := by decide +kernel

private theorem R04p02_column_14 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 14)=R04p02_columnCode 14 := by decide +kernel

private theorem R04p02_column_15 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 15)=R04p02_columnCode 15 := by decide +kernel

private theorem R04p02_column_16 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 16)=R04p02_columnCode 16 := by decide +kernel

private theorem R04p02_column_17 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 17)=R04p02_columnCode 17 := by decide +kernel

private theorem R04p02_column_18 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 18)=R04p02_columnCode 18 := by decide +kernel

private theorem R04p02_column_19 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 19)=R04p02_columnCode 19 := by decide +kernel

private theorem R04p02_column_20 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 20)=R04p02_columnCode 20 := by decide +kernel

private theorem R04p02_column_21 : reversePack 32 (fun j : Fin 22 => R04p02_digit j 21)=R04p02_columnCode 21 := by decide +kernel

theorem R04p02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R04p02_digit j i)=R04p02_columnCode i := by
  intro i
  fin_cases i
  · exact R04p02_column_00
  · exact R04p02_column_01
  · exact R04p02_column_02
  · exact R04p02_column_03
  · exact R04p02_column_04
  · exact R04p02_column_05
  · exact R04p02_column_06
  · exact R04p02_column_07
  · exact R04p02_column_08
  · exact R04p02_column_09
  · exact R04p02_column_10
  · exact R04p02_column_11
  · exact R04p02_column_12
  · exact R04p02_column_13
  · exact R04p02_column_14
  · exact R04p02_column_15
  · exact R04p02_column_16
  · exact R04p02_column_17
  · exact R04p02_column_18
  · exact R04p02_column_19
  · exact R04p02_column_20
  · exact R04p02_column_21

def R04p02_data : PackedData 22 2 32 where
  raw := R04p02_digit
  digit_lt := R04p02_bound
  rowCode := R04p02_rowCode
  columnCode := R04p02_columnCode
  row_binding := R04p02_row_binding
  column_binding := R04p02_column_binding

def R04p03_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2114050
  | 1 => 2156699
  | 2 => 1048584
  | 3 => 1048580
  | 4 => 2243510
  | 5 => 1339638
  | 6 => 2259092
  | 7 => 2636948
  | 8 => 1323684
  | 9 => 2892438
  | 10 => 792592
  | 11 => 526482
  | 12 => 2371588
  | 13 => 1122308
  | 14 => 16384
  | 15 => 2760708
  | 16 => 3416064
  | 17 => 2255412
  | 18 => 2105348
  | 19 => 2269188
  | 20 => 3172916
  | 21 => 2097152
  | _ => 0

def R04p03_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 32
  | 1 => 36063981425655841
  | 2 => 1308541344967852927630504394752
  | 3 => 1056
  | 4 => 1267689285854494259547059781664
  | 5 => 1267689285854457070729840033792
  | 6 => 33554432
  | 7 => 36065116370763808
  | 8 => 1048576
  | 9 => 1267689285854457105914178568193
  | 10 => 34359738368
  | 11 => 1267689285854494224362654138400
  | 12 => 1154048539493400576
  | 13 => 1308542553893672542259679068192
  | 14 => 1267689287035048690348812402721
  | 15 => 39614081257132168796771975200
  | 16 => 36893488147419103232
  | 17 => 39652804662291699888599072768
  | 18 => 1208926973698317605666816
  | 19 => 37778969052872819343360
  | 20 => 1267651809190942505372842230784
  | 21 => 41873361761160119900907217354785
  | _ => 0

def R04p03_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267650600229382323035669790721
  | 1 => 41833746434377676045551958753281
  | 2 => 1237940039285380274899124256
  | 3 => 39614081257132168796771975200
  | 4 => 1307304577256048045609469345793
  | 5 => 1307304614996932373049056985120
  | 6 => 39652768063952619865925222401
  | 7 => 39652768063988648628583400449
  | 8 => 39615291364696361931848581152
  | 9 => 1307303368293333781748595590145
  | 10 => 38685626228829217869562880
  | 11 => 1267689287035049816247611950080
  | 12 => 39614081257132205080655724545
  | 13 => 39614081257132169896317157408
  | 14 => 34359738368
  | 15 => 39614081257132169896284652545
  | 16 => 1099511660577
  | 17 => 39653975810333500097923383297
  | 18 => 39614081257132169896283602945
  | 19 => 39614081257132169897358393345
  | 20 => 39653975810333500097922334753
  | 21 => 1
  | _ => 0

def R04p03_digit (i j : Fin 22) : ℕ := packedDigit 1 (R04p03_lowColumnCode j) i.val

private theorem R04p03_bound_00 : ∀ j : Fin 22,R04p03_digit 0 j<2 := by decide +kernel

private theorem R04p03_bound_01 : ∀ j : Fin 22,R04p03_digit 1 j<2 := by decide +kernel

private theorem R04p03_bound_02 : ∀ j : Fin 22,R04p03_digit 2 j<2 := by decide +kernel

private theorem R04p03_bound_03 : ∀ j : Fin 22,R04p03_digit 3 j<2 := by decide +kernel

private theorem R04p03_bound_04 : ∀ j : Fin 22,R04p03_digit 4 j<2 := by decide +kernel

private theorem R04p03_bound_05 : ∀ j : Fin 22,R04p03_digit 5 j<2 := by decide +kernel

private theorem R04p03_bound_06 : ∀ j : Fin 22,R04p03_digit 6 j<2 := by decide +kernel

private theorem R04p03_bound_07 : ∀ j : Fin 22,R04p03_digit 7 j<2 := by decide +kernel

private theorem R04p03_bound_08 : ∀ j : Fin 22,R04p03_digit 8 j<2 := by decide +kernel

private theorem R04p03_bound_09 : ∀ j : Fin 22,R04p03_digit 9 j<2 := by decide +kernel

private theorem R04p03_bound_10 : ∀ j : Fin 22,R04p03_digit 10 j<2 := by decide +kernel

private theorem R04p03_bound_11 : ∀ j : Fin 22,R04p03_digit 11 j<2 := by decide +kernel

private theorem R04p03_bound_12 : ∀ j : Fin 22,R04p03_digit 12 j<2 := by decide +kernel

private theorem R04p03_bound_13 : ∀ j : Fin 22,R04p03_digit 13 j<2 := by decide +kernel

private theorem R04p03_bound_14 : ∀ j : Fin 22,R04p03_digit 14 j<2 := by decide +kernel

private theorem R04p03_bound_15 : ∀ j : Fin 22,R04p03_digit 15 j<2 := by decide +kernel

private theorem R04p03_bound_16 : ∀ j : Fin 22,R04p03_digit 16 j<2 := by decide +kernel

private theorem R04p03_bound_17 : ∀ j : Fin 22,R04p03_digit 17 j<2 := by decide +kernel

private theorem R04p03_bound_18 : ∀ j : Fin 22,R04p03_digit 18 j<2 := by decide +kernel

private theorem R04p03_bound_19 : ∀ j : Fin 22,R04p03_digit 19 j<2 := by decide +kernel

private theorem R04p03_bound_20 : ∀ j : Fin 22,R04p03_digit 20 j<2 := by decide +kernel

private theorem R04p03_bound_21 : ∀ j : Fin 22,R04p03_digit 21 j<2 := by decide +kernel

theorem R04p03_bound : ∀ i j : Fin 22,R04p03_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R04p03_bound_00 j
  · exact R04p03_bound_01 j
  · exact R04p03_bound_02 j
  · exact R04p03_bound_03 j
  · exact R04p03_bound_04 j
  · exact R04p03_bound_05 j
  · exact R04p03_bound_06 j
  · exact R04p03_bound_07 j
  · exact R04p03_bound_08 j
  · exact R04p03_bound_09 j
  · exact R04p03_bound_10 j
  · exact R04p03_bound_11 j
  · exact R04p03_bound_12 j
  · exact R04p03_bound_13 j
  · exact R04p03_bound_14 j
  · exact R04p03_bound_15 j
  · exact R04p03_bound_16 j
  · exact R04p03_bound_17 j
  · exact R04p03_bound_18 j
  · exact R04p03_bound_19 j
  · exact R04p03_bound_20 j
  · exact R04p03_bound_21 j

private theorem R04p03_row_00 : pack 32 (R04p03_digit 0)=R04p03_rowCode 0 := by decide +kernel

private theorem R04p03_row_01 : pack 32 (R04p03_digit 1)=R04p03_rowCode 1 := by decide +kernel

private theorem R04p03_row_02 : pack 32 (R04p03_digit 2)=R04p03_rowCode 2 := by decide +kernel

private theorem R04p03_row_03 : pack 32 (R04p03_digit 3)=R04p03_rowCode 3 := by decide +kernel

private theorem R04p03_row_04 : pack 32 (R04p03_digit 4)=R04p03_rowCode 4 := by decide +kernel

private theorem R04p03_row_05 : pack 32 (R04p03_digit 5)=R04p03_rowCode 5 := by decide +kernel

private theorem R04p03_row_06 : pack 32 (R04p03_digit 6)=R04p03_rowCode 6 := by decide +kernel

private theorem R04p03_row_07 : pack 32 (R04p03_digit 7)=R04p03_rowCode 7 := by decide +kernel

private theorem R04p03_row_08 : pack 32 (R04p03_digit 8)=R04p03_rowCode 8 := by decide +kernel

private theorem R04p03_row_09 : pack 32 (R04p03_digit 9)=R04p03_rowCode 9 := by decide +kernel

private theorem R04p03_row_10 : pack 32 (R04p03_digit 10)=R04p03_rowCode 10 := by decide +kernel

private theorem R04p03_row_11 : pack 32 (R04p03_digit 11)=R04p03_rowCode 11 := by decide +kernel

private theorem R04p03_row_12 : pack 32 (R04p03_digit 12)=R04p03_rowCode 12 := by decide +kernel

private theorem R04p03_row_13 : pack 32 (R04p03_digit 13)=R04p03_rowCode 13 := by decide +kernel

private theorem R04p03_row_14 : pack 32 (R04p03_digit 14)=R04p03_rowCode 14 := by decide +kernel

private theorem R04p03_row_15 : pack 32 (R04p03_digit 15)=R04p03_rowCode 15 := by decide +kernel

private theorem R04p03_row_16 : pack 32 (R04p03_digit 16)=R04p03_rowCode 16 := by decide +kernel

private theorem R04p03_row_17 : pack 32 (R04p03_digit 17)=R04p03_rowCode 17 := by decide +kernel

private theorem R04p03_row_18 : pack 32 (R04p03_digit 18)=R04p03_rowCode 18 := by decide +kernel

private theorem R04p03_row_19 : pack 32 (R04p03_digit 19)=R04p03_rowCode 19 := by decide +kernel

private theorem R04p03_row_20 : pack 32 (R04p03_digit 20)=R04p03_rowCode 20 := by decide +kernel

private theorem R04p03_row_21 : pack 32 (R04p03_digit 21)=R04p03_rowCode 21 := by decide +kernel

theorem R04p03_row_binding : ∀ i : Fin 22,pack 32 (R04p03_digit i)=R04p03_rowCode i := by
  intro i
  fin_cases i
  · exact R04p03_row_00
  · exact R04p03_row_01
  · exact R04p03_row_02
  · exact R04p03_row_03
  · exact R04p03_row_04
  · exact R04p03_row_05
  · exact R04p03_row_06
  · exact R04p03_row_07
  · exact R04p03_row_08
  · exact R04p03_row_09
  · exact R04p03_row_10
  · exact R04p03_row_11
  · exact R04p03_row_12
  · exact R04p03_row_13
  · exact R04p03_row_14
  · exact R04p03_row_15
  · exact R04p03_row_16
  · exact R04p03_row_17
  · exact R04p03_row_18
  · exact R04p03_row_19
  · exact R04p03_row_20
  · exact R04p03_row_21

private theorem R04p03_column_00 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 0)=R04p03_columnCode 0 := by decide +kernel

private theorem R04p03_column_01 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 1)=R04p03_columnCode 1 := by decide +kernel

private theorem R04p03_column_02 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 2)=R04p03_columnCode 2 := by decide +kernel

private theorem R04p03_column_03 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 3)=R04p03_columnCode 3 := by decide +kernel

private theorem R04p03_column_04 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 4)=R04p03_columnCode 4 := by decide +kernel

private theorem R04p03_column_05 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 5)=R04p03_columnCode 5 := by decide +kernel

private theorem R04p03_column_06 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 6)=R04p03_columnCode 6 := by decide +kernel

private theorem R04p03_column_07 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 7)=R04p03_columnCode 7 := by decide +kernel

private theorem R04p03_column_08 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 8)=R04p03_columnCode 8 := by decide +kernel

private theorem R04p03_column_09 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 9)=R04p03_columnCode 9 := by decide +kernel

private theorem R04p03_column_10 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 10)=R04p03_columnCode 10 := by decide +kernel

private theorem R04p03_column_11 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 11)=R04p03_columnCode 11 := by decide +kernel

private theorem R04p03_column_12 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 12)=R04p03_columnCode 12 := by decide +kernel

private theorem R04p03_column_13 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 13)=R04p03_columnCode 13 := by decide +kernel

private theorem R04p03_column_14 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 14)=R04p03_columnCode 14 := by decide +kernel

private theorem R04p03_column_15 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 15)=R04p03_columnCode 15 := by decide +kernel

private theorem R04p03_column_16 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 16)=R04p03_columnCode 16 := by decide +kernel

private theorem R04p03_column_17 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 17)=R04p03_columnCode 17 := by decide +kernel

private theorem R04p03_column_18 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 18)=R04p03_columnCode 18 := by decide +kernel

private theorem R04p03_column_19 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 19)=R04p03_columnCode 19 := by decide +kernel

private theorem R04p03_column_20 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 20)=R04p03_columnCode 20 := by decide +kernel

private theorem R04p03_column_21 : reversePack 32 (fun j : Fin 22 => R04p03_digit j 21)=R04p03_columnCode 21 := by decide +kernel

theorem R04p03_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R04p03_digit j i)=R04p03_columnCode i := by
  intro i
  fin_cases i
  · exact R04p03_column_00
  · exact R04p03_column_01
  · exact R04p03_column_02
  · exact R04p03_column_03
  · exact R04p03_column_04
  · exact R04p03_column_05
  · exact R04p03_column_06
  · exact R04p03_column_07
  · exact R04p03_column_08
  · exact R04p03_column_09
  · exact R04p03_column_10
  · exact R04p03_column_11
  · exact R04p03_column_12
  · exact R04p03_column_13
  · exact R04p03_column_14
  · exact R04p03_column_15
  · exact R04p03_column_16
  · exact R04p03_column_17
  · exact R04p03_column_18
  · exact R04p03_column_19
  · exact R04p03_column_20
  · exact R04p03_column_21

def R04p03_data : PackedData 22 2 32 where
  raw := R04p03_digit
  digit_lt := R04p03_bound
  rowCode := R04p03_rowCode
  columnCode := R04p03_columnCode
  row_binding := R04p03_row_binding
  column_binding := R04p03_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches01

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches02
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R04e02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2918925
  | 1 => 648493
  | 2 => 2124336
  | 3 => 2124348
  | 4 => 2751955
  | 5 => 2751971
  | 6 => 2438540
  | 7 => 2729900
  | 8 => 2438348
  | 9 => 2452771
  | 10 => 820000
  | 11 => 18223
  | 12 => 2437132
  | 13 => 354872
  | 14 => 16384
  | 15 => 2222652
  | 16 => 2189876
  | 17 => 1141628
  | 18 => 2170892
  | 19 => 2714172
  | 20 => 224124
  | 21 => 2097152
  | _ => 0

def R04e02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 36063981425655841
  | 1 => 36063981425655808
  | 2 => 1308542553856815047724872269857
  | 3 => 1308541344967888921243116666913
  | 4 => 1307304613853234204160822379520
  | 5 => 1307304613853271394076512519200
  | 6 => 1267689285854457070729840033792
  | 7 => 1134979710976
  | 8 => 1267689285854494259547059781664
  | 9 => 1307304613853271358892106875905
  | 10 => 36065116370763808
  | 11 => 1307304613853234239345228022785
  | 12 => 1152922605226819584
  | 13 => 1308542553893672542259679101984
  | 14 => 1307304615033861888859658290208
  | 15 => 37778932988891462893601
  | 16 => 1308542553893672542259679068192
  | 17 => 1267650600228229401496703205376
  | 18 => 38047571836890251265
  | 19 => 39614081257133294731073159201
  | 20 => 38685626227668133590597632
  | 21 => 40605672475305662832376468767745
  | _ => 0

def R04e02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40605671228600912444371761136641
  | 1 => 40605672437562507529674765108224
  | 2 => 39894553201331301150359553
  | 3 => 40891915849618880372821458945
  | 4 => 41832508532154252080363065050113
  | 5 => 41832471055453844026858649158657
  | 6 => 40852022513938723017437773825
  | 7 => 40853231440911223967920948225
  | 8 => 40852060255977097827180380161
  | 9 => 41832471016494320507998630346753
  | 10 => 1208963866024282274432000
  | 11 => 41873323037791889851575456235520
  | 12 => 40852021296417585355588403201
  | 13 => 1277834592486711576083070976
  | 14 => 34359738368
  | 15 => 40891915849618880373928755201
  | 16 => 39653975810333500097955889153
  | 17 => 40891953665444231477435826208
  | 18 => 40852021296417550171216281601
  | 19 => 40891915849618880372855014401
  | 20 => 40891953665444231477436874752
  | 21 => 1
  | _ => 0

def R04e02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R04e02_lowColumnCode j) i.val

private theorem R04e02_bound_00 : ∀ j : Fin 22,R04e02_digit 0 j<2 := by decide +kernel

private theorem R04e02_bound_01 : ∀ j : Fin 22,R04e02_digit 1 j<2 := by decide +kernel

private theorem R04e02_bound_02 : ∀ j : Fin 22,R04e02_digit 2 j<2 := by decide +kernel

private theorem R04e02_bound_03 : ∀ j : Fin 22,R04e02_digit 3 j<2 := by decide +kernel

private theorem R04e02_bound_04 : ∀ j : Fin 22,R04e02_digit 4 j<2 := by decide +kernel

private theorem R04e02_bound_05 : ∀ j : Fin 22,R04e02_digit 5 j<2 := by decide +kernel

private theorem R04e02_bound_06 : ∀ j : Fin 22,R04e02_digit 6 j<2 := by decide +kernel

private theorem R04e02_bound_07 : ∀ j : Fin 22,R04e02_digit 7 j<2 := by decide +kernel

private theorem R04e02_bound_08 : ∀ j : Fin 22,R04e02_digit 8 j<2 := by decide +kernel

private theorem R04e02_bound_09 : ∀ j : Fin 22,R04e02_digit 9 j<2 := by decide +kernel

private theorem R04e02_bound_10 : ∀ j : Fin 22,R04e02_digit 10 j<2 := by decide +kernel

private theorem R04e02_bound_11 : ∀ j : Fin 22,R04e02_digit 11 j<2 := by decide +kernel

private theorem R04e02_bound_12 : ∀ j : Fin 22,R04e02_digit 12 j<2 := by decide +kernel

private theorem R04e02_bound_13 : ∀ j : Fin 22,R04e02_digit 13 j<2 := by decide +kernel

private theorem R04e02_bound_14 : ∀ j : Fin 22,R04e02_digit 14 j<2 := by decide +kernel

private theorem R04e02_bound_15 : ∀ j : Fin 22,R04e02_digit 15 j<2 := by decide +kernel

private theorem R04e02_bound_16 : ∀ j : Fin 22,R04e02_digit 16 j<2 := by decide +kernel

private theorem R04e02_bound_17 : ∀ j : Fin 22,R04e02_digit 17 j<2 := by decide +kernel

private theorem R04e02_bound_18 : ∀ j : Fin 22,R04e02_digit 18 j<2 := by decide +kernel

private theorem R04e02_bound_19 : ∀ j : Fin 22,R04e02_digit 19 j<2 := by decide +kernel

private theorem R04e02_bound_20 : ∀ j : Fin 22,R04e02_digit 20 j<2 := by decide +kernel

private theorem R04e02_bound_21 : ∀ j : Fin 22,R04e02_digit 21 j<2 := by decide +kernel

theorem R04e02_bound : ∀ i j : Fin 22,R04e02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R04e02_bound_00 j
  · exact R04e02_bound_01 j
  · exact R04e02_bound_02 j
  · exact R04e02_bound_03 j
  · exact R04e02_bound_04 j
  · exact R04e02_bound_05 j
  · exact R04e02_bound_06 j
  · exact R04e02_bound_07 j
  · exact R04e02_bound_08 j
  · exact R04e02_bound_09 j
  · exact R04e02_bound_10 j
  · exact R04e02_bound_11 j
  · exact R04e02_bound_12 j
  · exact R04e02_bound_13 j
  · exact R04e02_bound_14 j
  · exact R04e02_bound_15 j
  · exact R04e02_bound_16 j
  · exact R04e02_bound_17 j
  · exact R04e02_bound_18 j
  · exact R04e02_bound_19 j
  · exact R04e02_bound_20 j
  · exact R04e02_bound_21 j

private theorem R04e02_row_00 : pack 32 (R04e02_digit 0)=R04e02_rowCode 0 := by decide +kernel

private theorem R04e02_row_01 : pack 32 (R04e02_digit 1)=R04e02_rowCode 1 := by decide +kernel

private theorem R04e02_row_02 : pack 32 (R04e02_digit 2)=R04e02_rowCode 2 := by decide +kernel

private theorem R04e02_row_03 : pack 32 (R04e02_digit 3)=R04e02_rowCode 3 := by decide +kernel

private theorem R04e02_row_04 : pack 32 (R04e02_digit 4)=R04e02_rowCode 4 := by decide +kernel

private theorem R04e02_row_05 : pack 32 (R04e02_digit 5)=R04e02_rowCode 5 := by decide +kernel

private theorem R04e02_row_06 : pack 32 (R04e02_digit 6)=R04e02_rowCode 6 := by decide +kernel

private theorem R04e02_row_07 : pack 32 (R04e02_digit 7)=R04e02_rowCode 7 := by decide +kernel

private theorem R04e02_row_08 : pack 32 (R04e02_digit 8)=R04e02_rowCode 8 := by decide +kernel

private theorem R04e02_row_09 : pack 32 (R04e02_digit 9)=R04e02_rowCode 9 := by decide +kernel

private theorem R04e02_row_10 : pack 32 (R04e02_digit 10)=R04e02_rowCode 10 := by decide +kernel

private theorem R04e02_row_11 : pack 32 (R04e02_digit 11)=R04e02_rowCode 11 := by decide +kernel

private theorem R04e02_row_12 : pack 32 (R04e02_digit 12)=R04e02_rowCode 12 := by decide +kernel

private theorem R04e02_row_13 : pack 32 (R04e02_digit 13)=R04e02_rowCode 13 := by decide +kernel

private theorem R04e02_row_14 : pack 32 (R04e02_digit 14)=R04e02_rowCode 14 := by decide +kernel

private theorem R04e02_row_15 : pack 32 (R04e02_digit 15)=R04e02_rowCode 15 := by decide +kernel

private theorem R04e02_row_16 : pack 32 (R04e02_digit 16)=R04e02_rowCode 16 := by decide +kernel

private theorem R04e02_row_17 : pack 32 (R04e02_digit 17)=R04e02_rowCode 17 := by decide +kernel

private theorem R04e02_row_18 : pack 32 (R04e02_digit 18)=R04e02_rowCode 18 := by decide +kernel

private theorem R04e02_row_19 : pack 32 (R04e02_digit 19)=R04e02_rowCode 19 := by decide +kernel

private theorem R04e02_row_20 : pack 32 (R04e02_digit 20)=R04e02_rowCode 20 := by decide +kernel

private theorem R04e02_row_21 : pack 32 (R04e02_digit 21)=R04e02_rowCode 21 := by decide +kernel

theorem R04e02_row_binding : ∀ i : Fin 22,pack 32 (R04e02_digit i)=R04e02_rowCode i := by
  intro i
  fin_cases i
  · exact R04e02_row_00
  · exact R04e02_row_01
  · exact R04e02_row_02
  · exact R04e02_row_03
  · exact R04e02_row_04
  · exact R04e02_row_05
  · exact R04e02_row_06
  · exact R04e02_row_07
  · exact R04e02_row_08
  · exact R04e02_row_09
  · exact R04e02_row_10
  · exact R04e02_row_11
  · exact R04e02_row_12
  · exact R04e02_row_13
  · exact R04e02_row_14
  · exact R04e02_row_15
  · exact R04e02_row_16
  · exact R04e02_row_17
  · exact R04e02_row_18
  · exact R04e02_row_19
  · exact R04e02_row_20
  · exact R04e02_row_21

private theorem R04e02_column_00 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 0)=R04e02_columnCode 0 := by decide +kernel

private theorem R04e02_column_01 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 1)=R04e02_columnCode 1 := by decide +kernel

private theorem R04e02_column_02 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 2)=R04e02_columnCode 2 := by decide +kernel

private theorem R04e02_column_03 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 3)=R04e02_columnCode 3 := by decide +kernel

private theorem R04e02_column_04 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 4)=R04e02_columnCode 4 := by decide +kernel

private theorem R04e02_column_05 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 5)=R04e02_columnCode 5 := by decide +kernel

private theorem R04e02_column_06 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 6)=R04e02_columnCode 6 := by decide +kernel

private theorem R04e02_column_07 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 7)=R04e02_columnCode 7 := by decide +kernel

private theorem R04e02_column_08 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 8)=R04e02_columnCode 8 := by decide +kernel

private theorem R04e02_column_09 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 9)=R04e02_columnCode 9 := by decide +kernel

private theorem R04e02_column_10 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 10)=R04e02_columnCode 10 := by decide +kernel

private theorem R04e02_column_11 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 11)=R04e02_columnCode 11 := by decide +kernel

private theorem R04e02_column_12 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 12)=R04e02_columnCode 12 := by decide +kernel

private theorem R04e02_column_13 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 13)=R04e02_columnCode 13 := by decide +kernel

private theorem R04e02_column_14 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 14)=R04e02_columnCode 14 := by decide +kernel

private theorem R04e02_column_15 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 15)=R04e02_columnCode 15 := by decide +kernel

private theorem R04e02_column_16 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 16)=R04e02_columnCode 16 := by decide +kernel

private theorem R04e02_column_17 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 17)=R04e02_columnCode 17 := by decide +kernel

private theorem R04e02_column_18 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 18)=R04e02_columnCode 18 := by decide +kernel

private theorem R04e02_column_19 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 19)=R04e02_columnCode 19 := by decide +kernel

private theorem R04e02_column_20 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 20)=R04e02_columnCode 20 := by decide +kernel

private theorem R04e02_column_21 : reversePack 32 (fun j : Fin 22 => R04e02_digit j 21)=R04e02_columnCode 21 := by decide +kernel

theorem R04e02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R04e02_digit j i)=R04e02_columnCode i := by
  intro i
  fin_cases i
  · exact R04e02_column_00
  · exact R04e02_column_01
  · exact R04e02_column_02
  · exact R04e02_column_03
  · exact R04e02_column_04
  · exact R04e02_column_05
  · exact R04e02_column_06
  · exact R04e02_column_07
  · exact R04e02_column_08
  · exact R04e02_column_09
  · exact R04e02_column_10
  · exact R04e02_column_11
  · exact R04e02_column_12
  · exact R04e02_column_13
  · exact R04e02_column_14
  · exact R04e02_column_15
  · exact R04e02_column_16
  · exact R04e02_column_17
  · exact R04e02_column_18
  · exact R04e02_column_19
  · exact R04e02_column_20
  · exact R04e02_column_21

def R04e02_data : PackedData 22 2 32 where
  raw := R04e02_digit
  digit_lt := R04e02_bound
  rowCode := R04e02_rowCode
  columnCode := R04e02_columnCode
  row_binding := R04e02_row_binding
  column_binding := R04e02_column_binding

def R05p01_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3307720
  | 1 => 188929
  | 2 => 1237641
  | 3 => 2272768
  | 4 => 1335817
  | 5 => 2276352
  | 6 => 3474432
  | 7 => 3317771
  | 8 => 2385920
  | 9 => 2927616
  | 10 => 2499584
  | 11 => 2533376
  | 12 => 3320836
  | 13 => 2270208
  | 14 => 2271232
  | 15 => 1228672
  | 16 => 1220608
  | 17 => 2423952
  | 18 => 3152544
  | 19 => 2367488
  | 20 => 3416064
  | 21 => 1474560
  | _ => 0

def R05p01_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 34360788000
  | 1 => 34359738368
  | 2 => 1152921504606846976
  | 3 => 34360787969
  | 4 => 38685626227668133590597632
  | 5 => 1237940039285380274899124224
  | 6 => 1
  | 7 => 1276663444444911365651432449
  | 8 => 37778931862957161709568
  | 9 => 1237977818217243232061916192
  | 10 => 38723443207101828164517888
  | 11 => 1276664626225518668605849601
  | 12 => 1276663444444911365684985857
  | 13 => 1307304615035015937398043345953
  | 14 => 38685626227669233103275041
  | 15 => 40564859140852994087999651218464
  | 16 => 1073741824
  | 17 => 40564820455226767510581595374625
  | 18 => 41872122574414967277303452663808
  | 19 => 35184372088832
  | 20 => 41833708994276760028792482694145
  | 21 => 1308541308369549840087678746625
  | _ => 0

def R05p01_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1237978998810026167623483425
  | 1 => 40564819207304493770534055575552
  | 2 => 40566057148524370771526366003232
  | 3 => 1190077302119071745
  | 4 => 40566057147343779150807879942176
  | 5 => 37190981884313601
  | 6 => 36028797052551201
  | 7 => 41833707747570855630766691319841
  | 8 => 1127033778241537
  | 9 => 37155797511209985
  | 10 => 36029896531673089
  | 11 => 1127000493293569
  | 12 => 39614081257169324594284199969
  | 13 => 36029897605382145
  | 14 => 1127000493260801
  | 15 => 1218675221351321567264
  | 16 => 1100586418208
  | 17 => 38686806856479867244937217
  | 18 => 1210107565317935471788065
  | 19 => 1099511660545
  | 20 => 1099511660577
  | 21 => 1074823200
  | _ => 0

def R05p01_digit (i j : Fin 22) : ℕ := packedDigit 1 (R05p01_lowColumnCode j) i.val

private theorem R05p01_bound_00 : ∀ j : Fin 22,R05p01_digit 0 j<2 := by decide +kernel

private theorem R05p01_bound_01 : ∀ j : Fin 22,R05p01_digit 1 j<2 := by decide +kernel

private theorem R05p01_bound_02 : ∀ j : Fin 22,R05p01_digit 2 j<2 := by decide +kernel

private theorem R05p01_bound_03 : ∀ j : Fin 22,R05p01_digit 3 j<2 := by decide +kernel

private theorem R05p01_bound_04 : ∀ j : Fin 22,R05p01_digit 4 j<2 := by decide +kernel

private theorem R05p01_bound_05 : ∀ j : Fin 22,R05p01_digit 5 j<2 := by decide +kernel

private theorem R05p01_bound_06 : ∀ j : Fin 22,R05p01_digit 6 j<2 := by decide +kernel

private theorem R05p01_bound_07 : ∀ j : Fin 22,R05p01_digit 7 j<2 := by decide +kernel

private theorem R05p01_bound_08 : ∀ j : Fin 22,R05p01_digit 8 j<2 := by decide +kernel

private theorem R05p01_bound_09 : ∀ j : Fin 22,R05p01_digit 9 j<2 := by decide +kernel

private theorem R05p01_bound_10 : ∀ j : Fin 22,R05p01_digit 10 j<2 := by decide +kernel

private theorem R05p01_bound_11 : ∀ j : Fin 22,R05p01_digit 11 j<2 := by decide +kernel

private theorem R05p01_bound_12 : ∀ j : Fin 22,R05p01_digit 12 j<2 := by decide +kernel

private theorem R05p01_bound_13 : ∀ j : Fin 22,R05p01_digit 13 j<2 := by decide +kernel

private theorem R05p01_bound_14 : ∀ j : Fin 22,R05p01_digit 14 j<2 := by decide +kernel

private theorem R05p01_bound_15 : ∀ j : Fin 22,R05p01_digit 15 j<2 := by decide +kernel

private theorem R05p01_bound_16 : ∀ j : Fin 22,R05p01_digit 16 j<2 := by decide +kernel

private theorem R05p01_bound_17 : ∀ j : Fin 22,R05p01_digit 17 j<2 := by decide +kernel

private theorem R05p01_bound_18 : ∀ j : Fin 22,R05p01_digit 18 j<2 := by decide +kernel

private theorem R05p01_bound_19 : ∀ j : Fin 22,R05p01_digit 19 j<2 := by decide +kernel

private theorem R05p01_bound_20 : ∀ j : Fin 22,R05p01_digit 20 j<2 := by decide +kernel

private theorem R05p01_bound_21 : ∀ j : Fin 22,R05p01_digit 21 j<2 := by decide +kernel

theorem R05p01_bound : ∀ i j : Fin 22,R05p01_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R05p01_bound_00 j
  · exact R05p01_bound_01 j
  · exact R05p01_bound_02 j
  · exact R05p01_bound_03 j
  · exact R05p01_bound_04 j
  · exact R05p01_bound_05 j
  · exact R05p01_bound_06 j
  · exact R05p01_bound_07 j
  · exact R05p01_bound_08 j
  · exact R05p01_bound_09 j
  · exact R05p01_bound_10 j
  · exact R05p01_bound_11 j
  · exact R05p01_bound_12 j
  · exact R05p01_bound_13 j
  · exact R05p01_bound_14 j
  · exact R05p01_bound_15 j
  · exact R05p01_bound_16 j
  · exact R05p01_bound_17 j
  · exact R05p01_bound_18 j
  · exact R05p01_bound_19 j
  · exact R05p01_bound_20 j
  · exact R05p01_bound_21 j

private theorem R05p01_row_00 : pack 32 (R05p01_digit 0)=R05p01_rowCode 0 := by decide +kernel

private theorem R05p01_row_01 : pack 32 (R05p01_digit 1)=R05p01_rowCode 1 := by decide +kernel

private theorem R05p01_row_02 : pack 32 (R05p01_digit 2)=R05p01_rowCode 2 := by decide +kernel

private theorem R05p01_row_03 : pack 32 (R05p01_digit 3)=R05p01_rowCode 3 := by decide +kernel

private theorem R05p01_row_04 : pack 32 (R05p01_digit 4)=R05p01_rowCode 4 := by decide +kernel

private theorem R05p01_row_05 : pack 32 (R05p01_digit 5)=R05p01_rowCode 5 := by decide +kernel

private theorem R05p01_row_06 : pack 32 (R05p01_digit 6)=R05p01_rowCode 6 := by decide +kernel

private theorem R05p01_row_07 : pack 32 (R05p01_digit 7)=R05p01_rowCode 7 := by decide +kernel

private theorem R05p01_row_08 : pack 32 (R05p01_digit 8)=R05p01_rowCode 8 := by decide +kernel

private theorem R05p01_row_09 : pack 32 (R05p01_digit 9)=R05p01_rowCode 9 := by decide +kernel

private theorem R05p01_row_10 : pack 32 (R05p01_digit 10)=R05p01_rowCode 10 := by decide +kernel

private theorem R05p01_row_11 : pack 32 (R05p01_digit 11)=R05p01_rowCode 11 := by decide +kernel

private theorem R05p01_row_12 : pack 32 (R05p01_digit 12)=R05p01_rowCode 12 := by decide +kernel

private theorem R05p01_row_13 : pack 32 (R05p01_digit 13)=R05p01_rowCode 13 := by decide +kernel

private theorem R05p01_row_14 : pack 32 (R05p01_digit 14)=R05p01_rowCode 14 := by decide +kernel

private theorem R05p01_row_15 : pack 32 (R05p01_digit 15)=R05p01_rowCode 15 := by decide +kernel

private theorem R05p01_row_16 : pack 32 (R05p01_digit 16)=R05p01_rowCode 16 := by decide +kernel

private theorem R05p01_row_17 : pack 32 (R05p01_digit 17)=R05p01_rowCode 17 := by decide +kernel

private theorem R05p01_row_18 : pack 32 (R05p01_digit 18)=R05p01_rowCode 18 := by decide +kernel

private theorem R05p01_row_19 : pack 32 (R05p01_digit 19)=R05p01_rowCode 19 := by decide +kernel

private theorem R05p01_row_20 : pack 32 (R05p01_digit 20)=R05p01_rowCode 20 := by decide +kernel

private theorem R05p01_row_21 : pack 32 (R05p01_digit 21)=R05p01_rowCode 21 := by decide +kernel

theorem R05p01_row_binding : ∀ i : Fin 22,pack 32 (R05p01_digit i)=R05p01_rowCode i := by
  intro i
  fin_cases i
  · exact R05p01_row_00
  · exact R05p01_row_01
  · exact R05p01_row_02
  · exact R05p01_row_03
  · exact R05p01_row_04
  · exact R05p01_row_05
  · exact R05p01_row_06
  · exact R05p01_row_07
  · exact R05p01_row_08
  · exact R05p01_row_09
  · exact R05p01_row_10
  · exact R05p01_row_11
  · exact R05p01_row_12
  · exact R05p01_row_13
  · exact R05p01_row_14
  · exact R05p01_row_15
  · exact R05p01_row_16
  · exact R05p01_row_17
  · exact R05p01_row_18
  · exact R05p01_row_19
  · exact R05p01_row_20
  · exact R05p01_row_21

private theorem R05p01_column_00 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 0)=R05p01_columnCode 0 := by decide +kernel

private theorem R05p01_column_01 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 1)=R05p01_columnCode 1 := by decide +kernel

private theorem R05p01_column_02 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 2)=R05p01_columnCode 2 := by decide +kernel

private theorem R05p01_column_03 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 3)=R05p01_columnCode 3 := by decide +kernel

private theorem R05p01_column_04 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 4)=R05p01_columnCode 4 := by decide +kernel

private theorem R05p01_column_05 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 5)=R05p01_columnCode 5 := by decide +kernel

private theorem R05p01_column_06 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 6)=R05p01_columnCode 6 := by decide +kernel

private theorem R05p01_column_07 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 7)=R05p01_columnCode 7 := by decide +kernel

private theorem R05p01_column_08 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 8)=R05p01_columnCode 8 := by decide +kernel

private theorem R05p01_column_09 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 9)=R05p01_columnCode 9 := by decide +kernel

private theorem R05p01_column_10 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 10)=R05p01_columnCode 10 := by decide +kernel

private theorem R05p01_column_11 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 11)=R05p01_columnCode 11 := by decide +kernel

private theorem R05p01_column_12 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 12)=R05p01_columnCode 12 := by decide +kernel

private theorem R05p01_column_13 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 13)=R05p01_columnCode 13 := by decide +kernel

private theorem R05p01_column_14 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 14)=R05p01_columnCode 14 := by decide +kernel

private theorem R05p01_column_15 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 15)=R05p01_columnCode 15 := by decide +kernel

private theorem R05p01_column_16 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 16)=R05p01_columnCode 16 := by decide +kernel

private theorem R05p01_column_17 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 17)=R05p01_columnCode 17 := by decide +kernel

private theorem R05p01_column_18 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 18)=R05p01_columnCode 18 := by decide +kernel

private theorem R05p01_column_19 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 19)=R05p01_columnCode 19 := by decide +kernel

private theorem R05p01_column_20 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 20)=R05p01_columnCode 20 := by decide +kernel

private theorem R05p01_column_21 : reversePack 32 (fun j : Fin 22 => R05p01_digit j 21)=R05p01_columnCode 21 := by decide +kernel

theorem R05p01_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R05p01_digit j i)=R05p01_columnCode i := by
  intro i
  fin_cases i
  · exact R05p01_column_00
  · exact R05p01_column_01
  · exact R05p01_column_02
  · exact R05p01_column_03
  · exact R05p01_column_04
  · exact R05p01_column_05
  · exact R05p01_column_06
  · exact R05p01_column_07
  · exact R05p01_column_08
  · exact R05p01_column_09
  · exact R05p01_column_10
  · exact R05p01_column_11
  · exact R05p01_column_12
  · exact R05p01_column_13
  · exact R05p01_column_14
  · exact R05p01_column_15
  · exact R05p01_column_16
  · exact R05p01_column_17
  · exact R05p01_column_18
  · exact R05p01_column_19
  · exact R05p01_column_20
  · exact R05p01_column_21

def R05p01_data : PackedData 22 2 32 where
  raw := R05p01_digit
  digit_lt := R05p01_bound
  rowCode := R05p01_rowCode
  columnCode := R05p01_columnCode
  row_binding := R05p01_row_binding
  column_binding := R05p01_column_binding

def R05p02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1730049
  | 1 => 2817224
  | 2 => 1478144
  | 3 => 2540169
  | 4 => 2485823
  | 5 => 2779151
  | 6 => 297014
  | 7 => 3317771
  | 8 => 2931727
  | 9 => 2927616
  | 10 => 2499584
  | 11 => 2533376
  | 12 => 3320836
  | 13 => 6816
  | 14 => 2271232
  | 15 => 3196464
  | 16 => 3153568
  | 17 => 2423952
  | 18 => 3152544
  | 19 => 416176
  | 20 => 3416064
  | 21 => 1474560
  | _ => 0

def R05p02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1133906001921
  | 1 => 1134979710976
  | 2 => 1152922605226819584
  | 3 => 1133906001952
  | 4 => 39652804662291699888599072768
  | 5 => 40853268038062514806501408768
  | 6 => 32
  | 7 => 40891915885358319981855539232
  | 8 => 39614081257132168796771975168
  | 9 => 1239186780930346008655725569
  | 10 => 39932332133229408325469217
  | 11 => 40891917067138927285884683296
  | 12 => 40891915885358321081367134240
  | 13 => 1267689287036238802867515818017
  | 14 => 39652804662291699887558918177
  | 15 => 40564857931890280986323610272800
  | 16 => 1048576
  | 17 => 40604433289742254713644611830817
  | 18 => 41872122574414967277303452697600
  | 19 => 36283917271073
  | 20 => 41833708994276760028791407903745
  | 21 => 1268928473780275660728751390752
  | _ => 0

def R05p02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40564819207304529799330000798752
  | 1 => 1237978998846054965716190209
  | 2 => 1190076202607476768
  | 3 => 40566057148524370770426854408193
  | 4 => 41873361723381225158562153529345
  | 5 => 41873321828827988925496656135169
  | 6 => 1307304576037409978957221101568
  | 7 => 41833707747570855630766691319841
  | 8 => 41873321828828024989444760175617
  | 9 => 37155797511209985
  | 10 => 36029896531673089
  | 11 => 1127000493293569
  | 12 => 39614081257169324594284199969
  | 13 => 1210107565317935471788032
  | 14 => 1127000493260801
  | 15 => 39894553236233099824594977
  | 16 => 1210107601346732490752033
  | 17 => 38686806856479867244937217
  | 18 => 1210107565317935471788065
  | 19 => 39895769533552746235461632
  | 20 => 1099511660577
  | 21 => 1074823200
  | _ => 0

def R05p02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R05p02_lowColumnCode j) i.val

private theorem R05p02_bound_00 : ∀ j : Fin 22,R05p02_digit 0 j<2 := by decide +kernel

private theorem R05p02_bound_01 : ∀ j : Fin 22,R05p02_digit 1 j<2 := by decide +kernel

private theorem R05p02_bound_02 : ∀ j : Fin 22,R05p02_digit 2 j<2 := by decide +kernel

private theorem R05p02_bound_03 : ∀ j : Fin 22,R05p02_digit 3 j<2 := by decide +kernel

private theorem R05p02_bound_04 : ∀ j : Fin 22,R05p02_digit 4 j<2 := by decide +kernel

private theorem R05p02_bound_05 : ∀ j : Fin 22,R05p02_digit 5 j<2 := by decide +kernel

private theorem R05p02_bound_06 : ∀ j : Fin 22,R05p02_digit 6 j<2 := by decide +kernel

private theorem R05p02_bound_07 : ∀ j : Fin 22,R05p02_digit 7 j<2 := by decide +kernel

private theorem R05p02_bound_08 : ∀ j : Fin 22,R05p02_digit 8 j<2 := by decide +kernel

private theorem R05p02_bound_09 : ∀ j : Fin 22,R05p02_digit 9 j<2 := by decide +kernel

private theorem R05p02_bound_10 : ∀ j : Fin 22,R05p02_digit 10 j<2 := by decide +kernel

private theorem R05p02_bound_11 : ∀ j : Fin 22,R05p02_digit 11 j<2 := by decide +kernel

private theorem R05p02_bound_12 : ∀ j : Fin 22,R05p02_digit 12 j<2 := by decide +kernel

private theorem R05p02_bound_13 : ∀ j : Fin 22,R05p02_digit 13 j<2 := by decide +kernel

private theorem R05p02_bound_14 : ∀ j : Fin 22,R05p02_digit 14 j<2 := by decide +kernel

private theorem R05p02_bound_15 : ∀ j : Fin 22,R05p02_digit 15 j<2 := by decide +kernel

private theorem R05p02_bound_16 : ∀ j : Fin 22,R05p02_digit 16 j<2 := by decide +kernel

private theorem R05p02_bound_17 : ∀ j : Fin 22,R05p02_digit 17 j<2 := by decide +kernel

private theorem R05p02_bound_18 : ∀ j : Fin 22,R05p02_digit 18 j<2 := by decide +kernel

private theorem R05p02_bound_19 : ∀ j : Fin 22,R05p02_digit 19 j<2 := by decide +kernel

private theorem R05p02_bound_20 : ∀ j : Fin 22,R05p02_digit 20 j<2 := by decide +kernel

private theorem R05p02_bound_21 : ∀ j : Fin 22,R05p02_digit 21 j<2 := by decide +kernel

theorem R05p02_bound : ∀ i j : Fin 22,R05p02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R05p02_bound_00 j
  · exact R05p02_bound_01 j
  · exact R05p02_bound_02 j
  · exact R05p02_bound_03 j
  · exact R05p02_bound_04 j
  · exact R05p02_bound_05 j
  · exact R05p02_bound_06 j
  · exact R05p02_bound_07 j
  · exact R05p02_bound_08 j
  · exact R05p02_bound_09 j
  · exact R05p02_bound_10 j
  · exact R05p02_bound_11 j
  · exact R05p02_bound_12 j
  · exact R05p02_bound_13 j
  · exact R05p02_bound_14 j
  · exact R05p02_bound_15 j
  · exact R05p02_bound_16 j
  · exact R05p02_bound_17 j
  · exact R05p02_bound_18 j
  · exact R05p02_bound_19 j
  · exact R05p02_bound_20 j
  · exact R05p02_bound_21 j

private theorem R05p02_row_00 : pack 32 (R05p02_digit 0)=R05p02_rowCode 0 := by decide +kernel

private theorem R05p02_row_01 : pack 32 (R05p02_digit 1)=R05p02_rowCode 1 := by decide +kernel

private theorem R05p02_row_02 : pack 32 (R05p02_digit 2)=R05p02_rowCode 2 := by decide +kernel

private theorem R05p02_row_03 : pack 32 (R05p02_digit 3)=R05p02_rowCode 3 := by decide +kernel

private theorem R05p02_row_04 : pack 32 (R05p02_digit 4)=R05p02_rowCode 4 := by decide +kernel

private theorem R05p02_row_05 : pack 32 (R05p02_digit 5)=R05p02_rowCode 5 := by decide +kernel

private theorem R05p02_row_06 : pack 32 (R05p02_digit 6)=R05p02_rowCode 6 := by decide +kernel

private theorem R05p02_row_07 : pack 32 (R05p02_digit 7)=R05p02_rowCode 7 := by decide +kernel

private theorem R05p02_row_08 : pack 32 (R05p02_digit 8)=R05p02_rowCode 8 := by decide +kernel

private theorem R05p02_row_09 : pack 32 (R05p02_digit 9)=R05p02_rowCode 9 := by decide +kernel

private theorem R05p02_row_10 : pack 32 (R05p02_digit 10)=R05p02_rowCode 10 := by decide +kernel

private theorem R05p02_row_11 : pack 32 (R05p02_digit 11)=R05p02_rowCode 11 := by decide +kernel

private theorem R05p02_row_12 : pack 32 (R05p02_digit 12)=R05p02_rowCode 12 := by decide +kernel

private theorem R05p02_row_13 : pack 32 (R05p02_digit 13)=R05p02_rowCode 13 := by decide +kernel

private theorem R05p02_row_14 : pack 32 (R05p02_digit 14)=R05p02_rowCode 14 := by decide +kernel

private theorem R05p02_row_15 : pack 32 (R05p02_digit 15)=R05p02_rowCode 15 := by decide +kernel

private theorem R05p02_row_16 : pack 32 (R05p02_digit 16)=R05p02_rowCode 16 := by decide +kernel

private theorem R05p02_row_17 : pack 32 (R05p02_digit 17)=R05p02_rowCode 17 := by decide +kernel

private theorem R05p02_row_18 : pack 32 (R05p02_digit 18)=R05p02_rowCode 18 := by decide +kernel

private theorem R05p02_row_19 : pack 32 (R05p02_digit 19)=R05p02_rowCode 19 := by decide +kernel

private theorem R05p02_row_20 : pack 32 (R05p02_digit 20)=R05p02_rowCode 20 := by decide +kernel

private theorem R05p02_row_21 : pack 32 (R05p02_digit 21)=R05p02_rowCode 21 := by decide +kernel

theorem R05p02_row_binding : ∀ i : Fin 22,pack 32 (R05p02_digit i)=R05p02_rowCode i := by
  intro i
  fin_cases i
  · exact R05p02_row_00
  · exact R05p02_row_01
  · exact R05p02_row_02
  · exact R05p02_row_03
  · exact R05p02_row_04
  · exact R05p02_row_05
  · exact R05p02_row_06
  · exact R05p02_row_07
  · exact R05p02_row_08
  · exact R05p02_row_09
  · exact R05p02_row_10
  · exact R05p02_row_11
  · exact R05p02_row_12
  · exact R05p02_row_13
  · exact R05p02_row_14
  · exact R05p02_row_15
  · exact R05p02_row_16
  · exact R05p02_row_17
  · exact R05p02_row_18
  · exact R05p02_row_19
  · exact R05p02_row_20
  · exact R05p02_row_21

private theorem R05p02_column_00 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 0)=R05p02_columnCode 0 := by decide +kernel

private theorem R05p02_column_01 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 1)=R05p02_columnCode 1 := by decide +kernel

private theorem R05p02_column_02 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 2)=R05p02_columnCode 2 := by decide +kernel

private theorem R05p02_column_03 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 3)=R05p02_columnCode 3 := by decide +kernel

private theorem R05p02_column_04 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 4)=R05p02_columnCode 4 := by decide +kernel

private theorem R05p02_column_05 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 5)=R05p02_columnCode 5 := by decide +kernel

private theorem R05p02_column_06 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 6)=R05p02_columnCode 6 := by decide +kernel

private theorem R05p02_column_07 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 7)=R05p02_columnCode 7 := by decide +kernel

private theorem R05p02_column_08 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 8)=R05p02_columnCode 8 := by decide +kernel

private theorem R05p02_column_09 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 9)=R05p02_columnCode 9 := by decide +kernel

private theorem R05p02_column_10 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 10)=R05p02_columnCode 10 := by decide +kernel

private theorem R05p02_column_11 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 11)=R05p02_columnCode 11 := by decide +kernel

private theorem R05p02_column_12 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 12)=R05p02_columnCode 12 := by decide +kernel

private theorem R05p02_column_13 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 13)=R05p02_columnCode 13 := by decide +kernel

private theorem R05p02_column_14 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 14)=R05p02_columnCode 14 := by decide +kernel

private theorem R05p02_column_15 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 15)=R05p02_columnCode 15 := by decide +kernel

private theorem R05p02_column_16 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 16)=R05p02_columnCode 16 := by decide +kernel

private theorem R05p02_column_17 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 17)=R05p02_columnCode 17 := by decide +kernel

private theorem R05p02_column_18 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 18)=R05p02_columnCode 18 := by decide +kernel

private theorem R05p02_column_19 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 19)=R05p02_columnCode 19 := by decide +kernel

private theorem R05p02_column_20 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 20)=R05p02_columnCode 20 := by decide +kernel

private theorem R05p02_column_21 : reversePack 32 (fun j : Fin 22 => R05p02_digit j 21)=R05p02_columnCode 21 := by decide +kernel

theorem R05p02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R05p02_digit j i)=R05p02_columnCode i := by
  intro i
  fin_cases i
  · exact R05p02_column_00
  · exact R05p02_column_01
  · exact R05p02_column_02
  · exact R05p02_column_03
  · exact R05p02_column_04
  · exact R05p02_column_05
  · exact R05p02_column_06
  · exact R05p02_column_07
  · exact R05p02_column_08
  · exact R05p02_column_09
  · exact R05p02_column_10
  · exact R05p02_column_11
  · exact R05p02_column_12
  · exact R05p02_column_13
  · exact R05p02_column_14
  · exact R05p02_column_15
  · exact R05p02_column_16
  · exact R05p02_column_17
  · exact R05p02_column_18
  · exact R05p02_column_19
  · exact R05p02_column_20
  · exact R05p02_column_21

def R05p02_data : PackedData 22 2 32 where
  raw := R05p02_digit
  digit_lt := R05p02_bound
  rowCode := R05p02_rowCode
  columnCode := R05p02_columnCode
  row_binding := R05p02_row_binding
  column_binding := R05p02_column_binding

def R05p03_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3389316
  | 1 => 548040
  | 2 => 2878279
  | 3 => 3325604
  | 4 => 3658998
  | 5 => 3200144
  | 6 => 2418224
  | 7 => 1546639
  | 8 => 3150496
  | 9 => 2543657
  | 10 => 2276000
  | 11 => 2048
  | 12 => 2783919
  | 13 => 2503318
  | 14 => 2813375
  | 15 => 2932384
  | 16 => 3416064
  | 17 => 182032
  | 18 => 262144
  | 19 => 2423216
  | 20 => 3307952
  | 21 => 2148112
  | _ => 0

def R05p03_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1181744577440749978624
  | 1 => 1218638030403798041600
  | 2 => 1218638030403798074369
  | 3 => 1181744577440749977632
  | 4 => 41872122575632415195187507101696
  | 5 => 1307264720446039137657520422912
  | 6 => 1049632
  | 7 => 1307264720482932590653886988321
  | 8 => 41872122575595521707073339393025
  | 9 => 40564857930746547915637773075457
  | 10 => 40564857931889091999703774560289
  | 11 => 1307264720446075130203940619296
  | 12 => 1307264719302341005120847773729
  | 13 => 1307265929408752204150229468161
  | 14 => 41872122575596674663729066935328
  | 15 => 40604472013146225329619185206273
  | 16 => 34360787969
  | 17 => 1267689287073096261118370808833
  | 18 => 40853268038062550025233235968
  | 19 => 38960676405179179861024
  | 20 => 1267651809154049017259783913473
  | 21 => 41872085136712093088328650359809
  | _ => 0

def R05p03_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 39614082475806264248220254241
  | 1 => 1237978998846053865129772032
  | 2 => 41872083926605681817832051966977
  | 3 => 39615291364733516629849145377
  | 4 => 1307304614996968400747672666145
  | 5 => 38686806855352867826434081
  | 6 => 39894553236234199336255489
  | 7 => 41873321830045474068413094592544
  | 8 => 1210107564192035564945441
  | 9 => 40566058356268445878018383052801
  | 10 => 1210107565319036058206209
  | 11 => 1125899906842624
  | 12 => 41873323038935553117532221080577
  | 13 => 1307303368293333816932968726529
  | 14 => 41873361724597557345922344551425
  | 15 => 1210107601347833076155393
  | 16 => 1099511660577
  | 17 => 38685664310106618070040576
  | 18 => 32768
  | 19 => 39895769533553846819782657
  | 20 => 39895769533553845747056673
  | 21 => 38685664310106618068992001
  | _ => 0

def R05p03_digit (i j : Fin 22) : ℕ := packedDigit 1 (R05p03_lowColumnCode j) i.val

private theorem R05p03_bound_00 : ∀ j : Fin 22,R05p03_digit 0 j<2 := by decide +kernel

private theorem R05p03_bound_01 : ∀ j : Fin 22,R05p03_digit 1 j<2 := by decide +kernel

private theorem R05p03_bound_02 : ∀ j : Fin 22,R05p03_digit 2 j<2 := by decide +kernel

private theorem R05p03_bound_03 : ∀ j : Fin 22,R05p03_digit 3 j<2 := by decide +kernel

private theorem R05p03_bound_04 : ∀ j : Fin 22,R05p03_digit 4 j<2 := by decide +kernel

private theorem R05p03_bound_05 : ∀ j : Fin 22,R05p03_digit 5 j<2 := by decide +kernel

private theorem R05p03_bound_06 : ∀ j : Fin 22,R05p03_digit 6 j<2 := by decide +kernel

private theorem R05p03_bound_07 : ∀ j : Fin 22,R05p03_digit 7 j<2 := by decide +kernel

private theorem R05p03_bound_08 : ∀ j : Fin 22,R05p03_digit 8 j<2 := by decide +kernel

private theorem R05p03_bound_09 : ∀ j : Fin 22,R05p03_digit 9 j<2 := by decide +kernel

private theorem R05p03_bound_10 : ∀ j : Fin 22,R05p03_digit 10 j<2 := by decide +kernel

private theorem R05p03_bound_11 : ∀ j : Fin 22,R05p03_digit 11 j<2 := by decide +kernel

private theorem R05p03_bound_12 : ∀ j : Fin 22,R05p03_digit 12 j<2 := by decide +kernel

private theorem R05p03_bound_13 : ∀ j : Fin 22,R05p03_digit 13 j<2 := by decide +kernel

private theorem R05p03_bound_14 : ∀ j : Fin 22,R05p03_digit 14 j<2 := by decide +kernel

private theorem R05p03_bound_15 : ∀ j : Fin 22,R05p03_digit 15 j<2 := by decide +kernel

private theorem R05p03_bound_16 : ∀ j : Fin 22,R05p03_digit 16 j<2 := by decide +kernel

private theorem R05p03_bound_17 : ∀ j : Fin 22,R05p03_digit 17 j<2 := by decide +kernel

private theorem R05p03_bound_18 : ∀ j : Fin 22,R05p03_digit 18 j<2 := by decide +kernel

private theorem R05p03_bound_19 : ∀ j : Fin 22,R05p03_digit 19 j<2 := by decide +kernel

private theorem R05p03_bound_20 : ∀ j : Fin 22,R05p03_digit 20 j<2 := by decide +kernel

private theorem R05p03_bound_21 : ∀ j : Fin 22,R05p03_digit 21 j<2 := by decide +kernel

theorem R05p03_bound : ∀ i j : Fin 22,R05p03_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R05p03_bound_00 j
  · exact R05p03_bound_01 j
  · exact R05p03_bound_02 j
  · exact R05p03_bound_03 j
  · exact R05p03_bound_04 j
  · exact R05p03_bound_05 j
  · exact R05p03_bound_06 j
  · exact R05p03_bound_07 j
  · exact R05p03_bound_08 j
  · exact R05p03_bound_09 j
  · exact R05p03_bound_10 j
  · exact R05p03_bound_11 j
  · exact R05p03_bound_12 j
  · exact R05p03_bound_13 j
  · exact R05p03_bound_14 j
  · exact R05p03_bound_15 j
  · exact R05p03_bound_16 j
  · exact R05p03_bound_17 j
  · exact R05p03_bound_18 j
  · exact R05p03_bound_19 j
  · exact R05p03_bound_20 j
  · exact R05p03_bound_21 j

private theorem R05p03_row_00 : pack 32 (R05p03_digit 0)=R05p03_rowCode 0 := by decide +kernel

private theorem R05p03_row_01 : pack 32 (R05p03_digit 1)=R05p03_rowCode 1 := by decide +kernel

private theorem R05p03_row_02 : pack 32 (R05p03_digit 2)=R05p03_rowCode 2 := by decide +kernel

private theorem R05p03_row_03 : pack 32 (R05p03_digit 3)=R05p03_rowCode 3 := by decide +kernel

private theorem R05p03_row_04 : pack 32 (R05p03_digit 4)=R05p03_rowCode 4 := by decide +kernel

private theorem R05p03_row_05 : pack 32 (R05p03_digit 5)=R05p03_rowCode 5 := by decide +kernel

private theorem R05p03_row_06 : pack 32 (R05p03_digit 6)=R05p03_rowCode 6 := by decide +kernel

private theorem R05p03_row_07 : pack 32 (R05p03_digit 7)=R05p03_rowCode 7 := by decide +kernel

private theorem R05p03_row_08 : pack 32 (R05p03_digit 8)=R05p03_rowCode 8 := by decide +kernel

private theorem R05p03_row_09 : pack 32 (R05p03_digit 9)=R05p03_rowCode 9 := by decide +kernel

private theorem R05p03_row_10 : pack 32 (R05p03_digit 10)=R05p03_rowCode 10 := by decide +kernel

private theorem R05p03_row_11 : pack 32 (R05p03_digit 11)=R05p03_rowCode 11 := by decide +kernel

private theorem R05p03_row_12 : pack 32 (R05p03_digit 12)=R05p03_rowCode 12 := by decide +kernel

private theorem R05p03_row_13 : pack 32 (R05p03_digit 13)=R05p03_rowCode 13 := by decide +kernel

private theorem R05p03_row_14 : pack 32 (R05p03_digit 14)=R05p03_rowCode 14 := by decide +kernel

private theorem R05p03_row_15 : pack 32 (R05p03_digit 15)=R05p03_rowCode 15 := by decide +kernel

private theorem R05p03_row_16 : pack 32 (R05p03_digit 16)=R05p03_rowCode 16 := by decide +kernel

private theorem R05p03_row_17 : pack 32 (R05p03_digit 17)=R05p03_rowCode 17 := by decide +kernel

private theorem R05p03_row_18 : pack 32 (R05p03_digit 18)=R05p03_rowCode 18 := by decide +kernel

private theorem R05p03_row_19 : pack 32 (R05p03_digit 19)=R05p03_rowCode 19 := by decide +kernel

private theorem R05p03_row_20 : pack 32 (R05p03_digit 20)=R05p03_rowCode 20 := by decide +kernel

private theorem R05p03_row_21 : pack 32 (R05p03_digit 21)=R05p03_rowCode 21 := by decide +kernel

theorem R05p03_row_binding : ∀ i : Fin 22,pack 32 (R05p03_digit i)=R05p03_rowCode i := by
  intro i
  fin_cases i
  · exact R05p03_row_00
  · exact R05p03_row_01
  · exact R05p03_row_02
  · exact R05p03_row_03
  · exact R05p03_row_04
  · exact R05p03_row_05
  · exact R05p03_row_06
  · exact R05p03_row_07
  · exact R05p03_row_08
  · exact R05p03_row_09
  · exact R05p03_row_10
  · exact R05p03_row_11
  · exact R05p03_row_12
  · exact R05p03_row_13
  · exact R05p03_row_14
  · exact R05p03_row_15
  · exact R05p03_row_16
  · exact R05p03_row_17
  · exact R05p03_row_18
  · exact R05p03_row_19
  · exact R05p03_row_20
  · exact R05p03_row_21

private theorem R05p03_column_00 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 0)=R05p03_columnCode 0 := by decide +kernel

private theorem R05p03_column_01 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 1)=R05p03_columnCode 1 := by decide +kernel

private theorem R05p03_column_02 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 2)=R05p03_columnCode 2 := by decide +kernel

private theorem R05p03_column_03 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 3)=R05p03_columnCode 3 := by decide +kernel

private theorem R05p03_column_04 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 4)=R05p03_columnCode 4 := by decide +kernel

private theorem R05p03_column_05 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 5)=R05p03_columnCode 5 := by decide +kernel

private theorem R05p03_column_06 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 6)=R05p03_columnCode 6 := by decide +kernel

private theorem R05p03_column_07 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 7)=R05p03_columnCode 7 := by decide +kernel

private theorem R05p03_column_08 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 8)=R05p03_columnCode 8 := by decide +kernel

private theorem R05p03_column_09 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 9)=R05p03_columnCode 9 := by decide +kernel

private theorem R05p03_column_10 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 10)=R05p03_columnCode 10 := by decide +kernel

private theorem R05p03_column_11 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 11)=R05p03_columnCode 11 := by decide +kernel

private theorem R05p03_column_12 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 12)=R05p03_columnCode 12 := by decide +kernel

private theorem R05p03_column_13 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 13)=R05p03_columnCode 13 := by decide +kernel

private theorem R05p03_column_14 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 14)=R05p03_columnCode 14 := by decide +kernel

private theorem R05p03_column_15 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 15)=R05p03_columnCode 15 := by decide +kernel

private theorem R05p03_column_16 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 16)=R05p03_columnCode 16 := by decide +kernel

private theorem R05p03_column_17 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 17)=R05p03_columnCode 17 := by decide +kernel

private theorem R05p03_column_18 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 18)=R05p03_columnCode 18 := by decide +kernel

private theorem R05p03_column_19 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 19)=R05p03_columnCode 19 := by decide +kernel

private theorem R05p03_column_20 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 20)=R05p03_columnCode 20 := by decide +kernel

private theorem R05p03_column_21 : reversePack 32 (fun j : Fin 22 => R05p03_digit j 21)=R05p03_columnCode 21 := by decide +kernel

theorem R05p03_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R05p03_digit j i)=R05p03_columnCode i := by
  intro i
  fin_cases i
  · exact R05p03_column_00
  · exact R05p03_column_01
  · exact R05p03_column_02
  · exact R05p03_column_03
  · exact R05p03_column_04
  · exact R05p03_column_05
  · exact R05p03_column_06
  · exact R05p03_column_07
  · exact R05p03_column_08
  · exact R05p03_column_09
  · exact R05p03_column_10
  · exact R05p03_column_11
  · exact R05p03_column_12
  · exact R05p03_column_13
  · exact R05p03_column_14
  · exact R05p03_column_15
  · exact R05p03_column_16
  · exact R05p03_column_17
  · exact R05p03_column_18
  · exact R05p03_column_19
  · exact R05p03_column_20
  · exact R05p03_column_21

def R05p03_data : PackedData 22 2 32 where
  raw := R05p03_digit
  digit_lt := R05p03_bound
  rowCode := R05p03_rowCode
  columnCode := R05p03_columnCode
  row_binding := R05p03_row_binding
  column_binding := R05p03_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches02

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches03
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R05e02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 828872
  | 1 => 466203
  | 2 => 3183755
  | 3 => 3689464
  | 4 => 3736310
  | 5 => 3956937
  | 6 => 511094
  | 7 => 223023
  | 8 => 3758393
  | 9 => 3929088
  | 10 => 222127
  | 11 => 2048
  | 12 => 227247
  | 13 => 1008358
  | 14 => 401279
  | 15 => 255919
  | 16 => 3181622
  | 17 => 473296
  | 18 => 262144
  | 19 => 941951
  | 20 => 1466239
  | 21 => 2439376
  | _ => 0

def R05e02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1307264720446039102506466804768
  | 1 => 1307265929408752204184590222368
  | 2 => 1307265929408752204184590221312
  | 3 => 1307264720446039102506466837537
  | 4 => 41872123784521341322768740810784
  | 5 => 1307265929408752205284101881856
  | 6 => 41872122575632415195187507134465
  | 7 => 40564857930746547914537222308865
  | 8 => 1307264720446039102506433282081
  | 9 => 1307264720482932589554341806080
  | 10 => 1307265929371857625321635316769
  | 11 => 41872123784521377351565758726176
  | 12 => 41872122575596674664827470218272
  | 13 => 40564857930746547949755953053697
  | 14 => 1307264719302341005121920466944
  | 15 => 1246704751512771782247425
  | 16 => 40564857930746547950856505917472
  | 17 => 1307303406109160292873377153056
  | 18 => 41873360515671700575462405177377
  | 19 => 39614081294025693228109430785
  | 20 => 1267651809154049052409796264960
  | 21 => 40564820416229160498807595631616
  | _ => 0

def R05e02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1237979035738381994495607808
  | 1 => 41833746433234013975828447133696
  | 2 => 41833707748751483314365980999713
  | 3 => 1277873588903682298529973281
  | 4 => 1307304614998085258235453899809
  | 5 => 40566057186302149712977846109217
  | 6 => 1307304613816377870745796116480
  | 7 => 41873323037791889852675002466304
  | 8 => 40566097041931568160198258328609
  | 9 => 36065116370764833
  | 10 => 41873323038972445444595394805760
  | 11 => 1125899906842624
  | 12 => 41873323038972481508576785858560
  | 13 => 1307265929371857591235735749632
  | 14 => 41873361761197050543716128817152
  | 15 => 41873323038972481473393487511552
  | 16 => 1307304576037446007754240032801
  | 17 => 38724585752313991988805632
  | 18 => 32768
  | 19 => 41873361761197050543750488556544
  | 20 => 41873361761197050543750488555552
  | 21 => 38724585752313991987757057
  | _ => 0

def R05e02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R05e02_lowColumnCode j) i.val

private theorem R05e02_bound_00 : ∀ j : Fin 22,R05e02_digit 0 j<2 := by decide +kernel

private theorem R05e02_bound_01 : ∀ j : Fin 22,R05e02_digit 1 j<2 := by decide +kernel

private theorem R05e02_bound_02 : ∀ j : Fin 22,R05e02_digit 2 j<2 := by decide +kernel

private theorem R05e02_bound_03 : ∀ j : Fin 22,R05e02_digit 3 j<2 := by decide +kernel

private theorem R05e02_bound_04 : ∀ j : Fin 22,R05e02_digit 4 j<2 := by decide +kernel

private theorem R05e02_bound_05 : ∀ j : Fin 22,R05e02_digit 5 j<2 := by decide +kernel

private theorem R05e02_bound_06 : ∀ j : Fin 22,R05e02_digit 6 j<2 := by decide +kernel

private theorem R05e02_bound_07 : ∀ j : Fin 22,R05e02_digit 7 j<2 := by decide +kernel

private theorem R05e02_bound_08 : ∀ j : Fin 22,R05e02_digit 8 j<2 := by decide +kernel

private theorem R05e02_bound_09 : ∀ j : Fin 22,R05e02_digit 9 j<2 := by decide +kernel

private theorem R05e02_bound_10 : ∀ j : Fin 22,R05e02_digit 10 j<2 := by decide +kernel

private theorem R05e02_bound_11 : ∀ j : Fin 22,R05e02_digit 11 j<2 := by decide +kernel

private theorem R05e02_bound_12 : ∀ j : Fin 22,R05e02_digit 12 j<2 := by decide +kernel

private theorem R05e02_bound_13 : ∀ j : Fin 22,R05e02_digit 13 j<2 := by decide +kernel

private theorem R05e02_bound_14 : ∀ j : Fin 22,R05e02_digit 14 j<2 := by decide +kernel

private theorem R05e02_bound_15 : ∀ j : Fin 22,R05e02_digit 15 j<2 := by decide +kernel

private theorem R05e02_bound_16 : ∀ j : Fin 22,R05e02_digit 16 j<2 := by decide +kernel

private theorem R05e02_bound_17 : ∀ j : Fin 22,R05e02_digit 17 j<2 := by decide +kernel

private theorem R05e02_bound_18 : ∀ j : Fin 22,R05e02_digit 18 j<2 := by decide +kernel

private theorem R05e02_bound_19 : ∀ j : Fin 22,R05e02_digit 19 j<2 := by decide +kernel

private theorem R05e02_bound_20 : ∀ j : Fin 22,R05e02_digit 20 j<2 := by decide +kernel

private theorem R05e02_bound_21 : ∀ j : Fin 22,R05e02_digit 21 j<2 := by decide +kernel

theorem R05e02_bound : ∀ i j : Fin 22,R05e02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R05e02_bound_00 j
  · exact R05e02_bound_01 j
  · exact R05e02_bound_02 j
  · exact R05e02_bound_03 j
  · exact R05e02_bound_04 j
  · exact R05e02_bound_05 j
  · exact R05e02_bound_06 j
  · exact R05e02_bound_07 j
  · exact R05e02_bound_08 j
  · exact R05e02_bound_09 j
  · exact R05e02_bound_10 j
  · exact R05e02_bound_11 j
  · exact R05e02_bound_12 j
  · exact R05e02_bound_13 j
  · exact R05e02_bound_14 j
  · exact R05e02_bound_15 j
  · exact R05e02_bound_16 j
  · exact R05e02_bound_17 j
  · exact R05e02_bound_18 j
  · exact R05e02_bound_19 j
  · exact R05e02_bound_20 j
  · exact R05e02_bound_21 j

private theorem R05e02_row_00 : pack 32 (R05e02_digit 0)=R05e02_rowCode 0 := by decide +kernel

private theorem R05e02_row_01 : pack 32 (R05e02_digit 1)=R05e02_rowCode 1 := by decide +kernel

private theorem R05e02_row_02 : pack 32 (R05e02_digit 2)=R05e02_rowCode 2 := by decide +kernel

private theorem R05e02_row_03 : pack 32 (R05e02_digit 3)=R05e02_rowCode 3 := by decide +kernel

private theorem R05e02_row_04 : pack 32 (R05e02_digit 4)=R05e02_rowCode 4 := by decide +kernel

private theorem R05e02_row_05 : pack 32 (R05e02_digit 5)=R05e02_rowCode 5 := by decide +kernel

private theorem R05e02_row_06 : pack 32 (R05e02_digit 6)=R05e02_rowCode 6 := by decide +kernel

private theorem R05e02_row_07 : pack 32 (R05e02_digit 7)=R05e02_rowCode 7 := by decide +kernel

private theorem R05e02_row_08 : pack 32 (R05e02_digit 8)=R05e02_rowCode 8 := by decide +kernel

private theorem R05e02_row_09 : pack 32 (R05e02_digit 9)=R05e02_rowCode 9 := by decide +kernel

private theorem R05e02_row_10 : pack 32 (R05e02_digit 10)=R05e02_rowCode 10 := by decide +kernel

private theorem R05e02_row_11 : pack 32 (R05e02_digit 11)=R05e02_rowCode 11 := by decide +kernel

private theorem R05e02_row_12 : pack 32 (R05e02_digit 12)=R05e02_rowCode 12 := by decide +kernel

private theorem R05e02_row_13 : pack 32 (R05e02_digit 13)=R05e02_rowCode 13 := by decide +kernel

private theorem R05e02_row_14 : pack 32 (R05e02_digit 14)=R05e02_rowCode 14 := by decide +kernel

private theorem R05e02_row_15 : pack 32 (R05e02_digit 15)=R05e02_rowCode 15 := by decide +kernel

private theorem R05e02_row_16 : pack 32 (R05e02_digit 16)=R05e02_rowCode 16 := by decide +kernel

private theorem R05e02_row_17 : pack 32 (R05e02_digit 17)=R05e02_rowCode 17 := by decide +kernel

private theorem R05e02_row_18 : pack 32 (R05e02_digit 18)=R05e02_rowCode 18 := by decide +kernel

private theorem R05e02_row_19 : pack 32 (R05e02_digit 19)=R05e02_rowCode 19 := by decide +kernel

private theorem R05e02_row_20 : pack 32 (R05e02_digit 20)=R05e02_rowCode 20 := by decide +kernel

private theorem R05e02_row_21 : pack 32 (R05e02_digit 21)=R05e02_rowCode 21 := by decide +kernel

theorem R05e02_row_binding : ∀ i : Fin 22,pack 32 (R05e02_digit i)=R05e02_rowCode i := by
  intro i
  fin_cases i
  · exact R05e02_row_00
  · exact R05e02_row_01
  · exact R05e02_row_02
  · exact R05e02_row_03
  · exact R05e02_row_04
  · exact R05e02_row_05
  · exact R05e02_row_06
  · exact R05e02_row_07
  · exact R05e02_row_08
  · exact R05e02_row_09
  · exact R05e02_row_10
  · exact R05e02_row_11
  · exact R05e02_row_12
  · exact R05e02_row_13
  · exact R05e02_row_14
  · exact R05e02_row_15
  · exact R05e02_row_16
  · exact R05e02_row_17
  · exact R05e02_row_18
  · exact R05e02_row_19
  · exact R05e02_row_20
  · exact R05e02_row_21

private theorem R05e02_column_00 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 0)=R05e02_columnCode 0 := by decide +kernel

private theorem R05e02_column_01 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 1)=R05e02_columnCode 1 := by decide +kernel

private theorem R05e02_column_02 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 2)=R05e02_columnCode 2 := by decide +kernel

private theorem R05e02_column_03 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 3)=R05e02_columnCode 3 := by decide +kernel

private theorem R05e02_column_04 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 4)=R05e02_columnCode 4 := by decide +kernel

private theorem R05e02_column_05 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 5)=R05e02_columnCode 5 := by decide +kernel

private theorem R05e02_column_06 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 6)=R05e02_columnCode 6 := by decide +kernel

private theorem R05e02_column_07 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 7)=R05e02_columnCode 7 := by decide +kernel

private theorem R05e02_column_08 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 8)=R05e02_columnCode 8 := by decide +kernel

private theorem R05e02_column_09 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 9)=R05e02_columnCode 9 := by decide +kernel

private theorem R05e02_column_10 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 10)=R05e02_columnCode 10 := by decide +kernel

private theorem R05e02_column_11 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 11)=R05e02_columnCode 11 := by decide +kernel

private theorem R05e02_column_12 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 12)=R05e02_columnCode 12 := by decide +kernel

private theorem R05e02_column_13 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 13)=R05e02_columnCode 13 := by decide +kernel

private theorem R05e02_column_14 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 14)=R05e02_columnCode 14 := by decide +kernel

private theorem R05e02_column_15 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 15)=R05e02_columnCode 15 := by decide +kernel

private theorem R05e02_column_16 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 16)=R05e02_columnCode 16 := by decide +kernel

private theorem R05e02_column_17 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 17)=R05e02_columnCode 17 := by decide +kernel

private theorem R05e02_column_18 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 18)=R05e02_columnCode 18 := by decide +kernel

private theorem R05e02_column_19 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 19)=R05e02_columnCode 19 := by decide +kernel

private theorem R05e02_column_20 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 20)=R05e02_columnCode 20 := by decide +kernel

private theorem R05e02_column_21 : reversePack 32 (fun j : Fin 22 => R05e02_digit j 21)=R05e02_columnCode 21 := by decide +kernel

theorem R05e02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R05e02_digit j i)=R05e02_columnCode i := by
  intro i
  fin_cases i
  · exact R05e02_column_00
  · exact R05e02_column_01
  · exact R05e02_column_02
  · exact R05e02_column_03
  · exact R05e02_column_04
  · exact R05e02_column_05
  · exact R05e02_column_06
  · exact R05e02_column_07
  · exact R05e02_column_08
  · exact R05e02_column_09
  · exact R05e02_column_10
  · exact R05e02_column_11
  · exact R05e02_column_12
  · exact R05e02_column_13
  · exact R05e02_column_14
  · exact R05e02_column_15
  · exact R05e02_column_16
  · exact R05e02_column_17
  · exact R05e02_column_18
  · exact R05e02_column_19
  · exact R05e02_column_20
  · exact R05e02_column_21

def R05e02_data : PackedData 22 2 32 where
  raw := R05e02_digit
  digit_lt := R05e02_bound
  rowCode := R05e02_rowCode
  columnCode := R05e02_columnCode
  row_binding := R05e02_row_binding
  column_binding := R05e02_column_binding

def R06p03_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3568010
  | 1 => 393899
  | 2 => 4079159
  | 3 => 972836
  | 4 => 3449511
  | 5 => 445110
  | 6 => 1914900
  | 7 => 3555489
  | 8 => 787110
  | 9 => 580278
  | 10 => 2766864
  | 11 => 967334
  | 12 => 3340982
  | 13 => 2814496
  | 14 => 3072674
  | 15 => 3574340
  | 16 => 3571716
  | 17 => 559796
  | 18 => 1849910
  | 19 => 281140
  | 20 => 3416064
  | 21 => 1231408
  | _ => 0

def R06p03_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 34360788000
  | 1 => 1237941221065987577854559265
  | 2 => 40891953628585681378216018944
  | 3 => 33
  | 4 => 40605709914227140147689757344768
  | 5 => 40605709915444660160584498578464
  | 6 => 37778931862957161709568
  | 7 => 38686808008275470905770017
  | 8 => 1
  | 9 => 40605709953223592023507300516896
  | 10 => 1024
  | 11 => 40605709952006072010646919087104
  | 12 => 1237940077332951012277781505
  | 13 => 1268888541486153938042021217281
  | 14 => 40604433289779147111076496179201
  | 15 => 40564859140852994087965292527616
  | 16 => 1073741824
  | 17 => 40564820455226767510581595374625
  | 18 => 1308503869410026078804120732705
  | 19 => 1276626883035348255203427328
  | 20 => 41833708994276760028792482694145
  | 21 => 1267651848151620035386744505345
  | _ => 0

def R06p03_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1268888541484999926954677272609
  | 1 => 41833708957678419786517298839552
  | 2 => 41872123783341939813436160508961
  | 3 => 39615290182952944545660175360
  | 4 => 41872085098896266576139756011553
  | 5 => 1307304577219154521213600038912
  | 6 => 39652766883360999114186720288
  | 7 => 40564820417409752083275449401377
  | 8 => 1307265891592925727144668070912
  | 9 => 1307304577219154556397971047424
  | 10 => 38685626228830317382206465
  | 11 => 1307265891592925727180102599680
  | 12 => 1307304577219154557497483722785
  | 13 => 1208926972572453099799553
  | 14 => 1267651810335793559482842252289
  | 15 => 39614119037218079159522197537
  | 16 => 39614081257132168797846798369
  | 17 => 39653976990925119682536014848
  | 18 => 1307304576038562936744637924384
  | 19 => 39653975810333498998410739712
  | 20 => 1099511660577
  | 21 => 39894553201330202713522208
  | _ => 0

def R06p03_digit (i j : Fin 22) : ℕ := packedDigit 1 (R06p03_lowColumnCode j) i.val

private theorem R06p03_bound_00 : ∀ j : Fin 22,R06p03_digit 0 j<2 := by decide +kernel

private theorem R06p03_bound_01 : ∀ j : Fin 22,R06p03_digit 1 j<2 := by decide +kernel

private theorem R06p03_bound_02 : ∀ j : Fin 22,R06p03_digit 2 j<2 := by decide +kernel

private theorem R06p03_bound_03 : ∀ j : Fin 22,R06p03_digit 3 j<2 := by decide +kernel

private theorem R06p03_bound_04 : ∀ j : Fin 22,R06p03_digit 4 j<2 := by decide +kernel

private theorem R06p03_bound_05 : ∀ j : Fin 22,R06p03_digit 5 j<2 := by decide +kernel

private theorem R06p03_bound_06 : ∀ j : Fin 22,R06p03_digit 6 j<2 := by decide +kernel

private theorem R06p03_bound_07 : ∀ j : Fin 22,R06p03_digit 7 j<2 := by decide +kernel

private theorem R06p03_bound_08 : ∀ j : Fin 22,R06p03_digit 8 j<2 := by decide +kernel

private theorem R06p03_bound_09 : ∀ j : Fin 22,R06p03_digit 9 j<2 := by decide +kernel

private theorem R06p03_bound_10 : ∀ j : Fin 22,R06p03_digit 10 j<2 := by decide +kernel

private theorem R06p03_bound_11 : ∀ j : Fin 22,R06p03_digit 11 j<2 := by decide +kernel

private theorem R06p03_bound_12 : ∀ j : Fin 22,R06p03_digit 12 j<2 := by decide +kernel

private theorem R06p03_bound_13 : ∀ j : Fin 22,R06p03_digit 13 j<2 := by decide +kernel

private theorem R06p03_bound_14 : ∀ j : Fin 22,R06p03_digit 14 j<2 := by decide +kernel

private theorem R06p03_bound_15 : ∀ j : Fin 22,R06p03_digit 15 j<2 := by decide +kernel

private theorem R06p03_bound_16 : ∀ j : Fin 22,R06p03_digit 16 j<2 := by decide +kernel

private theorem R06p03_bound_17 : ∀ j : Fin 22,R06p03_digit 17 j<2 := by decide +kernel

private theorem R06p03_bound_18 : ∀ j : Fin 22,R06p03_digit 18 j<2 := by decide +kernel

private theorem R06p03_bound_19 : ∀ j : Fin 22,R06p03_digit 19 j<2 := by decide +kernel

private theorem R06p03_bound_20 : ∀ j : Fin 22,R06p03_digit 20 j<2 := by decide +kernel

private theorem R06p03_bound_21 : ∀ j : Fin 22,R06p03_digit 21 j<2 := by decide +kernel

theorem R06p03_bound : ∀ i j : Fin 22,R06p03_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R06p03_bound_00 j
  · exact R06p03_bound_01 j
  · exact R06p03_bound_02 j
  · exact R06p03_bound_03 j
  · exact R06p03_bound_04 j
  · exact R06p03_bound_05 j
  · exact R06p03_bound_06 j
  · exact R06p03_bound_07 j
  · exact R06p03_bound_08 j
  · exact R06p03_bound_09 j
  · exact R06p03_bound_10 j
  · exact R06p03_bound_11 j
  · exact R06p03_bound_12 j
  · exact R06p03_bound_13 j
  · exact R06p03_bound_14 j
  · exact R06p03_bound_15 j
  · exact R06p03_bound_16 j
  · exact R06p03_bound_17 j
  · exact R06p03_bound_18 j
  · exact R06p03_bound_19 j
  · exact R06p03_bound_20 j
  · exact R06p03_bound_21 j

private theorem R06p03_row_00 : pack 32 (R06p03_digit 0)=R06p03_rowCode 0 := by decide +kernel

private theorem R06p03_row_01 : pack 32 (R06p03_digit 1)=R06p03_rowCode 1 := by decide +kernel

private theorem R06p03_row_02 : pack 32 (R06p03_digit 2)=R06p03_rowCode 2 := by decide +kernel

private theorem R06p03_row_03 : pack 32 (R06p03_digit 3)=R06p03_rowCode 3 := by decide +kernel

private theorem R06p03_row_04 : pack 32 (R06p03_digit 4)=R06p03_rowCode 4 := by decide +kernel

private theorem R06p03_row_05 : pack 32 (R06p03_digit 5)=R06p03_rowCode 5 := by decide +kernel

private theorem R06p03_row_06 : pack 32 (R06p03_digit 6)=R06p03_rowCode 6 := by decide +kernel

private theorem R06p03_row_07 : pack 32 (R06p03_digit 7)=R06p03_rowCode 7 := by decide +kernel

private theorem R06p03_row_08 : pack 32 (R06p03_digit 8)=R06p03_rowCode 8 := by decide +kernel

private theorem R06p03_row_09 : pack 32 (R06p03_digit 9)=R06p03_rowCode 9 := by decide +kernel

private theorem R06p03_row_10 : pack 32 (R06p03_digit 10)=R06p03_rowCode 10 := by decide +kernel

private theorem R06p03_row_11 : pack 32 (R06p03_digit 11)=R06p03_rowCode 11 := by decide +kernel

private theorem R06p03_row_12 : pack 32 (R06p03_digit 12)=R06p03_rowCode 12 := by decide +kernel

private theorem R06p03_row_13 : pack 32 (R06p03_digit 13)=R06p03_rowCode 13 := by decide +kernel

private theorem R06p03_row_14 : pack 32 (R06p03_digit 14)=R06p03_rowCode 14 := by decide +kernel

private theorem R06p03_row_15 : pack 32 (R06p03_digit 15)=R06p03_rowCode 15 := by decide +kernel

private theorem R06p03_row_16 : pack 32 (R06p03_digit 16)=R06p03_rowCode 16 := by decide +kernel

private theorem R06p03_row_17 : pack 32 (R06p03_digit 17)=R06p03_rowCode 17 := by decide +kernel

private theorem R06p03_row_18 : pack 32 (R06p03_digit 18)=R06p03_rowCode 18 := by decide +kernel

private theorem R06p03_row_19 : pack 32 (R06p03_digit 19)=R06p03_rowCode 19 := by decide +kernel

private theorem R06p03_row_20 : pack 32 (R06p03_digit 20)=R06p03_rowCode 20 := by decide +kernel

private theorem R06p03_row_21 : pack 32 (R06p03_digit 21)=R06p03_rowCode 21 := by decide +kernel

theorem R06p03_row_binding : ∀ i : Fin 22,pack 32 (R06p03_digit i)=R06p03_rowCode i := by
  intro i
  fin_cases i
  · exact R06p03_row_00
  · exact R06p03_row_01
  · exact R06p03_row_02
  · exact R06p03_row_03
  · exact R06p03_row_04
  · exact R06p03_row_05
  · exact R06p03_row_06
  · exact R06p03_row_07
  · exact R06p03_row_08
  · exact R06p03_row_09
  · exact R06p03_row_10
  · exact R06p03_row_11
  · exact R06p03_row_12
  · exact R06p03_row_13
  · exact R06p03_row_14
  · exact R06p03_row_15
  · exact R06p03_row_16
  · exact R06p03_row_17
  · exact R06p03_row_18
  · exact R06p03_row_19
  · exact R06p03_row_20
  · exact R06p03_row_21

private theorem R06p03_column_00 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 0)=R06p03_columnCode 0 := by decide +kernel

private theorem R06p03_column_01 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 1)=R06p03_columnCode 1 := by decide +kernel

private theorem R06p03_column_02 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 2)=R06p03_columnCode 2 := by decide +kernel

private theorem R06p03_column_03 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 3)=R06p03_columnCode 3 := by decide +kernel

private theorem R06p03_column_04 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 4)=R06p03_columnCode 4 := by decide +kernel

private theorem R06p03_column_05 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 5)=R06p03_columnCode 5 := by decide +kernel

private theorem R06p03_column_06 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 6)=R06p03_columnCode 6 := by decide +kernel

private theorem R06p03_column_07 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 7)=R06p03_columnCode 7 := by decide +kernel

private theorem R06p03_column_08 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 8)=R06p03_columnCode 8 := by decide +kernel

private theorem R06p03_column_09 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 9)=R06p03_columnCode 9 := by decide +kernel

private theorem R06p03_column_10 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 10)=R06p03_columnCode 10 := by decide +kernel

private theorem R06p03_column_11 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 11)=R06p03_columnCode 11 := by decide +kernel

private theorem R06p03_column_12 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 12)=R06p03_columnCode 12 := by decide +kernel

private theorem R06p03_column_13 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 13)=R06p03_columnCode 13 := by decide +kernel

private theorem R06p03_column_14 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 14)=R06p03_columnCode 14 := by decide +kernel

private theorem R06p03_column_15 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 15)=R06p03_columnCode 15 := by decide +kernel

private theorem R06p03_column_16 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 16)=R06p03_columnCode 16 := by decide +kernel

private theorem R06p03_column_17 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 17)=R06p03_columnCode 17 := by decide +kernel

private theorem R06p03_column_18 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 18)=R06p03_columnCode 18 := by decide +kernel

private theorem R06p03_column_19 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 19)=R06p03_columnCode 19 := by decide +kernel

private theorem R06p03_column_20 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 20)=R06p03_columnCode 20 := by decide +kernel

private theorem R06p03_column_21 : reversePack 32 (fun j : Fin 22 => R06p03_digit j 21)=R06p03_columnCode 21 := by decide +kernel

theorem R06p03_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R06p03_digit j i)=R06p03_columnCode i := by
  intro i
  fin_cases i
  · exact R06p03_column_00
  · exact R06p03_column_01
  · exact R06p03_column_02
  · exact R06p03_column_03
  · exact R06p03_column_04
  · exact R06p03_column_05
  · exact R06p03_column_06
  · exact R06p03_column_07
  · exact R06p03_column_08
  · exact R06p03_column_09
  · exact R06p03_column_10
  · exact R06p03_column_11
  · exact R06p03_column_12
  · exact R06p03_column_13
  · exact R06p03_column_14
  · exact R06p03_column_15
  · exact R06p03_column_16
  · exact R06p03_column_17
  · exact R06p03_column_18
  · exact R06p03_column_19
  · exact R06p03_column_20
  · exact R06p03_column_21

def R06p03_data : PackedData 22 2 32 where
  raw := R06p03_digit
  digit_lt := R06p03_bound
  rowCode := R06p03_rowCode
  columnCode := R06p03_columnCode
  row_binding := R06p03_row_binding
  column_binding := R06p03_column_binding

def R06p04_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3338383
  | 1 => 164782
  | 2 => 3864612
  | 3 => 663095
  | 4 => 2953861
  | 5 => 2525239
  | 6 => 297014
  | 7 => 3555489
  | 8 => 2900007
  | 9 => 580278
  | 10 => 2766864
  | 11 => 967334
  | 12 => 3340982
  | 13 => 806914
  | 14 => 3072674
  | 15 => 1112758
  | 16 => 1057318
  | 17 => 559796
  | 18 => 1849910
  | 19 => 2243270
  | 20 => 3416064
  | 21 => 1231408
  | _ => 0

def R06p04_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1133906001921
  | 1 => 40853269219843122109454778401
  | 2 => 40891953628585681378216018977
  | 3 => 33
  | 4 => 40566095870748939841850147110912
  | 5 => 40566097080855385981227716609056
  | 6 => 39614081257132168796771975168
  | 7 => 39652805844072306125294272545
  | 8 => 32
  | 9 => 40605711162112518148889510969376
  | 10 => 32768
  | 11 => 40605709952006072010646919087104
  | 12 => 40852059113396982765138772993
  | 13 => 1308503869411144096276635714561
  | 14 => 40564819246300946806336363955201
  | 15 => 40564857931890280985189771379745
  | 16 => 1048576
  | 17 => 40604433289742254713644611830817
  | 18 => 1268888541485035920568431411200
  | 19 => 1276626883035348254130734080
  | 20 => 41833708994276760028791407903745
  | 21 => 1307264682667107239549306143745
  | _ => 0

def R06p04_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41873321830008579455499606425633
  | 1 => 1308503831669104595568061054976
  | 2 => 39615290182952945645171770401
  | 3 => 41872123783341939812336648848384
  | 4 => 40604433289742217594097698374657
  | 5 => 41872123783340750826851724722177
  | 6 => 1307304576037409978957221101568
  | 7 => 40564820417409752083275449401377
  | 8 => 41872085097714522032851512230913
  | 9 => 1307304577219154556397971047424
  | 10 => 38685626228830317382206465
  | 11 => 1307265891592925727180102599680
  | 12 => 1307304577219154557497483722785
  | 13 => 1267650600228229436715435066368
  | 14 => 1267651810335793559482842252289
  | 15 => 1307304577219154557497482674208
  | 16 => 1307265890412334107526768361504
  | 17 => 39653976990925119682536014848
  | 18 => 1307304576038562936744637924384
  | 19 => 1307264720446039137656446648321
  | 20 => 1099511660577
  | 21 => 39894553201330202713522208
  | _ => 0

def R06p04_digit (i j : Fin 22) : ℕ := packedDigit 1 (R06p04_lowColumnCode j) i.val

private theorem R06p04_bound_00 : ∀ j : Fin 22,R06p04_digit 0 j<2 := by decide +kernel

private theorem R06p04_bound_01 : ∀ j : Fin 22,R06p04_digit 1 j<2 := by decide +kernel

private theorem R06p04_bound_02 : ∀ j : Fin 22,R06p04_digit 2 j<2 := by decide +kernel

private theorem R06p04_bound_03 : ∀ j : Fin 22,R06p04_digit 3 j<2 := by decide +kernel

private theorem R06p04_bound_04 : ∀ j : Fin 22,R06p04_digit 4 j<2 := by decide +kernel

private theorem R06p04_bound_05 : ∀ j : Fin 22,R06p04_digit 5 j<2 := by decide +kernel

private theorem R06p04_bound_06 : ∀ j : Fin 22,R06p04_digit 6 j<2 := by decide +kernel

private theorem R06p04_bound_07 : ∀ j : Fin 22,R06p04_digit 7 j<2 := by decide +kernel

private theorem R06p04_bound_08 : ∀ j : Fin 22,R06p04_digit 8 j<2 := by decide +kernel

private theorem R06p04_bound_09 : ∀ j : Fin 22,R06p04_digit 9 j<2 := by decide +kernel

private theorem R06p04_bound_10 : ∀ j : Fin 22,R06p04_digit 10 j<2 := by decide +kernel

private theorem R06p04_bound_11 : ∀ j : Fin 22,R06p04_digit 11 j<2 := by decide +kernel

private theorem R06p04_bound_12 : ∀ j : Fin 22,R06p04_digit 12 j<2 := by decide +kernel

private theorem R06p04_bound_13 : ∀ j : Fin 22,R06p04_digit 13 j<2 := by decide +kernel

private theorem R06p04_bound_14 : ∀ j : Fin 22,R06p04_digit 14 j<2 := by decide +kernel

private theorem R06p04_bound_15 : ∀ j : Fin 22,R06p04_digit 15 j<2 := by decide +kernel

private theorem R06p04_bound_16 : ∀ j : Fin 22,R06p04_digit 16 j<2 := by decide +kernel

private theorem R06p04_bound_17 : ∀ j : Fin 22,R06p04_digit 17 j<2 := by decide +kernel

private theorem R06p04_bound_18 : ∀ j : Fin 22,R06p04_digit 18 j<2 := by decide +kernel

private theorem R06p04_bound_19 : ∀ j : Fin 22,R06p04_digit 19 j<2 := by decide +kernel

private theorem R06p04_bound_20 : ∀ j : Fin 22,R06p04_digit 20 j<2 := by decide +kernel

private theorem R06p04_bound_21 : ∀ j : Fin 22,R06p04_digit 21 j<2 := by decide +kernel

theorem R06p04_bound : ∀ i j : Fin 22,R06p04_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R06p04_bound_00 j
  · exact R06p04_bound_01 j
  · exact R06p04_bound_02 j
  · exact R06p04_bound_03 j
  · exact R06p04_bound_04 j
  · exact R06p04_bound_05 j
  · exact R06p04_bound_06 j
  · exact R06p04_bound_07 j
  · exact R06p04_bound_08 j
  · exact R06p04_bound_09 j
  · exact R06p04_bound_10 j
  · exact R06p04_bound_11 j
  · exact R06p04_bound_12 j
  · exact R06p04_bound_13 j
  · exact R06p04_bound_14 j
  · exact R06p04_bound_15 j
  · exact R06p04_bound_16 j
  · exact R06p04_bound_17 j
  · exact R06p04_bound_18 j
  · exact R06p04_bound_19 j
  · exact R06p04_bound_20 j
  · exact R06p04_bound_21 j

private theorem R06p04_row_00 : pack 32 (R06p04_digit 0)=R06p04_rowCode 0 := by decide +kernel

private theorem R06p04_row_01 : pack 32 (R06p04_digit 1)=R06p04_rowCode 1 := by decide +kernel

private theorem R06p04_row_02 : pack 32 (R06p04_digit 2)=R06p04_rowCode 2 := by decide +kernel

private theorem R06p04_row_03 : pack 32 (R06p04_digit 3)=R06p04_rowCode 3 := by decide +kernel

private theorem R06p04_row_04 : pack 32 (R06p04_digit 4)=R06p04_rowCode 4 := by decide +kernel

private theorem R06p04_row_05 : pack 32 (R06p04_digit 5)=R06p04_rowCode 5 := by decide +kernel

private theorem R06p04_row_06 : pack 32 (R06p04_digit 6)=R06p04_rowCode 6 := by decide +kernel

private theorem R06p04_row_07 : pack 32 (R06p04_digit 7)=R06p04_rowCode 7 := by decide +kernel

private theorem R06p04_row_08 : pack 32 (R06p04_digit 8)=R06p04_rowCode 8 := by decide +kernel

private theorem R06p04_row_09 : pack 32 (R06p04_digit 9)=R06p04_rowCode 9 := by decide +kernel

private theorem R06p04_row_10 : pack 32 (R06p04_digit 10)=R06p04_rowCode 10 := by decide +kernel

private theorem R06p04_row_11 : pack 32 (R06p04_digit 11)=R06p04_rowCode 11 := by decide +kernel

private theorem R06p04_row_12 : pack 32 (R06p04_digit 12)=R06p04_rowCode 12 := by decide +kernel

private theorem R06p04_row_13 : pack 32 (R06p04_digit 13)=R06p04_rowCode 13 := by decide +kernel

private theorem R06p04_row_14 : pack 32 (R06p04_digit 14)=R06p04_rowCode 14 := by decide +kernel

private theorem R06p04_row_15 : pack 32 (R06p04_digit 15)=R06p04_rowCode 15 := by decide +kernel

private theorem R06p04_row_16 : pack 32 (R06p04_digit 16)=R06p04_rowCode 16 := by decide +kernel

private theorem R06p04_row_17 : pack 32 (R06p04_digit 17)=R06p04_rowCode 17 := by decide +kernel

private theorem R06p04_row_18 : pack 32 (R06p04_digit 18)=R06p04_rowCode 18 := by decide +kernel

private theorem R06p04_row_19 : pack 32 (R06p04_digit 19)=R06p04_rowCode 19 := by decide +kernel

private theorem R06p04_row_20 : pack 32 (R06p04_digit 20)=R06p04_rowCode 20 := by decide +kernel

private theorem R06p04_row_21 : pack 32 (R06p04_digit 21)=R06p04_rowCode 21 := by decide +kernel

theorem R06p04_row_binding : ∀ i : Fin 22,pack 32 (R06p04_digit i)=R06p04_rowCode i := by
  intro i
  fin_cases i
  · exact R06p04_row_00
  · exact R06p04_row_01
  · exact R06p04_row_02
  · exact R06p04_row_03
  · exact R06p04_row_04
  · exact R06p04_row_05
  · exact R06p04_row_06
  · exact R06p04_row_07
  · exact R06p04_row_08
  · exact R06p04_row_09
  · exact R06p04_row_10
  · exact R06p04_row_11
  · exact R06p04_row_12
  · exact R06p04_row_13
  · exact R06p04_row_14
  · exact R06p04_row_15
  · exact R06p04_row_16
  · exact R06p04_row_17
  · exact R06p04_row_18
  · exact R06p04_row_19
  · exact R06p04_row_20
  · exact R06p04_row_21

private theorem R06p04_column_00 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 0)=R06p04_columnCode 0 := by decide +kernel

private theorem R06p04_column_01 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 1)=R06p04_columnCode 1 := by decide +kernel

private theorem R06p04_column_02 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 2)=R06p04_columnCode 2 := by decide +kernel

private theorem R06p04_column_03 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 3)=R06p04_columnCode 3 := by decide +kernel

private theorem R06p04_column_04 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 4)=R06p04_columnCode 4 := by decide +kernel

private theorem R06p04_column_05 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 5)=R06p04_columnCode 5 := by decide +kernel

private theorem R06p04_column_06 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 6)=R06p04_columnCode 6 := by decide +kernel

private theorem R06p04_column_07 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 7)=R06p04_columnCode 7 := by decide +kernel

private theorem R06p04_column_08 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 8)=R06p04_columnCode 8 := by decide +kernel

private theorem R06p04_column_09 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 9)=R06p04_columnCode 9 := by decide +kernel

private theorem R06p04_column_10 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 10)=R06p04_columnCode 10 := by decide +kernel

private theorem R06p04_column_11 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 11)=R06p04_columnCode 11 := by decide +kernel

private theorem R06p04_column_12 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 12)=R06p04_columnCode 12 := by decide +kernel

private theorem R06p04_column_13 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 13)=R06p04_columnCode 13 := by decide +kernel

private theorem R06p04_column_14 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 14)=R06p04_columnCode 14 := by decide +kernel

private theorem R06p04_column_15 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 15)=R06p04_columnCode 15 := by decide +kernel

private theorem R06p04_column_16 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 16)=R06p04_columnCode 16 := by decide +kernel

private theorem R06p04_column_17 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 17)=R06p04_columnCode 17 := by decide +kernel

private theorem R06p04_column_18 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 18)=R06p04_columnCode 18 := by decide +kernel

private theorem R06p04_column_19 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 19)=R06p04_columnCode 19 := by decide +kernel

private theorem R06p04_column_20 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 20)=R06p04_columnCode 20 := by decide +kernel

private theorem R06p04_column_21 : reversePack 32 (fun j : Fin 22 => R06p04_digit j 21)=R06p04_columnCode 21 := by decide +kernel

theorem R06p04_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R06p04_digit j i)=R06p04_columnCode i := by
  intro i
  fin_cases i
  · exact R06p04_column_00
  · exact R06p04_column_01
  · exact R06p04_column_02
  · exact R06p04_column_03
  · exact R06p04_column_04
  · exact R06p04_column_05
  · exact R06p04_column_06
  · exact R06p04_column_07
  · exact R06p04_column_08
  · exact R06p04_column_09
  · exact R06p04_column_10
  · exact R06p04_column_11
  · exact R06p04_column_12
  · exact R06p04_column_13
  · exact R06p04_column_14
  · exact R06p04_column_15
  · exact R06p04_column_16
  · exact R06p04_column_17
  · exact R06p04_column_18
  · exact R06p04_column_19
  · exact R06p04_column_20
  · exact R06p04_column_21

def R06p04_data : PackedData 22 2 32 where
  raw := R06p04_digit
  digit_lt := R06p04_bound
  rowCode := R06p04_rowCode
  columnCode := R06p04_columnCode
  row_binding := R06p04_row_binding
  column_binding := R06p04_column_binding

def R06p05_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2394769
  | 1 => 1067422
  | 2 => 1374640
  | 3 => 3455682
  | 4 => 3950707
  | 5 => 3038787
  | 6 => 2797682
  | 7 => 2859730
  | 8 => 2935488
  | 9 => 182339
  | 10 => 2017458
  | 11 => 2273313
  | 12 => 2923202
  | 13 => 1196626
  | 14 => 12960
  | 15 => 1489602
  | 16 => 1231408
  | 17 => 3418688
  | 18 => 1106514
  | 19 => 3207414
  | 20 => 2151120
  | 21 => 3416064
  | _ => 0

def R06p05_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 36063981425655809
  | 1 => 40852059113396982800605806624
  | 2 => 39614081257132168796771975200
  | 3 => 32
  | 4 => 1308503830487361179280309486625
  | 5 => 39615291363580558841358582784
  | 6 => 1308541344967852927630504394752
  | 7 => 1307264720446039102506433283105
  | 8 => 1056
  | 9 => 1268928473817131958994871549953
  | 10 => 33554432
  | 11 => 39932332133229408359056417
  | 12 => 1307264720446074004270781334528
  | 13 => 40605709953185545577606789760000
  | 14 => 1308503830487361215528793277472
  | 15 => 1308503868230588540675560604673
  | 16 => 34359738368
  | 17 => 1246741682155650520449024
  | 18 => 40564857930709654427489314833409
  | 19 => 1154048539493400576
  | 20 => 40605711160967632156733427713056
  | 21 => 41872122574416119037758173904897
  | _ => 0

def R06p05_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40564857894111314184151091937281
  | 1 => 1308541308368360853501061890080
  | 2 => 39895769533553846819782688
  | 3 => 1267650639188906968860747399201
  | 4 => 41832509739862550521045399405601
  | 5 => 41832469845311692223768633050113
  | 6 => 1267690532559208583501588726785
  | 7 => 1267689324815133475910093636609
  | 8 => 38960677531114520216577
  | 9 => 41832469845310503238283708858368
  | 10 => 1267690495960869430912221217824
  | 11 => 40564820416229160498808635785217
  | 12 => 1267650639188906967761235772417
  | 13 => 1267689323634541854126423146528
  | 14 => 1210107564193135076573184
  | 15 => 1267650639188906968860748447776
  | 16 => 39894553201330202713522208
  | 17 => 37780085911461187059745
  | 18 => 1267689323634541855227007467552
  | 19 => 1307304614996932373050130694177
  | 20 => 38724586904108532576026625
  | 21 => 1099511660577
  | _ => 0

def R06p05_digit (i j : Fin 22) : ℕ := packedDigit 1 (R06p05_lowColumnCode j) i.val

private theorem R06p05_bound_00 : ∀ j : Fin 22,R06p05_digit 0 j<2 := by decide +kernel

private theorem R06p05_bound_01 : ∀ j : Fin 22,R06p05_digit 1 j<2 := by decide +kernel

private theorem R06p05_bound_02 : ∀ j : Fin 22,R06p05_digit 2 j<2 := by decide +kernel

private theorem R06p05_bound_03 : ∀ j : Fin 22,R06p05_digit 3 j<2 := by decide +kernel

private theorem R06p05_bound_04 : ∀ j : Fin 22,R06p05_digit 4 j<2 := by decide +kernel

private theorem R06p05_bound_05 : ∀ j : Fin 22,R06p05_digit 5 j<2 := by decide +kernel

private theorem R06p05_bound_06 : ∀ j : Fin 22,R06p05_digit 6 j<2 := by decide +kernel

private theorem R06p05_bound_07 : ∀ j : Fin 22,R06p05_digit 7 j<2 := by decide +kernel

private theorem R06p05_bound_08 : ∀ j : Fin 22,R06p05_digit 8 j<2 := by decide +kernel

private theorem R06p05_bound_09 : ∀ j : Fin 22,R06p05_digit 9 j<2 := by decide +kernel

private theorem R06p05_bound_10 : ∀ j : Fin 22,R06p05_digit 10 j<2 := by decide +kernel

private theorem R06p05_bound_11 : ∀ j : Fin 22,R06p05_digit 11 j<2 := by decide +kernel

private theorem R06p05_bound_12 : ∀ j : Fin 22,R06p05_digit 12 j<2 := by decide +kernel

private theorem R06p05_bound_13 : ∀ j : Fin 22,R06p05_digit 13 j<2 := by decide +kernel

private theorem R06p05_bound_14 : ∀ j : Fin 22,R06p05_digit 14 j<2 := by decide +kernel

private theorem R06p05_bound_15 : ∀ j : Fin 22,R06p05_digit 15 j<2 := by decide +kernel

private theorem R06p05_bound_16 : ∀ j : Fin 22,R06p05_digit 16 j<2 := by decide +kernel

private theorem R06p05_bound_17 : ∀ j : Fin 22,R06p05_digit 17 j<2 := by decide +kernel

private theorem R06p05_bound_18 : ∀ j : Fin 22,R06p05_digit 18 j<2 := by decide +kernel

private theorem R06p05_bound_19 : ∀ j : Fin 22,R06p05_digit 19 j<2 := by decide +kernel

private theorem R06p05_bound_20 : ∀ j : Fin 22,R06p05_digit 20 j<2 := by decide +kernel

private theorem R06p05_bound_21 : ∀ j : Fin 22,R06p05_digit 21 j<2 := by decide +kernel

theorem R06p05_bound : ∀ i j : Fin 22,R06p05_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R06p05_bound_00 j
  · exact R06p05_bound_01 j
  · exact R06p05_bound_02 j
  · exact R06p05_bound_03 j
  · exact R06p05_bound_04 j
  · exact R06p05_bound_05 j
  · exact R06p05_bound_06 j
  · exact R06p05_bound_07 j
  · exact R06p05_bound_08 j
  · exact R06p05_bound_09 j
  · exact R06p05_bound_10 j
  · exact R06p05_bound_11 j
  · exact R06p05_bound_12 j
  · exact R06p05_bound_13 j
  · exact R06p05_bound_14 j
  · exact R06p05_bound_15 j
  · exact R06p05_bound_16 j
  · exact R06p05_bound_17 j
  · exact R06p05_bound_18 j
  · exact R06p05_bound_19 j
  · exact R06p05_bound_20 j
  · exact R06p05_bound_21 j

private theorem R06p05_row_00 : pack 32 (R06p05_digit 0)=R06p05_rowCode 0 := by decide +kernel

private theorem R06p05_row_01 : pack 32 (R06p05_digit 1)=R06p05_rowCode 1 := by decide +kernel

private theorem R06p05_row_02 : pack 32 (R06p05_digit 2)=R06p05_rowCode 2 := by decide +kernel

private theorem R06p05_row_03 : pack 32 (R06p05_digit 3)=R06p05_rowCode 3 := by decide +kernel

private theorem R06p05_row_04 : pack 32 (R06p05_digit 4)=R06p05_rowCode 4 := by decide +kernel

private theorem R06p05_row_05 : pack 32 (R06p05_digit 5)=R06p05_rowCode 5 := by decide +kernel

private theorem R06p05_row_06 : pack 32 (R06p05_digit 6)=R06p05_rowCode 6 := by decide +kernel

private theorem R06p05_row_07 : pack 32 (R06p05_digit 7)=R06p05_rowCode 7 := by decide +kernel

private theorem R06p05_row_08 : pack 32 (R06p05_digit 8)=R06p05_rowCode 8 := by decide +kernel

private theorem R06p05_row_09 : pack 32 (R06p05_digit 9)=R06p05_rowCode 9 := by decide +kernel

private theorem R06p05_row_10 : pack 32 (R06p05_digit 10)=R06p05_rowCode 10 := by decide +kernel

private theorem R06p05_row_11 : pack 32 (R06p05_digit 11)=R06p05_rowCode 11 := by decide +kernel

private theorem R06p05_row_12 : pack 32 (R06p05_digit 12)=R06p05_rowCode 12 := by decide +kernel

private theorem R06p05_row_13 : pack 32 (R06p05_digit 13)=R06p05_rowCode 13 := by decide +kernel

private theorem R06p05_row_14 : pack 32 (R06p05_digit 14)=R06p05_rowCode 14 := by decide +kernel

private theorem R06p05_row_15 : pack 32 (R06p05_digit 15)=R06p05_rowCode 15 := by decide +kernel

private theorem R06p05_row_16 : pack 32 (R06p05_digit 16)=R06p05_rowCode 16 := by decide +kernel

private theorem R06p05_row_17 : pack 32 (R06p05_digit 17)=R06p05_rowCode 17 := by decide +kernel

private theorem R06p05_row_18 : pack 32 (R06p05_digit 18)=R06p05_rowCode 18 := by decide +kernel

private theorem R06p05_row_19 : pack 32 (R06p05_digit 19)=R06p05_rowCode 19 := by decide +kernel

private theorem R06p05_row_20 : pack 32 (R06p05_digit 20)=R06p05_rowCode 20 := by decide +kernel

private theorem R06p05_row_21 : pack 32 (R06p05_digit 21)=R06p05_rowCode 21 := by decide +kernel

theorem R06p05_row_binding : ∀ i : Fin 22,pack 32 (R06p05_digit i)=R06p05_rowCode i := by
  intro i
  fin_cases i
  · exact R06p05_row_00
  · exact R06p05_row_01
  · exact R06p05_row_02
  · exact R06p05_row_03
  · exact R06p05_row_04
  · exact R06p05_row_05
  · exact R06p05_row_06
  · exact R06p05_row_07
  · exact R06p05_row_08
  · exact R06p05_row_09
  · exact R06p05_row_10
  · exact R06p05_row_11
  · exact R06p05_row_12
  · exact R06p05_row_13
  · exact R06p05_row_14
  · exact R06p05_row_15
  · exact R06p05_row_16
  · exact R06p05_row_17
  · exact R06p05_row_18
  · exact R06p05_row_19
  · exact R06p05_row_20
  · exact R06p05_row_21

private theorem R06p05_column_00 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 0)=R06p05_columnCode 0 := by decide +kernel

private theorem R06p05_column_01 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 1)=R06p05_columnCode 1 := by decide +kernel

private theorem R06p05_column_02 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 2)=R06p05_columnCode 2 := by decide +kernel

private theorem R06p05_column_03 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 3)=R06p05_columnCode 3 := by decide +kernel

private theorem R06p05_column_04 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 4)=R06p05_columnCode 4 := by decide +kernel

private theorem R06p05_column_05 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 5)=R06p05_columnCode 5 := by decide +kernel

private theorem R06p05_column_06 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 6)=R06p05_columnCode 6 := by decide +kernel

private theorem R06p05_column_07 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 7)=R06p05_columnCode 7 := by decide +kernel

private theorem R06p05_column_08 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 8)=R06p05_columnCode 8 := by decide +kernel

private theorem R06p05_column_09 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 9)=R06p05_columnCode 9 := by decide +kernel

private theorem R06p05_column_10 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 10)=R06p05_columnCode 10 := by decide +kernel

private theorem R06p05_column_11 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 11)=R06p05_columnCode 11 := by decide +kernel

private theorem R06p05_column_12 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 12)=R06p05_columnCode 12 := by decide +kernel

private theorem R06p05_column_13 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 13)=R06p05_columnCode 13 := by decide +kernel

private theorem R06p05_column_14 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 14)=R06p05_columnCode 14 := by decide +kernel

private theorem R06p05_column_15 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 15)=R06p05_columnCode 15 := by decide +kernel

private theorem R06p05_column_16 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 16)=R06p05_columnCode 16 := by decide +kernel

private theorem R06p05_column_17 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 17)=R06p05_columnCode 17 := by decide +kernel

private theorem R06p05_column_18 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 18)=R06p05_columnCode 18 := by decide +kernel

private theorem R06p05_column_19 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 19)=R06p05_columnCode 19 := by decide +kernel

private theorem R06p05_column_20 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 20)=R06p05_columnCode 20 := by decide +kernel

private theorem R06p05_column_21 : reversePack 32 (fun j : Fin 22 => R06p05_digit j 21)=R06p05_columnCode 21 := by decide +kernel

theorem R06p05_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R06p05_digit j i)=R06p05_columnCode i := by
  intro i
  fin_cases i
  · exact R06p05_column_00
  · exact R06p05_column_01
  · exact R06p05_column_02
  · exact R06p05_column_03
  · exact R06p05_column_04
  · exact R06p05_column_05
  · exact R06p05_column_06
  · exact R06p05_column_07
  · exact R06p05_column_08
  · exact R06p05_column_09
  · exact R06p05_column_10
  · exact R06p05_column_11
  · exact R06p05_column_12
  · exact R06p05_column_13
  · exact R06p05_column_14
  · exact R06p05_column_15
  · exact R06p05_column_16
  · exact R06p05_column_17
  · exact R06p05_column_18
  · exact R06p05_column_19
  · exact R06p05_column_20
  · exact R06p05_column_21

def R06p05_data : PackedData 22 2 32 where
  raw := R06p05_digit
  digit_lt := R06p05_bound
  rowCode := R06p05_rowCode
  columnCode := R06p05_columnCode
  row_binding := R06p05_row_binding
  column_binding := R06p05_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches03

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches04
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R06p06_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2528125
  | 1 => 1200242
  | 2 => 1337362
  | 3 => 3418976
  | 4 => 2867953
  | 5 => 4048963
  | 6 => 4012784
  | 7 => 2859730
  | 8 => 4152512
  | 9 => 182339
  | 10 => 2017458
  | 11 => 2273313
  | 12 => 2923202
  | 13 => 1497778
  | 14 => 12960
  | 15 => 1325284
  | 16 => 1462992
  | 17 => 3418688
  | 18 => 1106514
  | 19 => 3306192
  | 20 => 2151120
  | 21 => 3416064
  | _ => 0

def R06p06_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 36063981425655809
  | 1 => 1237940077332951045597299744
  | 2 => 37778931862957161709569
  | 3 => 1
  | 4 => 1308503830487361179280309486625
  | 5 => 38996454126519992746017
  | 6 => 1308542553856779054112259997729
  | 7 => 1307265929408752205284101849088
  | 8 => 32769
  | 9 => 1308542517295332263736011423745
  | 10 => 1099511627776
  | 11 => 38723443207102927676146688
  | 12 => 1307265929408787108146853183521
  | 13 => 40605709953185545577606789760000
  | 14 => 1308503830487361215528793277472
  | 15 => 1268888540305598381339320516609
  | 16 => 1134979710976
  | 17 => 39615290219882462588536094753
  | 18 => 40564859139672367530266981336065
  | 19 => 1154048539493400576
  | 20 => 40605711160967632157834045588512
  | 21 => 41872122574416119037758173904897
  | _ => 0

def R06p06_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40605711160968783987523573547009
  | 1 => 1267690532559208582435363094560
  | 2 => 1267689285854458196664072044576
  | 3 => 1246742799014237780869153
  | 4 => 40564859140816064535871915820033
  | 5 => 41832469845310503238283741398049
  | 6 => 39933512724850125769311265
  | 7 => 1267689324815133475910093636609
  | 8 => 38959560673590265283617
  | 9 => 41832469845310503238283708858368
  | 10 => 1267690495960869430912221217824
  | 11 => 40564820416229160498808635785217
  | 12 => 1267650639188906967761235772417
  | 13 => 1267690495962022387601200152608
  | 14 => 1210107564193135076573184
  | 15 => 39615329142476429284310286368
  | 16 => 38724586904108531503366176
  | 17 => 37780085911461187059745
  | 18 => 1267689323634541855227007467552
  | 19 => 38724586904109631014961185
  | 20 => 38724586904108532576026625
  | 21 => 1099511660577
  | _ => 0

def R06p06_digit (i j : Fin 22) : ℕ := packedDigit 1 (R06p06_lowColumnCode j) i.val

private theorem R06p06_bound_00 : ∀ j : Fin 22,R06p06_digit 0 j<2 := by decide +kernel

private theorem R06p06_bound_01 : ∀ j : Fin 22,R06p06_digit 1 j<2 := by decide +kernel

private theorem R06p06_bound_02 : ∀ j : Fin 22,R06p06_digit 2 j<2 := by decide +kernel

private theorem R06p06_bound_03 : ∀ j : Fin 22,R06p06_digit 3 j<2 := by decide +kernel

private theorem R06p06_bound_04 : ∀ j : Fin 22,R06p06_digit 4 j<2 := by decide +kernel

private theorem R06p06_bound_05 : ∀ j : Fin 22,R06p06_digit 5 j<2 := by decide +kernel

private theorem R06p06_bound_06 : ∀ j : Fin 22,R06p06_digit 6 j<2 := by decide +kernel

private theorem R06p06_bound_07 : ∀ j : Fin 22,R06p06_digit 7 j<2 := by decide +kernel

private theorem R06p06_bound_08 : ∀ j : Fin 22,R06p06_digit 8 j<2 := by decide +kernel

private theorem R06p06_bound_09 : ∀ j : Fin 22,R06p06_digit 9 j<2 := by decide +kernel

private theorem R06p06_bound_10 : ∀ j : Fin 22,R06p06_digit 10 j<2 := by decide +kernel

private theorem R06p06_bound_11 : ∀ j : Fin 22,R06p06_digit 11 j<2 := by decide +kernel

private theorem R06p06_bound_12 : ∀ j : Fin 22,R06p06_digit 12 j<2 := by decide +kernel

private theorem R06p06_bound_13 : ∀ j : Fin 22,R06p06_digit 13 j<2 := by decide +kernel

private theorem R06p06_bound_14 : ∀ j : Fin 22,R06p06_digit 14 j<2 := by decide +kernel

private theorem R06p06_bound_15 : ∀ j : Fin 22,R06p06_digit 15 j<2 := by decide +kernel

private theorem R06p06_bound_16 : ∀ j : Fin 22,R06p06_digit 16 j<2 := by decide +kernel

private theorem R06p06_bound_17 : ∀ j : Fin 22,R06p06_digit 17 j<2 := by decide +kernel

private theorem R06p06_bound_18 : ∀ j : Fin 22,R06p06_digit 18 j<2 := by decide +kernel

private theorem R06p06_bound_19 : ∀ j : Fin 22,R06p06_digit 19 j<2 := by decide +kernel

private theorem R06p06_bound_20 : ∀ j : Fin 22,R06p06_digit 20 j<2 := by decide +kernel

private theorem R06p06_bound_21 : ∀ j : Fin 22,R06p06_digit 21 j<2 := by decide +kernel

theorem R06p06_bound : ∀ i j : Fin 22,R06p06_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R06p06_bound_00 j
  · exact R06p06_bound_01 j
  · exact R06p06_bound_02 j
  · exact R06p06_bound_03 j
  · exact R06p06_bound_04 j
  · exact R06p06_bound_05 j
  · exact R06p06_bound_06 j
  · exact R06p06_bound_07 j
  · exact R06p06_bound_08 j
  · exact R06p06_bound_09 j
  · exact R06p06_bound_10 j
  · exact R06p06_bound_11 j
  · exact R06p06_bound_12 j
  · exact R06p06_bound_13 j
  · exact R06p06_bound_14 j
  · exact R06p06_bound_15 j
  · exact R06p06_bound_16 j
  · exact R06p06_bound_17 j
  · exact R06p06_bound_18 j
  · exact R06p06_bound_19 j
  · exact R06p06_bound_20 j
  · exact R06p06_bound_21 j

private theorem R06p06_row_00 : pack 32 (R06p06_digit 0)=R06p06_rowCode 0 := by decide +kernel

private theorem R06p06_row_01 : pack 32 (R06p06_digit 1)=R06p06_rowCode 1 := by decide +kernel

private theorem R06p06_row_02 : pack 32 (R06p06_digit 2)=R06p06_rowCode 2 := by decide +kernel

private theorem R06p06_row_03 : pack 32 (R06p06_digit 3)=R06p06_rowCode 3 := by decide +kernel

private theorem R06p06_row_04 : pack 32 (R06p06_digit 4)=R06p06_rowCode 4 := by decide +kernel

private theorem R06p06_row_05 : pack 32 (R06p06_digit 5)=R06p06_rowCode 5 := by decide +kernel

private theorem R06p06_row_06 : pack 32 (R06p06_digit 6)=R06p06_rowCode 6 := by decide +kernel

private theorem R06p06_row_07 : pack 32 (R06p06_digit 7)=R06p06_rowCode 7 := by decide +kernel

private theorem R06p06_row_08 : pack 32 (R06p06_digit 8)=R06p06_rowCode 8 := by decide +kernel

private theorem R06p06_row_09 : pack 32 (R06p06_digit 9)=R06p06_rowCode 9 := by decide +kernel

private theorem R06p06_row_10 : pack 32 (R06p06_digit 10)=R06p06_rowCode 10 := by decide +kernel

private theorem R06p06_row_11 : pack 32 (R06p06_digit 11)=R06p06_rowCode 11 := by decide +kernel

private theorem R06p06_row_12 : pack 32 (R06p06_digit 12)=R06p06_rowCode 12 := by decide +kernel

private theorem R06p06_row_13 : pack 32 (R06p06_digit 13)=R06p06_rowCode 13 := by decide +kernel

private theorem R06p06_row_14 : pack 32 (R06p06_digit 14)=R06p06_rowCode 14 := by decide +kernel

private theorem R06p06_row_15 : pack 32 (R06p06_digit 15)=R06p06_rowCode 15 := by decide +kernel

private theorem R06p06_row_16 : pack 32 (R06p06_digit 16)=R06p06_rowCode 16 := by decide +kernel

private theorem R06p06_row_17 : pack 32 (R06p06_digit 17)=R06p06_rowCode 17 := by decide +kernel

private theorem R06p06_row_18 : pack 32 (R06p06_digit 18)=R06p06_rowCode 18 := by decide +kernel

private theorem R06p06_row_19 : pack 32 (R06p06_digit 19)=R06p06_rowCode 19 := by decide +kernel

private theorem R06p06_row_20 : pack 32 (R06p06_digit 20)=R06p06_rowCode 20 := by decide +kernel

private theorem R06p06_row_21 : pack 32 (R06p06_digit 21)=R06p06_rowCode 21 := by decide +kernel

theorem R06p06_row_binding : ∀ i : Fin 22,pack 32 (R06p06_digit i)=R06p06_rowCode i := by
  intro i
  fin_cases i
  · exact R06p06_row_00
  · exact R06p06_row_01
  · exact R06p06_row_02
  · exact R06p06_row_03
  · exact R06p06_row_04
  · exact R06p06_row_05
  · exact R06p06_row_06
  · exact R06p06_row_07
  · exact R06p06_row_08
  · exact R06p06_row_09
  · exact R06p06_row_10
  · exact R06p06_row_11
  · exact R06p06_row_12
  · exact R06p06_row_13
  · exact R06p06_row_14
  · exact R06p06_row_15
  · exact R06p06_row_16
  · exact R06p06_row_17
  · exact R06p06_row_18
  · exact R06p06_row_19
  · exact R06p06_row_20
  · exact R06p06_row_21

private theorem R06p06_column_00 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 0)=R06p06_columnCode 0 := by decide +kernel

private theorem R06p06_column_01 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 1)=R06p06_columnCode 1 := by decide +kernel

private theorem R06p06_column_02 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 2)=R06p06_columnCode 2 := by decide +kernel

private theorem R06p06_column_03 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 3)=R06p06_columnCode 3 := by decide +kernel

private theorem R06p06_column_04 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 4)=R06p06_columnCode 4 := by decide +kernel

private theorem R06p06_column_05 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 5)=R06p06_columnCode 5 := by decide +kernel

private theorem R06p06_column_06 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 6)=R06p06_columnCode 6 := by decide +kernel

private theorem R06p06_column_07 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 7)=R06p06_columnCode 7 := by decide +kernel

private theorem R06p06_column_08 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 8)=R06p06_columnCode 8 := by decide +kernel

private theorem R06p06_column_09 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 9)=R06p06_columnCode 9 := by decide +kernel

private theorem R06p06_column_10 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 10)=R06p06_columnCode 10 := by decide +kernel

private theorem R06p06_column_11 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 11)=R06p06_columnCode 11 := by decide +kernel

private theorem R06p06_column_12 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 12)=R06p06_columnCode 12 := by decide +kernel

private theorem R06p06_column_13 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 13)=R06p06_columnCode 13 := by decide +kernel

private theorem R06p06_column_14 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 14)=R06p06_columnCode 14 := by decide +kernel

private theorem R06p06_column_15 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 15)=R06p06_columnCode 15 := by decide +kernel

private theorem R06p06_column_16 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 16)=R06p06_columnCode 16 := by decide +kernel

private theorem R06p06_column_17 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 17)=R06p06_columnCode 17 := by decide +kernel

private theorem R06p06_column_18 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 18)=R06p06_columnCode 18 := by decide +kernel

private theorem R06p06_column_19 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 19)=R06p06_columnCode 19 := by decide +kernel

private theorem R06p06_column_20 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 20)=R06p06_columnCode 20 := by decide +kernel

private theorem R06p06_column_21 : reversePack 32 (fun j : Fin 22 => R06p06_digit j 21)=R06p06_columnCode 21 := by decide +kernel

theorem R06p06_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R06p06_digit j i)=R06p06_columnCode i := by
  intro i
  fin_cases i
  · exact R06p06_column_00
  · exact R06p06_column_01
  · exact R06p06_column_02
  · exact R06p06_column_03
  · exact R06p06_column_04
  · exact R06p06_column_05
  · exact R06p06_column_06
  · exact R06p06_column_07
  · exact R06p06_column_08
  · exact R06p06_column_09
  · exact R06p06_column_10
  · exact R06p06_column_11
  · exact R06p06_column_12
  · exact R06p06_column_13
  · exact R06p06_column_14
  · exact R06p06_column_15
  · exact R06p06_column_16
  · exact R06p06_column_17
  · exact R06p06_column_18
  · exact R06p06_column_19
  · exact R06p06_column_20
  · exact R06p06_column_21

def R06p06_data : PackedData 22 2 32 where
  raw := R06p06_digit
  digit_lt := R06p06_bound
  rowCode := R06p06_rowCode
  columnCode := R06p06_columnCode
  row_binding := R06p06_row_binding
  column_binding := R06p06_column_binding

def R06p07_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2065106
  | 1 => 2519154
  | 2 => 2834909
  | 3 => 3580454
  | 4 => 3774480
  | 5 => 1487266
  | 6 => 415888
  | 7 => 406259
  | 8 => 1486978
  | 9 => 2052737
  | 10 => 4010160
  | 11 => 1810066
  | 12 => 2118273
  | 13 => 2928674
  | 14 => 422515
  | 15 => 917504
  | 16 => 3416064
  | 17 => 2400802
  | 18 => 2269730
  | 19 => 414416
  | 20 => 1048576
  | 21 => 2151120
  | _ => 0

def R06p07_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1181744577440749978624
  | 1 => 1276626883034187204244045857
  | 2 => 33792
  | 3 => 1024
  | 4 => 40604433289741101792141046187041
  | 5 => 1276626882999283207620296736
  | 6 => 40604433289741064637443045590049
  | 7 => 40604433288561663129212157953025
  | 8 => 33555456
  | 9 => 40605709915407766671337533243393
  | 10 => 36028797018963968
  | 11 => 36028798093754368
  | 12 => 40604433289779148238076989407264
  | 13 => 1277835808818898936306630688
  | 14 => 40604433289742217594098738529312
  | 15 => 40566095833005783414346976624641
  | 16 => 37189881298945025
  | 17 => 40852060255977097862613861409
  | 18 => 39654014805597585600787021857
  | 19 => 37815862540985879757825
  | 20 => 1267651809154086207106722070529
  | 21 => 40566097041932721046484100875296
  | _ => 0

def R06p07_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267689324815133474810582041632
  | 1 => 1267690532559208583534874755073
  | 2 => 40605709953222403036956150727681
  | 3 => 1307265890412334107527843184673
  | 4 => 38685626228829218976826401
  | 5 => 1267651810371534161275666858016
  | 6 => 38686806820449969641652224
  | 7 => 41832509741044293973617035739136
  | 8 => 1267650601408821058499073048608
  | 9 => 40564819208485085425335287186464
  | 10 => 39895732638939764093912097
  | 11 => 1267689287036238801734718194720
  | 12 => 40564819208485085425335252549633
  | 13 => 1267651809154049052410835403777
  | 14 => 41832509739863702352933984174080
  | 15 => 1082368
  | 16 => 1099511660577
  | 17 => 1267651809155201938731070160897
  | 18 => 1267651809155201938731071176705
  | 19 => 38724586904108531503366144
  | 20 => 32
  | 21 => 38724586904108532576026625
  | _ => 0

def R06p07_digit (i j : Fin 22) : ℕ := packedDigit 1 (R06p07_lowColumnCode j) i.val

private theorem R06p07_bound_00 : ∀ j : Fin 22,R06p07_digit 0 j<2 := by decide +kernel

private theorem R06p07_bound_01 : ∀ j : Fin 22,R06p07_digit 1 j<2 := by decide +kernel

private theorem R06p07_bound_02 : ∀ j : Fin 22,R06p07_digit 2 j<2 := by decide +kernel

private theorem R06p07_bound_03 : ∀ j : Fin 22,R06p07_digit 3 j<2 := by decide +kernel

private theorem R06p07_bound_04 : ∀ j : Fin 22,R06p07_digit 4 j<2 := by decide +kernel

private theorem R06p07_bound_05 : ∀ j : Fin 22,R06p07_digit 5 j<2 := by decide +kernel

private theorem R06p07_bound_06 : ∀ j : Fin 22,R06p07_digit 6 j<2 := by decide +kernel

private theorem R06p07_bound_07 : ∀ j : Fin 22,R06p07_digit 7 j<2 := by decide +kernel

private theorem R06p07_bound_08 : ∀ j : Fin 22,R06p07_digit 8 j<2 := by decide +kernel

private theorem R06p07_bound_09 : ∀ j : Fin 22,R06p07_digit 9 j<2 := by decide +kernel

private theorem R06p07_bound_10 : ∀ j : Fin 22,R06p07_digit 10 j<2 := by decide +kernel

private theorem R06p07_bound_11 : ∀ j : Fin 22,R06p07_digit 11 j<2 := by decide +kernel

private theorem R06p07_bound_12 : ∀ j : Fin 22,R06p07_digit 12 j<2 := by decide +kernel

private theorem R06p07_bound_13 : ∀ j : Fin 22,R06p07_digit 13 j<2 := by decide +kernel

private theorem R06p07_bound_14 : ∀ j : Fin 22,R06p07_digit 14 j<2 := by decide +kernel

private theorem R06p07_bound_15 : ∀ j : Fin 22,R06p07_digit 15 j<2 := by decide +kernel

private theorem R06p07_bound_16 : ∀ j : Fin 22,R06p07_digit 16 j<2 := by decide +kernel

private theorem R06p07_bound_17 : ∀ j : Fin 22,R06p07_digit 17 j<2 := by decide +kernel

private theorem R06p07_bound_18 : ∀ j : Fin 22,R06p07_digit 18 j<2 := by decide +kernel

private theorem R06p07_bound_19 : ∀ j : Fin 22,R06p07_digit 19 j<2 := by decide +kernel

private theorem R06p07_bound_20 : ∀ j : Fin 22,R06p07_digit 20 j<2 := by decide +kernel

private theorem R06p07_bound_21 : ∀ j : Fin 22,R06p07_digit 21 j<2 := by decide +kernel

theorem R06p07_bound : ∀ i j : Fin 22,R06p07_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R06p07_bound_00 j
  · exact R06p07_bound_01 j
  · exact R06p07_bound_02 j
  · exact R06p07_bound_03 j
  · exact R06p07_bound_04 j
  · exact R06p07_bound_05 j
  · exact R06p07_bound_06 j
  · exact R06p07_bound_07 j
  · exact R06p07_bound_08 j
  · exact R06p07_bound_09 j
  · exact R06p07_bound_10 j
  · exact R06p07_bound_11 j
  · exact R06p07_bound_12 j
  · exact R06p07_bound_13 j
  · exact R06p07_bound_14 j
  · exact R06p07_bound_15 j
  · exact R06p07_bound_16 j
  · exact R06p07_bound_17 j
  · exact R06p07_bound_18 j
  · exact R06p07_bound_19 j
  · exact R06p07_bound_20 j
  · exact R06p07_bound_21 j

private theorem R06p07_row_00 : pack 32 (R06p07_digit 0)=R06p07_rowCode 0 := by decide +kernel

private theorem R06p07_row_01 : pack 32 (R06p07_digit 1)=R06p07_rowCode 1 := by decide +kernel

private theorem R06p07_row_02 : pack 32 (R06p07_digit 2)=R06p07_rowCode 2 := by decide +kernel

private theorem R06p07_row_03 : pack 32 (R06p07_digit 3)=R06p07_rowCode 3 := by decide +kernel

private theorem R06p07_row_04 : pack 32 (R06p07_digit 4)=R06p07_rowCode 4 := by decide +kernel

private theorem R06p07_row_05 : pack 32 (R06p07_digit 5)=R06p07_rowCode 5 := by decide +kernel

private theorem R06p07_row_06 : pack 32 (R06p07_digit 6)=R06p07_rowCode 6 := by decide +kernel

private theorem R06p07_row_07 : pack 32 (R06p07_digit 7)=R06p07_rowCode 7 := by decide +kernel

private theorem R06p07_row_08 : pack 32 (R06p07_digit 8)=R06p07_rowCode 8 := by decide +kernel

private theorem R06p07_row_09 : pack 32 (R06p07_digit 9)=R06p07_rowCode 9 := by decide +kernel

private theorem R06p07_row_10 : pack 32 (R06p07_digit 10)=R06p07_rowCode 10 := by decide +kernel

private theorem R06p07_row_11 : pack 32 (R06p07_digit 11)=R06p07_rowCode 11 := by decide +kernel

private theorem R06p07_row_12 : pack 32 (R06p07_digit 12)=R06p07_rowCode 12 := by decide +kernel

private theorem R06p07_row_13 : pack 32 (R06p07_digit 13)=R06p07_rowCode 13 := by decide +kernel

private theorem R06p07_row_14 : pack 32 (R06p07_digit 14)=R06p07_rowCode 14 := by decide +kernel

private theorem R06p07_row_15 : pack 32 (R06p07_digit 15)=R06p07_rowCode 15 := by decide +kernel

private theorem R06p07_row_16 : pack 32 (R06p07_digit 16)=R06p07_rowCode 16 := by decide +kernel

private theorem R06p07_row_17 : pack 32 (R06p07_digit 17)=R06p07_rowCode 17 := by decide +kernel

private theorem R06p07_row_18 : pack 32 (R06p07_digit 18)=R06p07_rowCode 18 := by decide +kernel

private theorem R06p07_row_19 : pack 32 (R06p07_digit 19)=R06p07_rowCode 19 := by decide +kernel

private theorem R06p07_row_20 : pack 32 (R06p07_digit 20)=R06p07_rowCode 20 := by decide +kernel

private theorem R06p07_row_21 : pack 32 (R06p07_digit 21)=R06p07_rowCode 21 := by decide +kernel

theorem R06p07_row_binding : ∀ i : Fin 22,pack 32 (R06p07_digit i)=R06p07_rowCode i := by
  intro i
  fin_cases i
  · exact R06p07_row_00
  · exact R06p07_row_01
  · exact R06p07_row_02
  · exact R06p07_row_03
  · exact R06p07_row_04
  · exact R06p07_row_05
  · exact R06p07_row_06
  · exact R06p07_row_07
  · exact R06p07_row_08
  · exact R06p07_row_09
  · exact R06p07_row_10
  · exact R06p07_row_11
  · exact R06p07_row_12
  · exact R06p07_row_13
  · exact R06p07_row_14
  · exact R06p07_row_15
  · exact R06p07_row_16
  · exact R06p07_row_17
  · exact R06p07_row_18
  · exact R06p07_row_19
  · exact R06p07_row_20
  · exact R06p07_row_21

private theorem R06p07_column_00 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 0)=R06p07_columnCode 0 := by decide +kernel

private theorem R06p07_column_01 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 1)=R06p07_columnCode 1 := by decide +kernel

private theorem R06p07_column_02 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 2)=R06p07_columnCode 2 := by decide +kernel

private theorem R06p07_column_03 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 3)=R06p07_columnCode 3 := by decide +kernel

private theorem R06p07_column_04 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 4)=R06p07_columnCode 4 := by decide +kernel

private theorem R06p07_column_05 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 5)=R06p07_columnCode 5 := by decide +kernel

private theorem R06p07_column_06 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 6)=R06p07_columnCode 6 := by decide +kernel

private theorem R06p07_column_07 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 7)=R06p07_columnCode 7 := by decide +kernel

private theorem R06p07_column_08 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 8)=R06p07_columnCode 8 := by decide +kernel

private theorem R06p07_column_09 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 9)=R06p07_columnCode 9 := by decide +kernel

private theorem R06p07_column_10 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 10)=R06p07_columnCode 10 := by decide +kernel

private theorem R06p07_column_11 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 11)=R06p07_columnCode 11 := by decide +kernel

private theorem R06p07_column_12 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 12)=R06p07_columnCode 12 := by decide +kernel

private theorem R06p07_column_13 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 13)=R06p07_columnCode 13 := by decide +kernel

private theorem R06p07_column_14 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 14)=R06p07_columnCode 14 := by decide +kernel

private theorem R06p07_column_15 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 15)=R06p07_columnCode 15 := by decide +kernel

private theorem R06p07_column_16 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 16)=R06p07_columnCode 16 := by decide +kernel

private theorem R06p07_column_17 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 17)=R06p07_columnCode 17 := by decide +kernel

private theorem R06p07_column_18 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 18)=R06p07_columnCode 18 := by decide +kernel

private theorem R06p07_column_19 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 19)=R06p07_columnCode 19 := by decide +kernel

private theorem R06p07_column_20 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 20)=R06p07_columnCode 20 := by decide +kernel

private theorem R06p07_column_21 : reversePack 32 (fun j : Fin 22 => R06p07_digit j 21)=R06p07_columnCode 21 := by decide +kernel

theorem R06p07_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R06p07_digit j i)=R06p07_columnCode i := by
  intro i
  fin_cases i
  · exact R06p07_column_00
  · exact R06p07_column_01
  · exact R06p07_column_02
  · exact R06p07_column_03
  · exact R06p07_column_04
  · exact R06p07_column_05
  · exact R06p07_column_06
  · exact R06p07_column_07
  · exact R06p07_column_08
  · exact R06p07_column_09
  · exact R06p07_column_10
  · exact R06p07_column_11
  · exact R06p07_column_12
  · exact R06p07_column_13
  · exact R06p07_column_14
  · exact R06p07_column_15
  · exact R06p07_column_16
  · exact R06p07_column_17
  · exact R06p07_column_18
  · exact R06p07_column_19
  · exact R06p07_column_20
  · exact R06p07_column_21

def R06p07_data : PackedData 22 2 32 where
  raw := R06p07_digit
  digit_lt := R06p07_bound
  rowCode := R06p07_rowCode
  columnCode := R06p07_columnCode
  row_binding := R06p07_row_binding
  column_binding := R06p07_column_binding

def R06e02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2794064
  | 1 => 2310992
  | 2 => 1921929
  | 3 => 1093758
  | 4 => 979971
  | 5 => 3449090
  | 6 => 267395
  | 7 => 196947
  | 8 => 3448866
  | 9 => 307330
  | 10 => 392128
  | 11 => 566337
  | 12 => 4226
  | 13 => 3539281
  | 14 => 213459
  | 15 => 21200
  | 16 => 4112592
  | 17 => 1004417
  | 18 => 611201
  | 19 => 425984
  | 20 => 1048576
  | 21 => 3035856
  | _ => 0

def R06e02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1276626883034186105773622272
  | 1 => 1181744578541369982976
  | 2 => 32768
  | 3 => 33792
  | 4 => 40564820455225577434380029165601
  | 5 => 1099511660544
  | 6 => 40564820455225614589076954972193
  | 7 => 40566097080855351077196699534336
  | 8 => 1276626882999283207620264992
  | 9 => 40566095870747786885160060847137
  | 10 => 36028798093754368
  | 11 => 1125899906842624
  | 12 => 40566095870748939841850114606080
  | 13 => 37190980844158977
  | 14 => 40566097080854198120506647905312
  | 15 => 39615290182988974406790840321
  | 16 => 1276626846105795060167607328
  | 17 => 40604473184330005408353231044641
  | 18 => 40604473183149414949786357859328
  | 19 => 40566097041894709539729187013633
  | 20 => 1267651809190942505372842230784
  | 21 => 40564820416266053951770641563681
  | _ => 0

def R06e02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 38723406312453695945573377
  | 1 => 38723443205940777172598785
  | 2 => 40566057148561264293757604365344
  | 3 => 1308542553855626132573258776608
  | 4 => 41832469807531606314507543020544
  | 5 => 1267650600265122890744707711009
  | 6 => 41832469808712197934090008166400
  | 7 => 41832508530973623268629411790848
  | 8 => 1267651809154049017226463313953
  | 9 => 1267650601408821058499072000000
  | 10 => 38997571055545856589824
  | 11 => 40564819245082308740749268616192
  | 12 => 1267650601408821057398486597632
  | 13 => 40564857930745393867132675063841
  | 14 => 41832508532154214889381182832640
  | 15 => 38724586904108531502284800
  | 16 => 38724585751151843598173217
  | 17 => 40564819208521978913482706289664
  | 18 => 40564819208521978913482705208320
  | 19 => 1074823168
  | 20 => 32
  | 21 => 38724586904108531503367169
  | _ => 0

def R06e02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R06e02_lowColumnCode j) i.val

private theorem R06e02_bound_00 : ∀ j : Fin 22,R06e02_digit 0 j<2 := by decide +kernel

private theorem R06e02_bound_01 : ∀ j : Fin 22,R06e02_digit 1 j<2 := by decide +kernel

private theorem R06e02_bound_02 : ∀ j : Fin 22,R06e02_digit 2 j<2 := by decide +kernel

private theorem R06e02_bound_03 : ∀ j : Fin 22,R06e02_digit 3 j<2 := by decide +kernel

private theorem R06e02_bound_04 : ∀ j : Fin 22,R06e02_digit 4 j<2 := by decide +kernel

private theorem R06e02_bound_05 : ∀ j : Fin 22,R06e02_digit 5 j<2 := by decide +kernel

private theorem R06e02_bound_06 : ∀ j : Fin 22,R06e02_digit 6 j<2 := by decide +kernel

private theorem R06e02_bound_07 : ∀ j : Fin 22,R06e02_digit 7 j<2 := by decide +kernel

private theorem R06e02_bound_08 : ∀ j : Fin 22,R06e02_digit 8 j<2 := by decide +kernel

private theorem R06e02_bound_09 : ∀ j : Fin 22,R06e02_digit 9 j<2 := by decide +kernel

private theorem R06e02_bound_10 : ∀ j : Fin 22,R06e02_digit 10 j<2 := by decide +kernel

private theorem R06e02_bound_11 : ∀ j : Fin 22,R06e02_digit 11 j<2 := by decide +kernel

private theorem R06e02_bound_12 : ∀ j : Fin 22,R06e02_digit 12 j<2 := by decide +kernel

private theorem R06e02_bound_13 : ∀ j : Fin 22,R06e02_digit 13 j<2 := by decide +kernel

private theorem R06e02_bound_14 : ∀ j : Fin 22,R06e02_digit 14 j<2 := by decide +kernel

private theorem R06e02_bound_15 : ∀ j : Fin 22,R06e02_digit 15 j<2 := by decide +kernel

private theorem R06e02_bound_16 : ∀ j : Fin 22,R06e02_digit 16 j<2 := by decide +kernel

private theorem R06e02_bound_17 : ∀ j : Fin 22,R06e02_digit 17 j<2 := by decide +kernel

private theorem R06e02_bound_18 : ∀ j : Fin 22,R06e02_digit 18 j<2 := by decide +kernel

private theorem R06e02_bound_19 : ∀ j : Fin 22,R06e02_digit 19 j<2 := by decide +kernel

private theorem R06e02_bound_20 : ∀ j : Fin 22,R06e02_digit 20 j<2 := by decide +kernel

private theorem R06e02_bound_21 : ∀ j : Fin 22,R06e02_digit 21 j<2 := by decide +kernel

theorem R06e02_bound : ∀ i j : Fin 22,R06e02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R06e02_bound_00 j
  · exact R06e02_bound_01 j
  · exact R06e02_bound_02 j
  · exact R06e02_bound_03 j
  · exact R06e02_bound_04 j
  · exact R06e02_bound_05 j
  · exact R06e02_bound_06 j
  · exact R06e02_bound_07 j
  · exact R06e02_bound_08 j
  · exact R06e02_bound_09 j
  · exact R06e02_bound_10 j
  · exact R06e02_bound_11 j
  · exact R06e02_bound_12 j
  · exact R06e02_bound_13 j
  · exact R06e02_bound_14 j
  · exact R06e02_bound_15 j
  · exact R06e02_bound_16 j
  · exact R06e02_bound_17 j
  · exact R06e02_bound_18 j
  · exact R06e02_bound_19 j
  · exact R06e02_bound_20 j
  · exact R06e02_bound_21 j

private theorem R06e02_row_00 : pack 32 (R06e02_digit 0)=R06e02_rowCode 0 := by decide +kernel

private theorem R06e02_row_01 : pack 32 (R06e02_digit 1)=R06e02_rowCode 1 := by decide +kernel

private theorem R06e02_row_02 : pack 32 (R06e02_digit 2)=R06e02_rowCode 2 := by decide +kernel

private theorem R06e02_row_03 : pack 32 (R06e02_digit 3)=R06e02_rowCode 3 := by decide +kernel

private theorem R06e02_row_04 : pack 32 (R06e02_digit 4)=R06e02_rowCode 4 := by decide +kernel

private theorem R06e02_row_05 : pack 32 (R06e02_digit 5)=R06e02_rowCode 5 := by decide +kernel

private theorem R06e02_row_06 : pack 32 (R06e02_digit 6)=R06e02_rowCode 6 := by decide +kernel

private theorem R06e02_row_07 : pack 32 (R06e02_digit 7)=R06e02_rowCode 7 := by decide +kernel

private theorem R06e02_row_08 : pack 32 (R06e02_digit 8)=R06e02_rowCode 8 := by decide +kernel

private theorem R06e02_row_09 : pack 32 (R06e02_digit 9)=R06e02_rowCode 9 := by decide +kernel

private theorem R06e02_row_10 : pack 32 (R06e02_digit 10)=R06e02_rowCode 10 := by decide +kernel

private theorem R06e02_row_11 : pack 32 (R06e02_digit 11)=R06e02_rowCode 11 := by decide +kernel

private theorem R06e02_row_12 : pack 32 (R06e02_digit 12)=R06e02_rowCode 12 := by decide +kernel

private theorem R06e02_row_13 : pack 32 (R06e02_digit 13)=R06e02_rowCode 13 := by decide +kernel

private theorem R06e02_row_14 : pack 32 (R06e02_digit 14)=R06e02_rowCode 14 := by decide +kernel

private theorem R06e02_row_15 : pack 32 (R06e02_digit 15)=R06e02_rowCode 15 := by decide +kernel

private theorem R06e02_row_16 : pack 32 (R06e02_digit 16)=R06e02_rowCode 16 := by decide +kernel

private theorem R06e02_row_17 : pack 32 (R06e02_digit 17)=R06e02_rowCode 17 := by decide +kernel

private theorem R06e02_row_18 : pack 32 (R06e02_digit 18)=R06e02_rowCode 18 := by decide +kernel

private theorem R06e02_row_19 : pack 32 (R06e02_digit 19)=R06e02_rowCode 19 := by decide +kernel

private theorem R06e02_row_20 : pack 32 (R06e02_digit 20)=R06e02_rowCode 20 := by decide +kernel

private theorem R06e02_row_21 : pack 32 (R06e02_digit 21)=R06e02_rowCode 21 := by decide +kernel

theorem R06e02_row_binding : ∀ i : Fin 22,pack 32 (R06e02_digit i)=R06e02_rowCode i := by
  intro i
  fin_cases i
  · exact R06e02_row_00
  · exact R06e02_row_01
  · exact R06e02_row_02
  · exact R06e02_row_03
  · exact R06e02_row_04
  · exact R06e02_row_05
  · exact R06e02_row_06
  · exact R06e02_row_07
  · exact R06e02_row_08
  · exact R06e02_row_09
  · exact R06e02_row_10
  · exact R06e02_row_11
  · exact R06e02_row_12
  · exact R06e02_row_13
  · exact R06e02_row_14
  · exact R06e02_row_15
  · exact R06e02_row_16
  · exact R06e02_row_17
  · exact R06e02_row_18
  · exact R06e02_row_19
  · exact R06e02_row_20
  · exact R06e02_row_21

private theorem R06e02_column_00 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 0)=R06e02_columnCode 0 := by decide +kernel

private theorem R06e02_column_01 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 1)=R06e02_columnCode 1 := by decide +kernel

private theorem R06e02_column_02 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 2)=R06e02_columnCode 2 := by decide +kernel

private theorem R06e02_column_03 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 3)=R06e02_columnCode 3 := by decide +kernel

private theorem R06e02_column_04 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 4)=R06e02_columnCode 4 := by decide +kernel

private theorem R06e02_column_05 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 5)=R06e02_columnCode 5 := by decide +kernel

private theorem R06e02_column_06 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 6)=R06e02_columnCode 6 := by decide +kernel

private theorem R06e02_column_07 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 7)=R06e02_columnCode 7 := by decide +kernel

private theorem R06e02_column_08 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 8)=R06e02_columnCode 8 := by decide +kernel

private theorem R06e02_column_09 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 9)=R06e02_columnCode 9 := by decide +kernel

private theorem R06e02_column_10 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 10)=R06e02_columnCode 10 := by decide +kernel

private theorem R06e02_column_11 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 11)=R06e02_columnCode 11 := by decide +kernel

private theorem R06e02_column_12 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 12)=R06e02_columnCode 12 := by decide +kernel

private theorem R06e02_column_13 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 13)=R06e02_columnCode 13 := by decide +kernel

private theorem R06e02_column_14 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 14)=R06e02_columnCode 14 := by decide +kernel

private theorem R06e02_column_15 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 15)=R06e02_columnCode 15 := by decide +kernel

private theorem R06e02_column_16 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 16)=R06e02_columnCode 16 := by decide +kernel

private theorem R06e02_column_17 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 17)=R06e02_columnCode 17 := by decide +kernel

private theorem R06e02_column_18 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 18)=R06e02_columnCode 18 := by decide +kernel

private theorem R06e02_column_19 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 19)=R06e02_columnCode 19 := by decide +kernel

private theorem R06e02_column_20 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 20)=R06e02_columnCode 20 := by decide +kernel

private theorem R06e02_column_21 : reversePack 32 (fun j : Fin 22 => R06e02_digit j 21)=R06e02_columnCode 21 := by decide +kernel

theorem R06e02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R06e02_digit j i)=R06e02_columnCode i := by
  intro i
  fin_cases i
  · exact R06e02_column_00
  · exact R06e02_column_01
  · exact R06e02_column_02
  · exact R06e02_column_03
  · exact R06e02_column_04
  · exact R06e02_column_05
  · exact R06e02_column_06
  · exact R06e02_column_07
  · exact R06e02_column_08
  · exact R06e02_column_09
  · exact R06e02_column_10
  · exact R06e02_column_11
  · exact R06e02_column_12
  · exact R06e02_column_13
  · exact R06e02_column_14
  · exact R06e02_column_15
  · exact R06e02_column_16
  · exact R06e02_column_17
  · exact R06e02_column_18
  · exact R06e02_column_19
  · exact R06e02_column_20
  · exact R06e02_column_21

def R06e02_data : PackedData 22 2 32 where
  raw := R06e02_digit
  digit_lt := R06e02_bound
  rowCode := R06e02_rowCode
  columnCode := R06e02_columnCode
  row_binding := R06e02_row_binding
  column_binding := R06e02_column_binding

def R07p03_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3722514
  | 1 => 3179183
  | 2 => 3152157
  | 3 => 2439732
  | 4 => 3341083
  | 5 => 2828852
  | 6 => 3361328
  | 7 => 61838
  | 8 => 3148336
  | 9 => 1116724
  | 10 => 84528
  | 11 => 1059380
  | 12 => 1407686
  | 13 => 2306724
  | 14 => 2537620
  | 15 => 2959526
  | 16 => 3172916
  | 17 => 3142180
  | 18 => 542866
  | 19 => 3328560
  | 20 => 1231408
  | 21 => 3571716
  | _ => 0

def R07p03_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1049632
  | 1 => 1237977819370164771028467745
  | 2 => 40564859140852994087999651218464
  | 3 => 34360788000
  | 4 => 1308503831631095376896878216193
  | 5 => 1307304613853271395142738149408
  | 6 => 1152921504606846976
  | 7 => 1237979036855273635857825824
  | 8 => 34360787969
  | 9 => 1307304576075492453690184335392
  | 10 => 1
  | 11 => 1308503869411180161358646772737
  | 12 => 38686844865698537388672000
  | 13 => 39933549653204920777605120
  | 14 => 1308542516077848280771087826945
  | 15 => 41872122575595521707073340440609
  | 16 => 38723443207101828164517888
  | 17 => 41872122575632415195187507101696
  | 18 => 40564857931890244921207273062400
  | 19 => 1276663444444911365684985857
  | 20 => 41872085097715711019403736777761
  | 21 => 40604473222108937272376651973665
  | _ => 0

def R07p03_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267689285891387712510072194081
  | 1 => 41873323038935551955315143475233
  | 2 => 40605709914262880714331462303777
  | 3 => 39653975810333535247968272385
  | 4 => 41833746433235130869670946537505
  | 5 => 39653975810333500063597200385
  | 6 => 39894553201330201673334817
  | 7 => 1308502622742132095752521908224
  | 8 => 39894553201330167278993441
  | 9 => 39653975810333498964084523040
  | 10 => 39894553201330201672286208
  | 11 => 39653975810333500063562596384
  | 12 => 1307264720446039137690838925344
  | 13 => 39615291364696361931883151361
  | 14 => 39652768063952619832639258625
  | 15 => 1307265891591773932639513248769
  | 16 => 39653975810333500097922334753
  | 17 => 39615290184104741249905361921
  | 18 => 1267689287035049816281971688448
  | 19 => 39894553201330202713522209
  | 20 => 39894553201330202713522208
  | 21 => 39614081257132168797846798369
  | _ => 0

def R07p03_digit (i j : Fin 22) : ℕ := packedDigit 1 (R07p03_lowColumnCode j) i.val

private theorem R07p03_bound_00 : ∀ j : Fin 22,R07p03_digit 0 j<2 := by decide +kernel

private theorem R07p03_bound_01 : ∀ j : Fin 22,R07p03_digit 1 j<2 := by decide +kernel

private theorem R07p03_bound_02 : ∀ j : Fin 22,R07p03_digit 2 j<2 := by decide +kernel

private theorem R07p03_bound_03 : ∀ j : Fin 22,R07p03_digit 3 j<2 := by decide +kernel

private theorem R07p03_bound_04 : ∀ j : Fin 22,R07p03_digit 4 j<2 := by decide +kernel

private theorem R07p03_bound_05 : ∀ j : Fin 22,R07p03_digit 5 j<2 := by decide +kernel

private theorem R07p03_bound_06 : ∀ j : Fin 22,R07p03_digit 6 j<2 := by decide +kernel

private theorem R07p03_bound_07 : ∀ j : Fin 22,R07p03_digit 7 j<2 := by decide +kernel

private theorem R07p03_bound_08 : ∀ j : Fin 22,R07p03_digit 8 j<2 := by decide +kernel

private theorem R07p03_bound_09 : ∀ j : Fin 22,R07p03_digit 9 j<2 := by decide +kernel

private theorem R07p03_bound_10 : ∀ j : Fin 22,R07p03_digit 10 j<2 := by decide +kernel

private theorem R07p03_bound_11 : ∀ j : Fin 22,R07p03_digit 11 j<2 := by decide +kernel

private theorem R07p03_bound_12 : ∀ j : Fin 22,R07p03_digit 12 j<2 := by decide +kernel

private theorem R07p03_bound_13 : ∀ j : Fin 22,R07p03_digit 13 j<2 := by decide +kernel

private theorem R07p03_bound_14 : ∀ j : Fin 22,R07p03_digit 14 j<2 := by decide +kernel

private theorem R07p03_bound_15 : ∀ j : Fin 22,R07p03_digit 15 j<2 := by decide +kernel

private theorem R07p03_bound_16 : ∀ j : Fin 22,R07p03_digit 16 j<2 := by decide +kernel

private theorem R07p03_bound_17 : ∀ j : Fin 22,R07p03_digit 17 j<2 := by decide +kernel

private theorem R07p03_bound_18 : ∀ j : Fin 22,R07p03_digit 18 j<2 := by decide +kernel

private theorem R07p03_bound_19 : ∀ j : Fin 22,R07p03_digit 19 j<2 := by decide +kernel

private theorem R07p03_bound_20 : ∀ j : Fin 22,R07p03_digit 20 j<2 := by decide +kernel

private theorem R07p03_bound_21 : ∀ j : Fin 22,R07p03_digit 21 j<2 := by decide +kernel

theorem R07p03_bound : ∀ i j : Fin 22,R07p03_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R07p03_bound_00 j
  · exact R07p03_bound_01 j
  · exact R07p03_bound_02 j
  · exact R07p03_bound_03 j
  · exact R07p03_bound_04 j
  · exact R07p03_bound_05 j
  · exact R07p03_bound_06 j
  · exact R07p03_bound_07 j
  · exact R07p03_bound_08 j
  · exact R07p03_bound_09 j
  · exact R07p03_bound_10 j
  · exact R07p03_bound_11 j
  · exact R07p03_bound_12 j
  · exact R07p03_bound_13 j
  · exact R07p03_bound_14 j
  · exact R07p03_bound_15 j
  · exact R07p03_bound_16 j
  · exact R07p03_bound_17 j
  · exact R07p03_bound_18 j
  · exact R07p03_bound_19 j
  · exact R07p03_bound_20 j
  · exact R07p03_bound_21 j

private theorem R07p03_row_00 : pack 32 (R07p03_digit 0)=R07p03_rowCode 0 := by decide +kernel

private theorem R07p03_row_01 : pack 32 (R07p03_digit 1)=R07p03_rowCode 1 := by decide +kernel

private theorem R07p03_row_02 : pack 32 (R07p03_digit 2)=R07p03_rowCode 2 := by decide +kernel

private theorem R07p03_row_03 : pack 32 (R07p03_digit 3)=R07p03_rowCode 3 := by decide +kernel

private theorem R07p03_row_04 : pack 32 (R07p03_digit 4)=R07p03_rowCode 4 := by decide +kernel

private theorem R07p03_row_05 : pack 32 (R07p03_digit 5)=R07p03_rowCode 5 := by decide +kernel

private theorem R07p03_row_06 : pack 32 (R07p03_digit 6)=R07p03_rowCode 6 := by decide +kernel

private theorem R07p03_row_07 : pack 32 (R07p03_digit 7)=R07p03_rowCode 7 := by decide +kernel

private theorem R07p03_row_08 : pack 32 (R07p03_digit 8)=R07p03_rowCode 8 := by decide +kernel

private theorem R07p03_row_09 : pack 32 (R07p03_digit 9)=R07p03_rowCode 9 := by decide +kernel

private theorem R07p03_row_10 : pack 32 (R07p03_digit 10)=R07p03_rowCode 10 := by decide +kernel

private theorem R07p03_row_11 : pack 32 (R07p03_digit 11)=R07p03_rowCode 11 := by decide +kernel

private theorem R07p03_row_12 : pack 32 (R07p03_digit 12)=R07p03_rowCode 12 := by decide +kernel

private theorem R07p03_row_13 : pack 32 (R07p03_digit 13)=R07p03_rowCode 13 := by decide +kernel

private theorem R07p03_row_14 : pack 32 (R07p03_digit 14)=R07p03_rowCode 14 := by decide +kernel

private theorem R07p03_row_15 : pack 32 (R07p03_digit 15)=R07p03_rowCode 15 := by decide +kernel

private theorem R07p03_row_16 : pack 32 (R07p03_digit 16)=R07p03_rowCode 16 := by decide +kernel

private theorem R07p03_row_17 : pack 32 (R07p03_digit 17)=R07p03_rowCode 17 := by decide +kernel

private theorem R07p03_row_18 : pack 32 (R07p03_digit 18)=R07p03_rowCode 18 := by decide +kernel

private theorem R07p03_row_19 : pack 32 (R07p03_digit 19)=R07p03_rowCode 19 := by decide +kernel

private theorem R07p03_row_20 : pack 32 (R07p03_digit 20)=R07p03_rowCode 20 := by decide +kernel

private theorem R07p03_row_21 : pack 32 (R07p03_digit 21)=R07p03_rowCode 21 := by decide +kernel

theorem R07p03_row_binding : ∀ i : Fin 22,pack 32 (R07p03_digit i)=R07p03_rowCode i := by
  intro i
  fin_cases i
  · exact R07p03_row_00
  · exact R07p03_row_01
  · exact R07p03_row_02
  · exact R07p03_row_03
  · exact R07p03_row_04
  · exact R07p03_row_05
  · exact R07p03_row_06
  · exact R07p03_row_07
  · exact R07p03_row_08
  · exact R07p03_row_09
  · exact R07p03_row_10
  · exact R07p03_row_11
  · exact R07p03_row_12
  · exact R07p03_row_13
  · exact R07p03_row_14
  · exact R07p03_row_15
  · exact R07p03_row_16
  · exact R07p03_row_17
  · exact R07p03_row_18
  · exact R07p03_row_19
  · exact R07p03_row_20
  · exact R07p03_row_21

private theorem R07p03_column_00 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 0)=R07p03_columnCode 0 := by decide +kernel

private theorem R07p03_column_01 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 1)=R07p03_columnCode 1 := by decide +kernel

private theorem R07p03_column_02 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 2)=R07p03_columnCode 2 := by decide +kernel

private theorem R07p03_column_03 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 3)=R07p03_columnCode 3 := by decide +kernel

private theorem R07p03_column_04 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 4)=R07p03_columnCode 4 := by decide +kernel

private theorem R07p03_column_05 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 5)=R07p03_columnCode 5 := by decide +kernel

private theorem R07p03_column_06 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 6)=R07p03_columnCode 6 := by decide +kernel

private theorem R07p03_column_07 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 7)=R07p03_columnCode 7 := by decide +kernel

private theorem R07p03_column_08 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 8)=R07p03_columnCode 8 := by decide +kernel

private theorem R07p03_column_09 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 9)=R07p03_columnCode 9 := by decide +kernel

private theorem R07p03_column_10 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 10)=R07p03_columnCode 10 := by decide +kernel

private theorem R07p03_column_11 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 11)=R07p03_columnCode 11 := by decide +kernel

private theorem R07p03_column_12 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 12)=R07p03_columnCode 12 := by decide +kernel

private theorem R07p03_column_13 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 13)=R07p03_columnCode 13 := by decide +kernel

private theorem R07p03_column_14 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 14)=R07p03_columnCode 14 := by decide +kernel

private theorem R07p03_column_15 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 15)=R07p03_columnCode 15 := by decide +kernel

private theorem R07p03_column_16 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 16)=R07p03_columnCode 16 := by decide +kernel

private theorem R07p03_column_17 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 17)=R07p03_columnCode 17 := by decide +kernel

private theorem R07p03_column_18 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 18)=R07p03_columnCode 18 := by decide +kernel

private theorem R07p03_column_19 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 19)=R07p03_columnCode 19 := by decide +kernel

private theorem R07p03_column_20 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 20)=R07p03_columnCode 20 := by decide +kernel

private theorem R07p03_column_21 : reversePack 32 (fun j : Fin 22 => R07p03_digit j 21)=R07p03_columnCode 21 := by decide +kernel

theorem R07p03_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R07p03_digit j i)=R07p03_columnCode i := by
  intro i
  fin_cases i
  · exact R07p03_column_00
  · exact R07p03_column_01
  · exact R07p03_column_02
  · exact R07p03_column_03
  · exact R07p03_column_04
  · exact R07p03_column_05
  · exact R07p03_column_06
  · exact R07p03_column_07
  · exact R07p03_column_08
  · exact R07p03_column_09
  · exact R07p03_column_10
  · exact R07p03_column_11
  · exact R07p03_column_12
  · exact R07p03_column_13
  · exact R07p03_column_14
  · exact R07p03_column_15
  · exact R07p03_column_16
  · exact R07p03_column_17
  · exact R07p03_column_18
  · exact R07p03_column_19
  · exact R07p03_column_20
  · exact R07p03_column_21

def R07p03_data : PackedData 22 2 32 where
  raw := R07p03_digit
  digit_lt := R07p03_bound
  rowCode := R07p03_rowCode
  columnCode := R07p03_columnCode
  row_binding := R07p03_row_binding
  column_binding := R07p03_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches04

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches05
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R07p04_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3256331
  | 1 => 3801014
  | 2 => 3665924
  | 3 => 2282285
  | 4 => 3664238
  | 5 => 1098104
  | 6 => 3561541
  | 7 => 61838
  | 8 => 778620
  | 9 => 1116724
  | 10 => 84528
  | 11 => 1059380
  | 12 => 1407686
  | 13 => 1861778
  | 14 => 2537620
  | 15 => 1405062
  | 16 => 995330
  | 17 => 3142180
  | 18 => 542866
  | 19 => 692752
  | 20 => 1231408
  | 21 => 3571716
  | _ => 0

def R07p04_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1073774593
  | 1 => 1239186782083267547622277153
  | 2 => 40564857931890280986323610272800
  | 3 => 1133906001921
  | 4 => 1308502622742169250414047789088
  | 5 => 1267689285854494260611137962016
  | 6 => 1152922605226819584
  | 7 => 1237979036855273635857825824
  | 8 => 1133906001952
  | 9 => 1307303367112779349812970553376
  | 10 => 32
  | 11 => 1268888541486190002023412269088
  | 12 => 39654014769855856774150652961
  | 13 => 39933549653206020255646753
  | 14 => 1268927263710721849549267174432
  | 15 => 41872122575595521708172885656609
  | 16 => 39932332133229408325469217
  | 17 => 41872123784521341322768740811776
  | 18 => 40564859140852958023984941630464
  | 19 => 40891915885358321081367134240
  | 20 => 41832469845348584585982892835873
  | 21 => 40564857894110160136746579297313
  | _ => 0

def R07p04_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41833707747570855665951095914529
  | 1 => 1307304577256084074441954296865
  | 2 => 39614081257132205116123807777
  | 3 => 40605672437563624456467180945409
  | 4 => 1308503868266293043337016410145
  | 5 => 1277872407158014177678721056
  | 6 => 40604433326339406040767076007969
  | 7 => 1308502622742132095752521908224
  | 8 => 40891953664290184073996928000
  | 9 => 39653975810333498964084523040
  | 10 => 39894553201330201672286208
  | 11 => 39653975810333500063562596384
  | 12 => 1307264720446039137690838925344
  | 13 => 1267689287035049817381483349024
  | 14 => 39652768063952619832639258625
  | 15 => 1307264682665953227329163526176
  | 16 => 1267650600228229437780621558784
  | 17 => 39615290184104741249905361921
  | 18 => 1267689287035049816281971688448
  | 19 => 38685627380624823644324864
  | 20 => 39894553201330202713522208
  | 21 => 39614081257132168797846798369
  | _ => 0

def R07p04_digit (i j : Fin 22) : ℕ := packedDigit 1 (R07p04_lowColumnCode j) i.val

private theorem R07p04_bound_00 : ∀ j : Fin 22,R07p04_digit 0 j<2 := by decide +kernel

private theorem R07p04_bound_01 : ∀ j : Fin 22,R07p04_digit 1 j<2 := by decide +kernel

private theorem R07p04_bound_02 : ∀ j : Fin 22,R07p04_digit 2 j<2 := by decide +kernel

private theorem R07p04_bound_03 : ∀ j : Fin 22,R07p04_digit 3 j<2 := by decide +kernel

private theorem R07p04_bound_04 : ∀ j : Fin 22,R07p04_digit 4 j<2 := by decide +kernel

private theorem R07p04_bound_05 : ∀ j : Fin 22,R07p04_digit 5 j<2 := by decide +kernel

private theorem R07p04_bound_06 : ∀ j : Fin 22,R07p04_digit 6 j<2 := by decide +kernel

private theorem R07p04_bound_07 : ∀ j : Fin 22,R07p04_digit 7 j<2 := by decide +kernel

private theorem R07p04_bound_08 : ∀ j : Fin 22,R07p04_digit 8 j<2 := by decide +kernel

private theorem R07p04_bound_09 : ∀ j : Fin 22,R07p04_digit 9 j<2 := by decide +kernel

private theorem R07p04_bound_10 : ∀ j : Fin 22,R07p04_digit 10 j<2 := by decide +kernel

private theorem R07p04_bound_11 : ∀ j : Fin 22,R07p04_digit 11 j<2 := by decide +kernel

private theorem R07p04_bound_12 : ∀ j : Fin 22,R07p04_digit 12 j<2 := by decide +kernel

private theorem R07p04_bound_13 : ∀ j : Fin 22,R07p04_digit 13 j<2 := by decide +kernel

private theorem R07p04_bound_14 : ∀ j : Fin 22,R07p04_digit 14 j<2 := by decide +kernel

private theorem R07p04_bound_15 : ∀ j : Fin 22,R07p04_digit 15 j<2 := by decide +kernel

private theorem R07p04_bound_16 : ∀ j : Fin 22,R07p04_digit 16 j<2 := by decide +kernel

private theorem R07p04_bound_17 : ∀ j : Fin 22,R07p04_digit 17 j<2 := by decide +kernel

private theorem R07p04_bound_18 : ∀ j : Fin 22,R07p04_digit 18 j<2 := by decide +kernel

private theorem R07p04_bound_19 : ∀ j : Fin 22,R07p04_digit 19 j<2 := by decide +kernel

private theorem R07p04_bound_20 : ∀ j : Fin 22,R07p04_digit 20 j<2 := by decide +kernel

private theorem R07p04_bound_21 : ∀ j : Fin 22,R07p04_digit 21 j<2 := by decide +kernel

theorem R07p04_bound : ∀ i j : Fin 22,R07p04_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R07p04_bound_00 j
  · exact R07p04_bound_01 j
  · exact R07p04_bound_02 j
  · exact R07p04_bound_03 j
  · exact R07p04_bound_04 j
  · exact R07p04_bound_05 j
  · exact R07p04_bound_06 j
  · exact R07p04_bound_07 j
  · exact R07p04_bound_08 j
  · exact R07p04_bound_09 j
  · exact R07p04_bound_10 j
  · exact R07p04_bound_11 j
  · exact R07p04_bound_12 j
  · exact R07p04_bound_13 j
  · exact R07p04_bound_14 j
  · exact R07p04_bound_15 j
  · exact R07p04_bound_16 j
  · exact R07p04_bound_17 j
  · exact R07p04_bound_18 j
  · exact R07p04_bound_19 j
  · exact R07p04_bound_20 j
  · exact R07p04_bound_21 j

private theorem R07p04_row_00 : pack 32 (R07p04_digit 0)=R07p04_rowCode 0 := by decide +kernel

private theorem R07p04_row_01 : pack 32 (R07p04_digit 1)=R07p04_rowCode 1 := by decide +kernel

private theorem R07p04_row_02 : pack 32 (R07p04_digit 2)=R07p04_rowCode 2 := by decide +kernel

private theorem R07p04_row_03 : pack 32 (R07p04_digit 3)=R07p04_rowCode 3 := by decide +kernel

private theorem R07p04_row_04 : pack 32 (R07p04_digit 4)=R07p04_rowCode 4 := by decide +kernel

private theorem R07p04_row_05 : pack 32 (R07p04_digit 5)=R07p04_rowCode 5 := by decide +kernel

private theorem R07p04_row_06 : pack 32 (R07p04_digit 6)=R07p04_rowCode 6 := by decide +kernel

private theorem R07p04_row_07 : pack 32 (R07p04_digit 7)=R07p04_rowCode 7 := by decide +kernel

private theorem R07p04_row_08 : pack 32 (R07p04_digit 8)=R07p04_rowCode 8 := by decide +kernel

private theorem R07p04_row_09 : pack 32 (R07p04_digit 9)=R07p04_rowCode 9 := by decide +kernel

private theorem R07p04_row_10 : pack 32 (R07p04_digit 10)=R07p04_rowCode 10 := by decide +kernel

private theorem R07p04_row_11 : pack 32 (R07p04_digit 11)=R07p04_rowCode 11 := by decide +kernel

private theorem R07p04_row_12 : pack 32 (R07p04_digit 12)=R07p04_rowCode 12 := by decide +kernel

private theorem R07p04_row_13 : pack 32 (R07p04_digit 13)=R07p04_rowCode 13 := by decide +kernel

private theorem R07p04_row_14 : pack 32 (R07p04_digit 14)=R07p04_rowCode 14 := by decide +kernel

private theorem R07p04_row_15 : pack 32 (R07p04_digit 15)=R07p04_rowCode 15 := by decide +kernel

private theorem R07p04_row_16 : pack 32 (R07p04_digit 16)=R07p04_rowCode 16 := by decide +kernel

private theorem R07p04_row_17 : pack 32 (R07p04_digit 17)=R07p04_rowCode 17 := by decide +kernel

private theorem R07p04_row_18 : pack 32 (R07p04_digit 18)=R07p04_rowCode 18 := by decide +kernel

private theorem R07p04_row_19 : pack 32 (R07p04_digit 19)=R07p04_rowCode 19 := by decide +kernel

private theorem R07p04_row_20 : pack 32 (R07p04_digit 20)=R07p04_rowCode 20 := by decide +kernel

private theorem R07p04_row_21 : pack 32 (R07p04_digit 21)=R07p04_rowCode 21 := by decide +kernel

theorem R07p04_row_binding : ∀ i : Fin 22,pack 32 (R07p04_digit i)=R07p04_rowCode i := by
  intro i
  fin_cases i
  · exact R07p04_row_00
  · exact R07p04_row_01
  · exact R07p04_row_02
  · exact R07p04_row_03
  · exact R07p04_row_04
  · exact R07p04_row_05
  · exact R07p04_row_06
  · exact R07p04_row_07
  · exact R07p04_row_08
  · exact R07p04_row_09
  · exact R07p04_row_10
  · exact R07p04_row_11
  · exact R07p04_row_12
  · exact R07p04_row_13
  · exact R07p04_row_14
  · exact R07p04_row_15
  · exact R07p04_row_16
  · exact R07p04_row_17
  · exact R07p04_row_18
  · exact R07p04_row_19
  · exact R07p04_row_20
  · exact R07p04_row_21

private theorem R07p04_column_00 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 0)=R07p04_columnCode 0 := by decide +kernel

private theorem R07p04_column_01 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 1)=R07p04_columnCode 1 := by decide +kernel

private theorem R07p04_column_02 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 2)=R07p04_columnCode 2 := by decide +kernel

private theorem R07p04_column_03 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 3)=R07p04_columnCode 3 := by decide +kernel

private theorem R07p04_column_04 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 4)=R07p04_columnCode 4 := by decide +kernel

private theorem R07p04_column_05 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 5)=R07p04_columnCode 5 := by decide +kernel

private theorem R07p04_column_06 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 6)=R07p04_columnCode 6 := by decide +kernel

private theorem R07p04_column_07 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 7)=R07p04_columnCode 7 := by decide +kernel

private theorem R07p04_column_08 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 8)=R07p04_columnCode 8 := by decide +kernel

private theorem R07p04_column_09 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 9)=R07p04_columnCode 9 := by decide +kernel

private theorem R07p04_column_10 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 10)=R07p04_columnCode 10 := by decide +kernel

private theorem R07p04_column_11 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 11)=R07p04_columnCode 11 := by decide +kernel

private theorem R07p04_column_12 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 12)=R07p04_columnCode 12 := by decide +kernel

private theorem R07p04_column_13 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 13)=R07p04_columnCode 13 := by decide +kernel

private theorem R07p04_column_14 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 14)=R07p04_columnCode 14 := by decide +kernel

private theorem R07p04_column_15 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 15)=R07p04_columnCode 15 := by decide +kernel

private theorem R07p04_column_16 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 16)=R07p04_columnCode 16 := by decide +kernel

private theorem R07p04_column_17 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 17)=R07p04_columnCode 17 := by decide +kernel

private theorem R07p04_column_18 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 18)=R07p04_columnCode 18 := by decide +kernel

private theorem R07p04_column_19 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 19)=R07p04_columnCode 19 := by decide +kernel

private theorem R07p04_column_20 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 20)=R07p04_columnCode 20 := by decide +kernel

private theorem R07p04_column_21 : reversePack 32 (fun j : Fin 22 => R07p04_digit j 21)=R07p04_columnCode 21 := by decide +kernel

theorem R07p04_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R07p04_digit j i)=R07p04_columnCode i := by
  intro i
  fin_cases i
  · exact R07p04_column_00
  · exact R07p04_column_01
  · exact R07p04_column_02
  · exact R07p04_column_03
  · exact R07p04_column_04
  · exact R07p04_column_05
  · exact R07p04_column_06
  · exact R07p04_column_07
  · exact R07p04_column_08
  · exact R07p04_column_09
  · exact R07p04_column_10
  · exact R07p04_column_11
  · exact R07p04_column_12
  · exact R07p04_column_13
  · exact R07p04_column_14
  · exact R07p04_column_15
  · exact R07p04_column_16
  · exact R07p04_column_17
  · exact R07p04_column_18
  · exact R07p04_column_19
  · exact R07p04_column_20
  · exact R07p04_column_21

def R07p04_data : PackedData 22 2 32 where
  raw := R07p04_digit
  digit_lt := R07p04_bound
  rowCode := R07p04_rowCode
  columnCode := R07p04_columnCode
  row_binding := R07p04_row_binding
  column_binding := R07p04_column_binding

def R07p05_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3182523
  | 1 => 3592116
  | 2 => 260983
  | 3 => 2677331
  | 4 => 3466135
  | 5 => 2691359
  | 6 => 4030565
  | 7 => 4096009
  | 8 => 1993050
  | 9 => 2974189
  | 10 => 2425045
  | 11 => 2685946
  | 12 => 2976685
  | 13 => 1481315
  | 14 => 825836
  | 15 => 1755142
  | 16 => 1595424
  | 17 => 3406423
  | 18 => 95084
  | 19 => 369170
  | 20 => 3571716
  | 21 => 995330
  | _ => 0

def R07p05_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 38685664275238905363596289
  | 1 => 40604472012002562065826011186177
  | 2 => 1268927264854420016169760064544
  | 3 => 1237941221065987612213248001
  | 4 => 39652766883396992726834644001
  | 5 => 1239150183779089255975879713
  | 6 => 1276626883035348255203427328
  | 7 => 1181781732103317094433
  | 8 => 1237941221065987577854559265
  | 9 => 40890706960727655654307693601
  | 10 => 33
  | 11 => 39933549653205985894892577
  | 12 => 40566097043112194648594049958912
  | 13 => 40605709914227175051685274846208
  | 14 => 1277872371453512580336747552
  | 15 => 1307303406108042239081511420961
  | 16 => 40605709914227140147689757344768
  | 17 => 41832508530973623269763248555040
  | 18 => 41872083890007341610776640094240
  | 19 => 40564820455189872932819226886144
  | 20 => 1267690532596102036498995478561
  | 21 => 1267689285855647181051666661409
  | _ => 0

def R07p05_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41833747643341578097496307007521
  | 1 => 39653977027854636661334900769
  | 2 => 41872123821157729135779189358592
  | 3 => 41832508530937883863106277344257
  | 4 => 41872122575633568117825950744609
  | 5 => 41873360514491108989928292221953
  | 6 => 40604434535265224494278718293025
  | 7 => 40566057147342626228170476520481
  | 8 => 1268927263709568928043553031200
  | 9 => 40605672476521994984551245448193
  | 10 => 40604472013146224168499471745025
  | 11 => 1268928473817133120080190637057
  | 12 => 40605672438744217168998597428225
  | 13 => 41832471054237475809567502794784
  | 14 => 40853269218655296608190628864
  | 15 => 1307264681485362696228816552992
  | 16 => 1208925820775747813377056
  | 17 => 41872122612195016033002595549217
  | 18 => 40853268039215472628310474752
  | 19 => 1267689285855609992235519606784
  | 20 => 39614081257132168797846798369
  | 21 => 1267650600228229437780621558784
  | _ => 0

def R07p05_digit (i j : Fin 22) : ℕ := packedDigit 1 (R07p05_lowColumnCode j) i.val

private theorem R07p05_bound_00 : ∀ j : Fin 22,R07p05_digit 0 j<2 := by decide +kernel

private theorem R07p05_bound_01 : ∀ j : Fin 22,R07p05_digit 1 j<2 := by decide +kernel

private theorem R07p05_bound_02 : ∀ j : Fin 22,R07p05_digit 2 j<2 := by decide +kernel

private theorem R07p05_bound_03 : ∀ j : Fin 22,R07p05_digit 3 j<2 := by decide +kernel

private theorem R07p05_bound_04 : ∀ j : Fin 22,R07p05_digit 4 j<2 := by decide +kernel

private theorem R07p05_bound_05 : ∀ j : Fin 22,R07p05_digit 5 j<2 := by decide +kernel

private theorem R07p05_bound_06 : ∀ j : Fin 22,R07p05_digit 6 j<2 := by decide +kernel

private theorem R07p05_bound_07 : ∀ j : Fin 22,R07p05_digit 7 j<2 := by decide +kernel

private theorem R07p05_bound_08 : ∀ j : Fin 22,R07p05_digit 8 j<2 := by decide +kernel

private theorem R07p05_bound_09 : ∀ j : Fin 22,R07p05_digit 9 j<2 := by decide +kernel

private theorem R07p05_bound_10 : ∀ j : Fin 22,R07p05_digit 10 j<2 := by decide +kernel

private theorem R07p05_bound_11 : ∀ j : Fin 22,R07p05_digit 11 j<2 := by decide +kernel

private theorem R07p05_bound_12 : ∀ j : Fin 22,R07p05_digit 12 j<2 := by decide +kernel

private theorem R07p05_bound_13 : ∀ j : Fin 22,R07p05_digit 13 j<2 := by decide +kernel

private theorem R07p05_bound_14 : ∀ j : Fin 22,R07p05_digit 14 j<2 := by decide +kernel

private theorem R07p05_bound_15 : ∀ j : Fin 22,R07p05_digit 15 j<2 := by decide +kernel

private theorem R07p05_bound_16 : ∀ j : Fin 22,R07p05_digit 16 j<2 := by decide +kernel

private theorem R07p05_bound_17 : ∀ j : Fin 22,R07p05_digit 17 j<2 := by decide +kernel

private theorem R07p05_bound_18 : ∀ j : Fin 22,R07p05_digit 18 j<2 := by decide +kernel

private theorem R07p05_bound_19 : ∀ j : Fin 22,R07p05_digit 19 j<2 := by decide +kernel

private theorem R07p05_bound_20 : ∀ j : Fin 22,R07p05_digit 20 j<2 := by decide +kernel

private theorem R07p05_bound_21 : ∀ j : Fin 22,R07p05_digit 21 j<2 := by decide +kernel

theorem R07p05_bound : ∀ i j : Fin 22,R07p05_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R07p05_bound_00 j
  · exact R07p05_bound_01 j
  · exact R07p05_bound_02 j
  · exact R07p05_bound_03 j
  · exact R07p05_bound_04 j
  · exact R07p05_bound_05 j
  · exact R07p05_bound_06 j
  · exact R07p05_bound_07 j
  · exact R07p05_bound_08 j
  · exact R07p05_bound_09 j
  · exact R07p05_bound_10 j
  · exact R07p05_bound_11 j
  · exact R07p05_bound_12 j
  · exact R07p05_bound_13 j
  · exact R07p05_bound_14 j
  · exact R07p05_bound_15 j
  · exact R07p05_bound_16 j
  · exact R07p05_bound_17 j
  · exact R07p05_bound_18 j
  · exact R07p05_bound_19 j
  · exact R07p05_bound_20 j
  · exact R07p05_bound_21 j

private theorem R07p05_row_00 : pack 32 (R07p05_digit 0)=R07p05_rowCode 0 := by decide +kernel

private theorem R07p05_row_01 : pack 32 (R07p05_digit 1)=R07p05_rowCode 1 := by decide +kernel

private theorem R07p05_row_02 : pack 32 (R07p05_digit 2)=R07p05_rowCode 2 := by decide +kernel

private theorem R07p05_row_03 : pack 32 (R07p05_digit 3)=R07p05_rowCode 3 := by decide +kernel

private theorem R07p05_row_04 : pack 32 (R07p05_digit 4)=R07p05_rowCode 4 := by decide +kernel

private theorem R07p05_row_05 : pack 32 (R07p05_digit 5)=R07p05_rowCode 5 := by decide +kernel

private theorem R07p05_row_06 : pack 32 (R07p05_digit 6)=R07p05_rowCode 6 := by decide +kernel

private theorem R07p05_row_07 : pack 32 (R07p05_digit 7)=R07p05_rowCode 7 := by decide +kernel

private theorem R07p05_row_08 : pack 32 (R07p05_digit 8)=R07p05_rowCode 8 := by decide +kernel

private theorem R07p05_row_09 : pack 32 (R07p05_digit 9)=R07p05_rowCode 9 := by decide +kernel

private theorem R07p05_row_10 : pack 32 (R07p05_digit 10)=R07p05_rowCode 10 := by decide +kernel

private theorem R07p05_row_11 : pack 32 (R07p05_digit 11)=R07p05_rowCode 11 := by decide +kernel

private theorem R07p05_row_12 : pack 32 (R07p05_digit 12)=R07p05_rowCode 12 := by decide +kernel

private theorem R07p05_row_13 : pack 32 (R07p05_digit 13)=R07p05_rowCode 13 := by decide +kernel

private theorem R07p05_row_14 : pack 32 (R07p05_digit 14)=R07p05_rowCode 14 := by decide +kernel

private theorem R07p05_row_15 : pack 32 (R07p05_digit 15)=R07p05_rowCode 15 := by decide +kernel

private theorem R07p05_row_16 : pack 32 (R07p05_digit 16)=R07p05_rowCode 16 := by decide +kernel

private theorem R07p05_row_17 : pack 32 (R07p05_digit 17)=R07p05_rowCode 17 := by decide +kernel

private theorem R07p05_row_18 : pack 32 (R07p05_digit 18)=R07p05_rowCode 18 := by decide +kernel

private theorem R07p05_row_19 : pack 32 (R07p05_digit 19)=R07p05_rowCode 19 := by decide +kernel

private theorem R07p05_row_20 : pack 32 (R07p05_digit 20)=R07p05_rowCode 20 := by decide +kernel

private theorem R07p05_row_21 : pack 32 (R07p05_digit 21)=R07p05_rowCode 21 := by decide +kernel

theorem R07p05_row_binding : ∀ i : Fin 22,pack 32 (R07p05_digit i)=R07p05_rowCode i := by
  intro i
  fin_cases i
  · exact R07p05_row_00
  · exact R07p05_row_01
  · exact R07p05_row_02
  · exact R07p05_row_03
  · exact R07p05_row_04
  · exact R07p05_row_05
  · exact R07p05_row_06
  · exact R07p05_row_07
  · exact R07p05_row_08
  · exact R07p05_row_09
  · exact R07p05_row_10
  · exact R07p05_row_11
  · exact R07p05_row_12
  · exact R07p05_row_13
  · exact R07p05_row_14
  · exact R07p05_row_15
  · exact R07p05_row_16
  · exact R07p05_row_17
  · exact R07p05_row_18
  · exact R07p05_row_19
  · exact R07p05_row_20
  · exact R07p05_row_21

private theorem R07p05_column_00 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 0)=R07p05_columnCode 0 := by decide +kernel

private theorem R07p05_column_01 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 1)=R07p05_columnCode 1 := by decide +kernel

private theorem R07p05_column_02 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 2)=R07p05_columnCode 2 := by decide +kernel

private theorem R07p05_column_03 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 3)=R07p05_columnCode 3 := by decide +kernel

private theorem R07p05_column_04 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 4)=R07p05_columnCode 4 := by decide +kernel

private theorem R07p05_column_05 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 5)=R07p05_columnCode 5 := by decide +kernel

private theorem R07p05_column_06 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 6)=R07p05_columnCode 6 := by decide +kernel

private theorem R07p05_column_07 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 7)=R07p05_columnCode 7 := by decide +kernel

private theorem R07p05_column_08 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 8)=R07p05_columnCode 8 := by decide +kernel

private theorem R07p05_column_09 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 9)=R07p05_columnCode 9 := by decide +kernel

private theorem R07p05_column_10 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 10)=R07p05_columnCode 10 := by decide +kernel

private theorem R07p05_column_11 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 11)=R07p05_columnCode 11 := by decide +kernel

private theorem R07p05_column_12 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 12)=R07p05_columnCode 12 := by decide +kernel

private theorem R07p05_column_13 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 13)=R07p05_columnCode 13 := by decide +kernel

private theorem R07p05_column_14 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 14)=R07p05_columnCode 14 := by decide +kernel

private theorem R07p05_column_15 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 15)=R07p05_columnCode 15 := by decide +kernel

private theorem R07p05_column_16 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 16)=R07p05_columnCode 16 := by decide +kernel

private theorem R07p05_column_17 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 17)=R07p05_columnCode 17 := by decide +kernel

private theorem R07p05_column_18 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 18)=R07p05_columnCode 18 := by decide +kernel

private theorem R07p05_column_19 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 19)=R07p05_columnCode 19 := by decide +kernel

private theorem R07p05_column_20 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 20)=R07p05_columnCode 20 := by decide +kernel

private theorem R07p05_column_21 : reversePack 32 (fun j : Fin 22 => R07p05_digit j 21)=R07p05_columnCode 21 := by decide +kernel

theorem R07p05_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R07p05_digit j i)=R07p05_columnCode i := by
  intro i
  fin_cases i
  · exact R07p05_column_00
  · exact R07p05_column_01
  · exact R07p05_column_02
  · exact R07p05_column_03
  · exact R07p05_column_04
  · exact R07p05_column_05
  · exact R07p05_column_06
  · exact R07p05_column_07
  · exact R07p05_column_08
  · exact R07p05_column_09
  · exact R07p05_column_10
  · exact R07p05_column_11
  · exact R07p05_column_12
  · exact R07p05_column_13
  · exact R07p05_column_14
  · exact R07p05_column_15
  · exact R07p05_column_16
  · exact R07p05_column_17
  · exact R07p05_column_18
  · exact R07p05_column_19
  · exact R07p05_column_20
  · exact R07p05_column_21

def R07p05_data : PackedData 22 2 32 where
  raw := R07p05_digit
  digit_lt := R07p05_bound
  rowCode := R07p05_rowCode
  columnCode := R07p05_columnCode
  row_binding := R07p05_row_binding
  column_binding := R07p05_column_binding

def R07p06_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1574839
  | 1 => 1984440
  | 2 => 1989207
  | 3 => 3505011
  | 4 => 3703020
  | 5 => 1659669
  | 6 => 3269406
  | 7 => 4096009
  | 8 => 3025744
  | 9 => 2974189
  | 10 => 2425045
  | 11 => 2685946
  | 12 => 2976685
  | 13 => 2136906
  | 14 => 825836
  | 15 => 3615529
  | 16 => 3037449
  | 17 => 3406423
  | 18 => 95084
  | 19 => 2638141
  | 20 => 3571716
  | 21 => 995330
  | _ => 0

def R07p06_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 39654013589265397139978093569
  | 1 => 40564857892966498032973605012481
  | 2 => 1308541308332620322009370330113
  | 3 => 40853269219843121044270350368
  | 4 => 39652766883396992727907337249
  | 5 => 40852060257130018232243093537
  | 6 => 1276626883035348254130734080
  | 7 => 1181781732103317094433
  | 8 => 40853269219843122109454778401
  | 9 => 1276663482527350915315303457
  | 10 => 33
  | 11 => 39933549653205985894892544
  | 12 => 40566097043112194648594049958912
  | 13 => 40566095870748974745846737305600
  | 14 => 40891915849653817321541633056
  | 15 => 1267689287071978207327577702400
  | 16 => 40566095870748939841850147110912
  | 17 => 41832509739862549396245004157984
  | 18 => 41832471055418067431417710674976
  | 19 => 40604434498668073238657764426785
  | 20 => 1267689323633388932622923629601
  | 21 => 1307304613854424316681672228864
  | _ => 0

def R07p06_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41872123784559423760117199275040
  | 1 => 1277835810006722238481466400
  | 2 => 41872122612195016031901976658976
  | 3 => 41832509739900596966981342625825
  | 4 => 40853269181760647376492561441
  | 5 => 40604471974224747129695656477728
  | 6 => 1308541307188921029488969515041
  | 7 => 40566057147342626228170476520481
  | 8 => 38723443207067742197810177
  | 9 => 40605672476521994984551245448193
  | 10 => 40604472013146224168499471745025
  | 11 => 1268928473817133120080190637057
  | 12 => 40605672438744217168998597428225
  | 13 => 1268888578084494215466142662657
  | 14 => 40853269218655296608190628864
  | 15 => 40566058356306493379450055458849
  | 16 => 40566057147379520877435460551681
  | 17 => 41872122612195016033002595549217
  | 18 => 40853268039215472628310474752
  | 19 => 40605711123188699167910717817857
  | 20 => 39614081257132168797846798369
  | 21 => 1267650600228229437780621558784
  | _ => 0

def R07p06_digit (i j : Fin 22) : ℕ := packedDigit 1 (R07p06_lowColumnCode j) i.val

private theorem R07p06_bound_00 : ∀ j : Fin 22,R07p06_digit 0 j<2 := by decide +kernel

private theorem R07p06_bound_01 : ∀ j : Fin 22,R07p06_digit 1 j<2 := by decide +kernel

private theorem R07p06_bound_02 : ∀ j : Fin 22,R07p06_digit 2 j<2 := by decide +kernel

private theorem R07p06_bound_03 : ∀ j : Fin 22,R07p06_digit 3 j<2 := by decide +kernel

private theorem R07p06_bound_04 : ∀ j : Fin 22,R07p06_digit 4 j<2 := by decide +kernel

private theorem R07p06_bound_05 : ∀ j : Fin 22,R07p06_digit 5 j<2 := by decide +kernel

private theorem R07p06_bound_06 : ∀ j : Fin 22,R07p06_digit 6 j<2 := by decide +kernel

private theorem R07p06_bound_07 : ∀ j : Fin 22,R07p06_digit 7 j<2 := by decide +kernel

private theorem R07p06_bound_08 : ∀ j : Fin 22,R07p06_digit 8 j<2 := by decide +kernel

private theorem R07p06_bound_09 : ∀ j : Fin 22,R07p06_digit 9 j<2 := by decide +kernel

private theorem R07p06_bound_10 : ∀ j : Fin 22,R07p06_digit 10 j<2 := by decide +kernel

private theorem R07p06_bound_11 : ∀ j : Fin 22,R07p06_digit 11 j<2 := by decide +kernel

private theorem R07p06_bound_12 : ∀ j : Fin 22,R07p06_digit 12 j<2 := by decide +kernel

private theorem R07p06_bound_13 : ∀ j : Fin 22,R07p06_digit 13 j<2 := by decide +kernel

private theorem R07p06_bound_14 : ∀ j : Fin 22,R07p06_digit 14 j<2 := by decide +kernel

private theorem R07p06_bound_15 : ∀ j : Fin 22,R07p06_digit 15 j<2 := by decide +kernel

private theorem R07p06_bound_16 : ∀ j : Fin 22,R07p06_digit 16 j<2 := by decide +kernel

private theorem R07p06_bound_17 : ∀ j : Fin 22,R07p06_digit 17 j<2 := by decide +kernel

private theorem R07p06_bound_18 : ∀ j : Fin 22,R07p06_digit 18 j<2 := by decide +kernel

private theorem R07p06_bound_19 : ∀ j : Fin 22,R07p06_digit 19 j<2 := by decide +kernel

private theorem R07p06_bound_20 : ∀ j : Fin 22,R07p06_digit 20 j<2 := by decide +kernel

private theorem R07p06_bound_21 : ∀ j : Fin 22,R07p06_digit 21 j<2 := by decide +kernel

theorem R07p06_bound : ∀ i j : Fin 22,R07p06_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R07p06_bound_00 j
  · exact R07p06_bound_01 j
  · exact R07p06_bound_02 j
  · exact R07p06_bound_03 j
  · exact R07p06_bound_04 j
  · exact R07p06_bound_05 j
  · exact R07p06_bound_06 j
  · exact R07p06_bound_07 j
  · exact R07p06_bound_08 j
  · exact R07p06_bound_09 j
  · exact R07p06_bound_10 j
  · exact R07p06_bound_11 j
  · exact R07p06_bound_12 j
  · exact R07p06_bound_13 j
  · exact R07p06_bound_14 j
  · exact R07p06_bound_15 j
  · exact R07p06_bound_16 j
  · exact R07p06_bound_17 j
  · exact R07p06_bound_18 j
  · exact R07p06_bound_19 j
  · exact R07p06_bound_20 j
  · exact R07p06_bound_21 j

private theorem R07p06_row_00 : pack 32 (R07p06_digit 0)=R07p06_rowCode 0 := by decide +kernel

private theorem R07p06_row_01 : pack 32 (R07p06_digit 1)=R07p06_rowCode 1 := by decide +kernel

private theorem R07p06_row_02 : pack 32 (R07p06_digit 2)=R07p06_rowCode 2 := by decide +kernel

private theorem R07p06_row_03 : pack 32 (R07p06_digit 3)=R07p06_rowCode 3 := by decide +kernel

private theorem R07p06_row_04 : pack 32 (R07p06_digit 4)=R07p06_rowCode 4 := by decide +kernel

private theorem R07p06_row_05 : pack 32 (R07p06_digit 5)=R07p06_rowCode 5 := by decide +kernel

private theorem R07p06_row_06 : pack 32 (R07p06_digit 6)=R07p06_rowCode 6 := by decide +kernel

private theorem R07p06_row_07 : pack 32 (R07p06_digit 7)=R07p06_rowCode 7 := by decide +kernel

private theorem R07p06_row_08 : pack 32 (R07p06_digit 8)=R07p06_rowCode 8 := by decide +kernel

private theorem R07p06_row_09 : pack 32 (R07p06_digit 9)=R07p06_rowCode 9 := by decide +kernel

private theorem R07p06_row_10 : pack 32 (R07p06_digit 10)=R07p06_rowCode 10 := by decide +kernel

private theorem R07p06_row_11 : pack 32 (R07p06_digit 11)=R07p06_rowCode 11 := by decide +kernel

private theorem R07p06_row_12 : pack 32 (R07p06_digit 12)=R07p06_rowCode 12 := by decide +kernel

private theorem R07p06_row_13 : pack 32 (R07p06_digit 13)=R07p06_rowCode 13 := by decide +kernel

private theorem R07p06_row_14 : pack 32 (R07p06_digit 14)=R07p06_rowCode 14 := by decide +kernel

private theorem R07p06_row_15 : pack 32 (R07p06_digit 15)=R07p06_rowCode 15 := by decide +kernel

private theorem R07p06_row_16 : pack 32 (R07p06_digit 16)=R07p06_rowCode 16 := by decide +kernel

private theorem R07p06_row_17 : pack 32 (R07p06_digit 17)=R07p06_rowCode 17 := by decide +kernel

private theorem R07p06_row_18 : pack 32 (R07p06_digit 18)=R07p06_rowCode 18 := by decide +kernel

private theorem R07p06_row_19 : pack 32 (R07p06_digit 19)=R07p06_rowCode 19 := by decide +kernel

private theorem R07p06_row_20 : pack 32 (R07p06_digit 20)=R07p06_rowCode 20 := by decide +kernel

private theorem R07p06_row_21 : pack 32 (R07p06_digit 21)=R07p06_rowCode 21 := by decide +kernel

theorem R07p06_row_binding : ∀ i : Fin 22,pack 32 (R07p06_digit i)=R07p06_rowCode i := by
  intro i
  fin_cases i
  · exact R07p06_row_00
  · exact R07p06_row_01
  · exact R07p06_row_02
  · exact R07p06_row_03
  · exact R07p06_row_04
  · exact R07p06_row_05
  · exact R07p06_row_06
  · exact R07p06_row_07
  · exact R07p06_row_08
  · exact R07p06_row_09
  · exact R07p06_row_10
  · exact R07p06_row_11
  · exact R07p06_row_12
  · exact R07p06_row_13
  · exact R07p06_row_14
  · exact R07p06_row_15
  · exact R07p06_row_16
  · exact R07p06_row_17
  · exact R07p06_row_18
  · exact R07p06_row_19
  · exact R07p06_row_20
  · exact R07p06_row_21

private theorem R07p06_column_00 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 0)=R07p06_columnCode 0 := by decide +kernel

private theorem R07p06_column_01 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 1)=R07p06_columnCode 1 := by decide +kernel

private theorem R07p06_column_02 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 2)=R07p06_columnCode 2 := by decide +kernel

private theorem R07p06_column_03 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 3)=R07p06_columnCode 3 := by decide +kernel

private theorem R07p06_column_04 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 4)=R07p06_columnCode 4 := by decide +kernel

private theorem R07p06_column_05 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 5)=R07p06_columnCode 5 := by decide +kernel

private theorem R07p06_column_06 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 6)=R07p06_columnCode 6 := by decide +kernel

private theorem R07p06_column_07 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 7)=R07p06_columnCode 7 := by decide +kernel

private theorem R07p06_column_08 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 8)=R07p06_columnCode 8 := by decide +kernel

private theorem R07p06_column_09 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 9)=R07p06_columnCode 9 := by decide +kernel

private theorem R07p06_column_10 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 10)=R07p06_columnCode 10 := by decide +kernel

private theorem R07p06_column_11 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 11)=R07p06_columnCode 11 := by decide +kernel

private theorem R07p06_column_12 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 12)=R07p06_columnCode 12 := by decide +kernel

private theorem R07p06_column_13 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 13)=R07p06_columnCode 13 := by decide +kernel

private theorem R07p06_column_14 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 14)=R07p06_columnCode 14 := by decide +kernel

private theorem R07p06_column_15 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 15)=R07p06_columnCode 15 := by decide +kernel

private theorem R07p06_column_16 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 16)=R07p06_columnCode 16 := by decide +kernel

private theorem R07p06_column_17 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 17)=R07p06_columnCode 17 := by decide +kernel

private theorem R07p06_column_18 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 18)=R07p06_columnCode 18 := by decide +kernel

private theorem R07p06_column_19 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 19)=R07p06_columnCode 19 := by decide +kernel

private theorem R07p06_column_20 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 20)=R07p06_columnCode 20 := by decide +kernel

private theorem R07p06_column_21 : reversePack 32 (fun j : Fin 22 => R07p06_digit j 21)=R07p06_columnCode 21 := by decide +kernel

theorem R07p06_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R07p06_digit j i)=R07p06_columnCode i := by
  intro i
  fin_cases i
  · exact R07p06_column_00
  · exact R07p06_column_01
  · exact R07p06_column_02
  · exact R07p06_column_03
  · exact R07p06_column_04
  · exact R07p06_column_05
  · exact R07p06_column_06
  · exact R07p06_column_07
  · exact R07p06_column_08
  · exact R07p06_column_09
  · exact R07p06_column_10
  · exact R07p06_column_11
  · exact R07p06_column_12
  · exact R07p06_column_13
  · exact R07p06_column_14
  · exact R07p06_column_15
  · exact R07p06_column_16
  · exact R07p06_column_17
  · exact R07p06_column_18
  · exact R07p06_column_19
  · exact R07p06_column_20
  · exact R07p06_column_21

def R07p06_data : PackedData 22 2 32 where
  raw := R07p06_digit
  digit_lt := R07p06_bound
  rowCode := R07p06_rowCode
  columnCode := R07p06_columnCode
  row_binding := R07p06_row_binding
  column_binding := R07p06_column_binding

def R07p07_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3256331
  | 1 => 1144762
  | 2 => 3665924
  | 3 => 2282285
  | 4 => 502625
  | 5 => 2130807
  | 6 => 1817450
  | 7 => 2191834
  | 8 => 2490963
  | 9 => 830225
  | 10 => 862539
  | 11 => 2123838
  | 12 => 3709417
  | 13 => 3247037
  | 14 => 2537620
  | 15 => 3707817
  | 16 => 995330
  | 17 => 3412002
  | 18 => 2468797
  | 19 => 2584895
  | 20 => 600118
  | 21 => 3571716
  | _ => 0

def R07p07_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40852059113396983864683954177
  | 1 => 1307304576037446008888144953377
  | 2 => 41873321830045508936124759835648
  | 3 => 40852059113432976413218078753
  | 4 => 1308502622742168124548500684832
  | 5 => 1308541344967888920109279903776
  | 6 => 1154048539493400576
  | 7 => 1237979036855273635857825824
  | 8 => 40852059113396982800605806624
  | 9 => 1237977855110767664472031264
  | 10 => 32
  | 11 => 1268888541486190002023412269056
  | 12 => 39654014769855856774150652961
  | 13 => 1308503831631095375831692739617
  | 14 => 39614081257168197628150711328
  | 15 => 40566057186340196156681481126913
  | 16 => 1308503830487361179280309486625
  | 17 => 40604434498666884253138447008768
  | 18 => 40605711124332398462630141887488
  | 19 => 1267651846934134961672999141376
  | 20 => 40564857930746546788638354572321
  | 21 => 40605709953223591988357287150593
  | _ => 0

def R07p07_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41833707747570855665951095914529
  | 1 => 1268928436038236160019100860448
  | 2 => 39614081257132205116123807777
  | 3 => 40605672437563624456467180945409
  | 4 => 40564820454046139862133391785984
  | 5 => 41872123821157727973561004457985
  | 6 => 1268889787010313831194863600672
  | 7 => 1268927264890159458045462052865
  | 8 => 41832508530937882701986566012929
  | 9 => 40564857892967616052680611365888
  | 10 => 41833707785386682107770137773056
  | 11 => 1308542516076695360364917817345
  | 12 => 40566058395264863975705921192993
  | 13 => 40605711124370444835999390367777
  | 14 => 39652768063952619832639258625
  | 15 => 40566058357487083908353459487777
  | 16 => 1267650600228229437780621558784
  | 17 => 1267651809154049051310250033185
  | 18 => 40605711124370444837098902028289
  | 19 => 41873361723416928605691339374593
  | 20 => 1307304576037409980055692510208
  | 21 => 39614081257132168797846798369
  | _ => 0

def R07p07_digit (i j : Fin 22) : ℕ := packedDigit 1 (R07p07_lowColumnCode j) i.val

private theorem R07p07_bound_00 : ∀ j : Fin 22,R07p07_digit 0 j<2 := by decide +kernel

private theorem R07p07_bound_01 : ∀ j : Fin 22,R07p07_digit 1 j<2 := by decide +kernel

private theorem R07p07_bound_02 : ∀ j : Fin 22,R07p07_digit 2 j<2 := by decide +kernel

private theorem R07p07_bound_03 : ∀ j : Fin 22,R07p07_digit 3 j<2 := by decide +kernel

private theorem R07p07_bound_04 : ∀ j : Fin 22,R07p07_digit 4 j<2 := by decide +kernel

private theorem R07p07_bound_05 : ∀ j : Fin 22,R07p07_digit 5 j<2 := by decide +kernel

private theorem R07p07_bound_06 : ∀ j : Fin 22,R07p07_digit 6 j<2 := by decide +kernel

private theorem R07p07_bound_07 : ∀ j : Fin 22,R07p07_digit 7 j<2 := by decide +kernel

private theorem R07p07_bound_08 : ∀ j : Fin 22,R07p07_digit 8 j<2 := by decide +kernel

private theorem R07p07_bound_09 : ∀ j : Fin 22,R07p07_digit 9 j<2 := by decide +kernel

private theorem R07p07_bound_10 : ∀ j : Fin 22,R07p07_digit 10 j<2 := by decide +kernel

private theorem R07p07_bound_11 : ∀ j : Fin 22,R07p07_digit 11 j<2 := by decide +kernel

private theorem R07p07_bound_12 : ∀ j : Fin 22,R07p07_digit 12 j<2 := by decide +kernel

private theorem R07p07_bound_13 : ∀ j : Fin 22,R07p07_digit 13 j<2 := by decide +kernel

private theorem R07p07_bound_14 : ∀ j : Fin 22,R07p07_digit 14 j<2 := by decide +kernel

private theorem R07p07_bound_15 : ∀ j : Fin 22,R07p07_digit 15 j<2 := by decide +kernel

private theorem R07p07_bound_16 : ∀ j : Fin 22,R07p07_digit 16 j<2 := by decide +kernel

private theorem R07p07_bound_17 : ∀ j : Fin 22,R07p07_digit 17 j<2 := by decide +kernel

private theorem R07p07_bound_18 : ∀ j : Fin 22,R07p07_digit 18 j<2 := by decide +kernel

private theorem R07p07_bound_19 : ∀ j : Fin 22,R07p07_digit 19 j<2 := by decide +kernel

private theorem R07p07_bound_20 : ∀ j : Fin 22,R07p07_digit 20 j<2 := by decide +kernel

private theorem R07p07_bound_21 : ∀ j : Fin 22,R07p07_digit 21 j<2 := by decide +kernel

theorem R07p07_bound : ∀ i j : Fin 22,R07p07_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R07p07_bound_00 j
  · exact R07p07_bound_01 j
  · exact R07p07_bound_02 j
  · exact R07p07_bound_03 j
  · exact R07p07_bound_04 j
  · exact R07p07_bound_05 j
  · exact R07p07_bound_06 j
  · exact R07p07_bound_07 j
  · exact R07p07_bound_08 j
  · exact R07p07_bound_09 j
  · exact R07p07_bound_10 j
  · exact R07p07_bound_11 j
  · exact R07p07_bound_12 j
  · exact R07p07_bound_13 j
  · exact R07p07_bound_14 j
  · exact R07p07_bound_15 j
  · exact R07p07_bound_16 j
  · exact R07p07_bound_17 j
  · exact R07p07_bound_18 j
  · exact R07p07_bound_19 j
  · exact R07p07_bound_20 j
  · exact R07p07_bound_21 j

private theorem R07p07_row_00 : pack 32 (R07p07_digit 0)=R07p07_rowCode 0 := by decide +kernel

private theorem R07p07_row_01 : pack 32 (R07p07_digit 1)=R07p07_rowCode 1 := by decide +kernel

private theorem R07p07_row_02 : pack 32 (R07p07_digit 2)=R07p07_rowCode 2 := by decide +kernel

private theorem R07p07_row_03 : pack 32 (R07p07_digit 3)=R07p07_rowCode 3 := by decide +kernel

private theorem R07p07_row_04 : pack 32 (R07p07_digit 4)=R07p07_rowCode 4 := by decide +kernel

private theorem R07p07_row_05 : pack 32 (R07p07_digit 5)=R07p07_rowCode 5 := by decide +kernel

private theorem R07p07_row_06 : pack 32 (R07p07_digit 6)=R07p07_rowCode 6 := by decide +kernel

private theorem R07p07_row_07 : pack 32 (R07p07_digit 7)=R07p07_rowCode 7 := by decide +kernel

private theorem R07p07_row_08 : pack 32 (R07p07_digit 8)=R07p07_rowCode 8 := by decide +kernel

private theorem R07p07_row_09 : pack 32 (R07p07_digit 9)=R07p07_rowCode 9 := by decide +kernel

private theorem R07p07_row_10 : pack 32 (R07p07_digit 10)=R07p07_rowCode 10 := by decide +kernel

private theorem R07p07_row_11 : pack 32 (R07p07_digit 11)=R07p07_rowCode 11 := by decide +kernel

private theorem R07p07_row_12 : pack 32 (R07p07_digit 12)=R07p07_rowCode 12 := by decide +kernel

private theorem R07p07_row_13 : pack 32 (R07p07_digit 13)=R07p07_rowCode 13 := by decide +kernel

private theorem R07p07_row_14 : pack 32 (R07p07_digit 14)=R07p07_rowCode 14 := by decide +kernel

private theorem R07p07_row_15 : pack 32 (R07p07_digit 15)=R07p07_rowCode 15 := by decide +kernel

private theorem R07p07_row_16 : pack 32 (R07p07_digit 16)=R07p07_rowCode 16 := by decide +kernel

private theorem R07p07_row_17 : pack 32 (R07p07_digit 17)=R07p07_rowCode 17 := by decide +kernel

private theorem R07p07_row_18 : pack 32 (R07p07_digit 18)=R07p07_rowCode 18 := by decide +kernel

private theorem R07p07_row_19 : pack 32 (R07p07_digit 19)=R07p07_rowCode 19 := by decide +kernel

private theorem R07p07_row_20 : pack 32 (R07p07_digit 20)=R07p07_rowCode 20 := by decide +kernel

private theorem R07p07_row_21 : pack 32 (R07p07_digit 21)=R07p07_rowCode 21 := by decide +kernel

theorem R07p07_row_binding : ∀ i : Fin 22,pack 32 (R07p07_digit i)=R07p07_rowCode i := by
  intro i
  fin_cases i
  · exact R07p07_row_00
  · exact R07p07_row_01
  · exact R07p07_row_02
  · exact R07p07_row_03
  · exact R07p07_row_04
  · exact R07p07_row_05
  · exact R07p07_row_06
  · exact R07p07_row_07
  · exact R07p07_row_08
  · exact R07p07_row_09
  · exact R07p07_row_10
  · exact R07p07_row_11
  · exact R07p07_row_12
  · exact R07p07_row_13
  · exact R07p07_row_14
  · exact R07p07_row_15
  · exact R07p07_row_16
  · exact R07p07_row_17
  · exact R07p07_row_18
  · exact R07p07_row_19
  · exact R07p07_row_20
  · exact R07p07_row_21

private theorem R07p07_column_00 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 0)=R07p07_columnCode 0 := by decide +kernel

private theorem R07p07_column_01 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 1)=R07p07_columnCode 1 := by decide +kernel

private theorem R07p07_column_02 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 2)=R07p07_columnCode 2 := by decide +kernel

private theorem R07p07_column_03 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 3)=R07p07_columnCode 3 := by decide +kernel

private theorem R07p07_column_04 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 4)=R07p07_columnCode 4 := by decide +kernel

private theorem R07p07_column_05 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 5)=R07p07_columnCode 5 := by decide +kernel

private theorem R07p07_column_06 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 6)=R07p07_columnCode 6 := by decide +kernel

private theorem R07p07_column_07 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 7)=R07p07_columnCode 7 := by decide +kernel

private theorem R07p07_column_08 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 8)=R07p07_columnCode 8 := by decide +kernel

private theorem R07p07_column_09 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 9)=R07p07_columnCode 9 := by decide +kernel

private theorem R07p07_column_10 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 10)=R07p07_columnCode 10 := by decide +kernel

private theorem R07p07_column_11 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 11)=R07p07_columnCode 11 := by decide +kernel

private theorem R07p07_column_12 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 12)=R07p07_columnCode 12 := by decide +kernel

private theorem R07p07_column_13 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 13)=R07p07_columnCode 13 := by decide +kernel

private theorem R07p07_column_14 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 14)=R07p07_columnCode 14 := by decide +kernel

private theorem R07p07_column_15 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 15)=R07p07_columnCode 15 := by decide +kernel

private theorem R07p07_column_16 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 16)=R07p07_columnCode 16 := by decide +kernel

private theorem R07p07_column_17 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 17)=R07p07_columnCode 17 := by decide +kernel

private theorem R07p07_column_18 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 18)=R07p07_columnCode 18 := by decide +kernel

private theorem R07p07_column_19 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 19)=R07p07_columnCode 19 := by decide +kernel

private theorem R07p07_column_20 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 20)=R07p07_columnCode 20 := by decide +kernel

private theorem R07p07_column_21 : reversePack 32 (fun j : Fin 22 => R07p07_digit j 21)=R07p07_columnCode 21 := by decide +kernel

theorem R07p07_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R07p07_digit j i)=R07p07_columnCode i := by
  intro i
  fin_cases i
  · exact R07p07_column_00
  · exact R07p07_column_01
  · exact R07p07_column_02
  · exact R07p07_column_03
  · exact R07p07_column_04
  · exact R07p07_column_05
  · exact R07p07_column_06
  · exact R07p07_column_07
  · exact R07p07_column_08
  · exact R07p07_column_09
  · exact R07p07_column_10
  · exact R07p07_column_11
  · exact R07p07_column_12
  · exact R07p07_column_13
  · exact R07p07_column_14
  · exact R07p07_column_15
  · exact R07p07_column_16
  · exact R07p07_column_17
  · exact R07p07_column_18
  · exact R07p07_column_19
  · exact R07p07_column_20
  · exact R07p07_column_21

def R07p07_data : PackedData 22 2 32 where
  raw := R07p07_digit
  digit_lt := R07p07_bound
  rowCode := R07p07_rowCode
  columnCode := R07p07_columnCode
  row_binding := R07p07_row_binding
  column_binding := R07p07_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches05

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches06
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R07p08_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 910395
  | 1 => 2958218
  | 2 => 2882331
  | 3 => 4118578
  | 4 => 1390700
  | 5 => 846147
  | 6 => 600167
  | 7 => 2191834
  | 8 => 682087
  | 9 => 830225
  | 10 => 862539
  | 11 => 2123838
  | 12 => 3709417
  | 13 => 1389453
  | 14 => 2537620
  | 15 => 3590816
  | 16 => 2852914
  | 17 => 3412002
  | 18 => 2468797
  | 19 => 2697270
  | 20 => 600118
  | 21 => 3571716
  | _ => 0

def R07p08_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1237940077332952111822930945
  | 1 => 1307304576037446008888144987169
  | 2 => 41873321830045508937225312665600
  | 3 => 1237940077368944658211669025
  | 4 => 1308503831631094249930711139329
  | 5 => 1308542553856815047690513580033
  | 6 => 1154048539493400576
  | 7 => 1237979036855273635857825824
  | 8 => 1237940077332951045597299744
  | 9 => 1237977855110766563852026912
  | 10 => 1
  | 11 => 1308503869411180161358646772736
  | 12 => 38686844865698537388672000
  | 13 => 1308502622742169250449482318881
  | 14 => 37778967892888085627905
  | 15 => 40566058395229122283162161939457
  | 16 => 1308503830487361179280309486625
  | 17 => 40564820455188683947297761952768
  | 18 => 40566095871965272029209297977377
  | 19 => 1307265890412335268612154623009
  | 20 => 40564857930746546788637281910784
  | 21 => 40605711162112518113739497571360
  | _ => 0

def R07p08_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41833747642122938942360867865600
  | 1 => 1268888541486152813240584799233
  | 2 => 41833746433235130869670980092929
  | 3 => 1267690494780277845379182003233
  | 4 => 40853268001170188841831661600
  | 5 => 41832469845347396727530638574592
  | 6 => 41872085135493455022773766194176
  | 7 => 1268927264890159458045462052865
  | 8 => 41872085135493455022808093426688
  | 9 => 40564857892967616052680611365888
  | 10 => 41833707785386682107770137773056
  | 11 => 1308542516076695360364917817345
  | 12 => 40566058395264863975705921192993
  | 13 => 40605671229818396463619528228896
  | 14 => 39652768063952619832639258625
  | 15 => 1210107565282786534260769
  | 16 => 1267690494780277810160483697665
  | 17 => 1267651809154049051310250033185
  | 18 => 40605711124370444837098902028289
  | 19 => 1307304576037409980055692510209
  | 20 => 1307304576037409980055692510208
  | 21 => 39614081257132168797846798369
  | _ => 0

def R07p08_digit (i j : Fin 22) : ℕ := packedDigit 1 (R07p08_lowColumnCode j) i.val

private theorem R07p08_bound_00 : ∀ j : Fin 22,R07p08_digit 0 j<2 := by decide +kernel

private theorem R07p08_bound_01 : ∀ j : Fin 22,R07p08_digit 1 j<2 := by decide +kernel

private theorem R07p08_bound_02 : ∀ j : Fin 22,R07p08_digit 2 j<2 := by decide +kernel

private theorem R07p08_bound_03 : ∀ j : Fin 22,R07p08_digit 3 j<2 := by decide +kernel

private theorem R07p08_bound_04 : ∀ j : Fin 22,R07p08_digit 4 j<2 := by decide +kernel

private theorem R07p08_bound_05 : ∀ j : Fin 22,R07p08_digit 5 j<2 := by decide +kernel

private theorem R07p08_bound_06 : ∀ j : Fin 22,R07p08_digit 6 j<2 := by decide +kernel

private theorem R07p08_bound_07 : ∀ j : Fin 22,R07p08_digit 7 j<2 := by decide +kernel

private theorem R07p08_bound_08 : ∀ j : Fin 22,R07p08_digit 8 j<2 := by decide +kernel

private theorem R07p08_bound_09 : ∀ j : Fin 22,R07p08_digit 9 j<2 := by decide +kernel

private theorem R07p08_bound_10 : ∀ j : Fin 22,R07p08_digit 10 j<2 := by decide +kernel

private theorem R07p08_bound_11 : ∀ j : Fin 22,R07p08_digit 11 j<2 := by decide +kernel

private theorem R07p08_bound_12 : ∀ j : Fin 22,R07p08_digit 12 j<2 := by decide +kernel

private theorem R07p08_bound_13 : ∀ j : Fin 22,R07p08_digit 13 j<2 := by decide +kernel

private theorem R07p08_bound_14 : ∀ j : Fin 22,R07p08_digit 14 j<2 := by decide +kernel

private theorem R07p08_bound_15 : ∀ j : Fin 22,R07p08_digit 15 j<2 := by decide +kernel

private theorem R07p08_bound_16 : ∀ j : Fin 22,R07p08_digit 16 j<2 := by decide +kernel

private theorem R07p08_bound_17 : ∀ j : Fin 22,R07p08_digit 17 j<2 := by decide +kernel

private theorem R07p08_bound_18 : ∀ j : Fin 22,R07p08_digit 18 j<2 := by decide +kernel

private theorem R07p08_bound_19 : ∀ j : Fin 22,R07p08_digit 19 j<2 := by decide +kernel

private theorem R07p08_bound_20 : ∀ j : Fin 22,R07p08_digit 20 j<2 := by decide +kernel

private theorem R07p08_bound_21 : ∀ j : Fin 22,R07p08_digit 21 j<2 := by decide +kernel

theorem R07p08_bound : ∀ i j : Fin 22,R07p08_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R07p08_bound_00 j
  · exact R07p08_bound_01 j
  · exact R07p08_bound_02 j
  · exact R07p08_bound_03 j
  · exact R07p08_bound_04 j
  · exact R07p08_bound_05 j
  · exact R07p08_bound_06 j
  · exact R07p08_bound_07 j
  · exact R07p08_bound_08 j
  · exact R07p08_bound_09 j
  · exact R07p08_bound_10 j
  · exact R07p08_bound_11 j
  · exact R07p08_bound_12 j
  · exact R07p08_bound_13 j
  · exact R07p08_bound_14 j
  · exact R07p08_bound_15 j
  · exact R07p08_bound_16 j
  · exact R07p08_bound_17 j
  · exact R07p08_bound_18 j
  · exact R07p08_bound_19 j
  · exact R07p08_bound_20 j
  · exact R07p08_bound_21 j

private theorem R07p08_row_00 : pack 32 (R07p08_digit 0)=R07p08_rowCode 0 := by decide +kernel

private theorem R07p08_row_01 : pack 32 (R07p08_digit 1)=R07p08_rowCode 1 := by decide +kernel

private theorem R07p08_row_02 : pack 32 (R07p08_digit 2)=R07p08_rowCode 2 := by decide +kernel

private theorem R07p08_row_03 : pack 32 (R07p08_digit 3)=R07p08_rowCode 3 := by decide +kernel

private theorem R07p08_row_04 : pack 32 (R07p08_digit 4)=R07p08_rowCode 4 := by decide +kernel

private theorem R07p08_row_05 : pack 32 (R07p08_digit 5)=R07p08_rowCode 5 := by decide +kernel

private theorem R07p08_row_06 : pack 32 (R07p08_digit 6)=R07p08_rowCode 6 := by decide +kernel

private theorem R07p08_row_07 : pack 32 (R07p08_digit 7)=R07p08_rowCode 7 := by decide +kernel

private theorem R07p08_row_08 : pack 32 (R07p08_digit 8)=R07p08_rowCode 8 := by decide +kernel

private theorem R07p08_row_09 : pack 32 (R07p08_digit 9)=R07p08_rowCode 9 := by decide +kernel

private theorem R07p08_row_10 : pack 32 (R07p08_digit 10)=R07p08_rowCode 10 := by decide +kernel

private theorem R07p08_row_11 : pack 32 (R07p08_digit 11)=R07p08_rowCode 11 := by decide +kernel

private theorem R07p08_row_12 : pack 32 (R07p08_digit 12)=R07p08_rowCode 12 := by decide +kernel

private theorem R07p08_row_13 : pack 32 (R07p08_digit 13)=R07p08_rowCode 13 := by decide +kernel

private theorem R07p08_row_14 : pack 32 (R07p08_digit 14)=R07p08_rowCode 14 := by decide +kernel

private theorem R07p08_row_15 : pack 32 (R07p08_digit 15)=R07p08_rowCode 15 := by decide +kernel

private theorem R07p08_row_16 : pack 32 (R07p08_digit 16)=R07p08_rowCode 16 := by decide +kernel

private theorem R07p08_row_17 : pack 32 (R07p08_digit 17)=R07p08_rowCode 17 := by decide +kernel

private theorem R07p08_row_18 : pack 32 (R07p08_digit 18)=R07p08_rowCode 18 := by decide +kernel

private theorem R07p08_row_19 : pack 32 (R07p08_digit 19)=R07p08_rowCode 19 := by decide +kernel

private theorem R07p08_row_20 : pack 32 (R07p08_digit 20)=R07p08_rowCode 20 := by decide +kernel

private theorem R07p08_row_21 : pack 32 (R07p08_digit 21)=R07p08_rowCode 21 := by decide +kernel

theorem R07p08_row_binding : ∀ i : Fin 22,pack 32 (R07p08_digit i)=R07p08_rowCode i := by
  intro i
  fin_cases i
  · exact R07p08_row_00
  · exact R07p08_row_01
  · exact R07p08_row_02
  · exact R07p08_row_03
  · exact R07p08_row_04
  · exact R07p08_row_05
  · exact R07p08_row_06
  · exact R07p08_row_07
  · exact R07p08_row_08
  · exact R07p08_row_09
  · exact R07p08_row_10
  · exact R07p08_row_11
  · exact R07p08_row_12
  · exact R07p08_row_13
  · exact R07p08_row_14
  · exact R07p08_row_15
  · exact R07p08_row_16
  · exact R07p08_row_17
  · exact R07p08_row_18
  · exact R07p08_row_19
  · exact R07p08_row_20
  · exact R07p08_row_21

private theorem R07p08_column_00 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 0)=R07p08_columnCode 0 := by decide +kernel

private theorem R07p08_column_01 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 1)=R07p08_columnCode 1 := by decide +kernel

private theorem R07p08_column_02 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 2)=R07p08_columnCode 2 := by decide +kernel

private theorem R07p08_column_03 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 3)=R07p08_columnCode 3 := by decide +kernel

private theorem R07p08_column_04 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 4)=R07p08_columnCode 4 := by decide +kernel

private theorem R07p08_column_05 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 5)=R07p08_columnCode 5 := by decide +kernel

private theorem R07p08_column_06 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 6)=R07p08_columnCode 6 := by decide +kernel

private theorem R07p08_column_07 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 7)=R07p08_columnCode 7 := by decide +kernel

private theorem R07p08_column_08 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 8)=R07p08_columnCode 8 := by decide +kernel

private theorem R07p08_column_09 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 9)=R07p08_columnCode 9 := by decide +kernel

private theorem R07p08_column_10 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 10)=R07p08_columnCode 10 := by decide +kernel

private theorem R07p08_column_11 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 11)=R07p08_columnCode 11 := by decide +kernel

private theorem R07p08_column_12 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 12)=R07p08_columnCode 12 := by decide +kernel

private theorem R07p08_column_13 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 13)=R07p08_columnCode 13 := by decide +kernel

private theorem R07p08_column_14 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 14)=R07p08_columnCode 14 := by decide +kernel

private theorem R07p08_column_15 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 15)=R07p08_columnCode 15 := by decide +kernel

private theorem R07p08_column_16 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 16)=R07p08_columnCode 16 := by decide +kernel

private theorem R07p08_column_17 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 17)=R07p08_columnCode 17 := by decide +kernel

private theorem R07p08_column_18 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 18)=R07p08_columnCode 18 := by decide +kernel

private theorem R07p08_column_19 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 19)=R07p08_columnCode 19 := by decide +kernel

private theorem R07p08_column_20 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 20)=R07p08_columnCode 20 := by decide +kernel

private theorem R07p08_column_21 : reversePack 32 (fun j : Fin 22 => R07p08_digit j 21)=R07p08_columnCode 21 := by decide +kernel

theorem R07p08_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R07p08_digit j i)=R07p08_columnCode i := by
  intro i
  fin_cases i
  · exact R07p08_column_00
  · exact R07p08_column_01
  · exact R07p08_column_02
  · exact R07p08_column_03
  · exact R07p08_column_04
  · exact R07p08_column_05
  · exact R07p08_column_06
  · exact R07p08_column_07
  · exact R07p08_column_08
  · exact R07p08_column_09
  · exact R07p08_column_10
  · exact R07p08_column_11
  · exact R07p08_column_12
  · exact R07p08_column_13
  · exact R07p08_column_14
  · exact R07p08_column_15
  · exact R07p08_column_16
  · exact R07p08_column_17
  · exact R07p08_column_18
  · exact R07p08_column_19
  · exact R07p08_column_20
  · exact R07p08_column_21

def R07p08_data : PackedData 22 2 32 where
  raw := R07p08_digit
  digit_lt := R07p08_bound
  rowCode := R07p08_rowCode
  columnCode := R07p08_columnCode
  row_binding := R07p08_row_binding
  column_binding := R07p08_column_binding

def R07p09_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2279858
  | 1 => 1215416
  | 2 => 3054562
  | 3 => 3455682
  | 4 => 677871
  | 5 => 3860875
  | 6 => 2171823
  | 7 => 2638707
  | 8 => 3980059
  | 9 => 3341081
  | 10 => 2792383
  | 11 => 1642662
  | 12 => 51816
  | 13 => 2339800
  | 14 => 3821815
  | 15 => 34874
  | 16 => 600118
  | 17 => 957122
  | 18 => 446634
  | 19 => 1474564
  | 20 => 2097152
  | 21 => 3416064
  | _ => 0

def R07p09_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1180592782936669945856
  | 1 => 1277873550893302544142992385
  | 2 => 39615291363580558841358581760
  | 3 => 1237977856264815068985688096
  | 4 => 1247922237748669317120033
  | 5 => 1239187925818554815614026785
  | 6 => 38686844865698537388672000
  | 7 => 1276626883035311971354313761
  | 8 => 36894650366677746721
  | 9 => 38685664275240004841669664
  | 10 => 1048576
  | 11 => 39932332133229408358007841
  | 12 => 1276626883035348254130734080
  | 13 => 40564820416266053986956087427072
  | 14 => 1237941221029957715683704833
  | 15 => 40890744739624651998273504289
  | 16 => 1208962749131574686515200
  | 17 => 40890708140131487154405639201
  | 18 => 40605709914225986066199275930624
  | 19 => 39895732676059311008384000
  | 20 => 40604433289741100702489622118432
  | 21 => 41832469808749056520475293811713
  | _ => 0

def R07p09_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267690495997762919059640287233
  | 1 => 1277835809971819308083314720
  | 2 => 1267651848151620070537830630401
  | 3 => 1267650639188906968860747399201
  | 4 => 41873323076751413370434402386944
  | 5 => 41833707748788341865565788308513
  | 6 => 41873323038972445444561034018817
  | 7 => 41832509739900595804797518480385
  | 8 => 41833746433235130869636585784353
  | 9 => 40566095833006901468174243332129
  | 10 => 41873361724598674272680433157121
  | 11 => 1307265891591772840824466834464
  | 12 => 1239186745190905301182709760
  | 13 => 1276664663082978020080746497
  | 14 => 41872123822300273219844048946209
  | 15 => 1268928434819563190435348217856
  | 16 => 1307304576037409980055692510208
  | 17 => 1267650639188906967761236820992
  | 18 => 1268889750373926052337994989568
  | 19 => 39614081257132168797846798368
  | 20 => 1
  | 21 => 1099511660577
  | _ => 0

def R07p09_digit (i j : Fin 22) : ℕ := packedDigit 1 (R07p09_lowColumnCode j) i.val

private theorem R07p09_bound_00 : ∀ j : Fin 22,R07p09_digit 0 j<2 := by decide +kernel

private theorem R07p09_bound_01 : ∀ j : Fin 22,R07p09_digit 1 j<2 := by decide +kernel

private theorem R07p09_bound_02 : ∀ j : Fin 22,R07p09_digit 2 j<2 := by decide +kernel

private theorem R07p09_bound_03 : ∀ j : Fin 22,R07p09_digit 3 j<2 := by decide +kernel

private theorem R07p09_bound_04 : ∀ j : Fin 22,R07p09_digit 4 j<2 := by decide +kernel

private theorem R07p09_bound_05 : ∀ j : Fin 22,R07p09_digit 5 j<2 := by decide +kernel

private theorem R07p09_bound_06 : ∀ j : Fin 22,R07p09_digit 6 j<2 := by decide +kernel

private theorem R07p09_bound_07 : ∀ j : Fin 22,R07p09_digit 7 j<2 := by decide +kernel

private theorem R07p09_bound_08 : ∀ j : Fin 22,R07p09_digit 8 j<2 := by decide +kernel

private theorem R07p09_bound_09 : ∀ j : Fin 22,R07p09_digit 9 j<2 := by decide +kernel

private theorem R07p09_bound_10 : ∀ j : Fin 22,R07p09_digit 10 j<2 := by decide +kernel

private theorem R07p09_bound_11 : ∀ j : Fin 22,R07p09_digit 11 j<2 := by decide +kernel

private theorem R07p09_bound_12 : ∀ j : Fin 22,R07p09_digit 12 j<2 := by decide +kernel

private theorem R07p09_bound_13 : ∀ j : Fin 22,R07p09_digit 13 j<2 := by decide +kernel

private theorem R07p09_bound_14 : ∀ j : Fin 22,R07p09_digit 14 j<2 := by decide +kernel

private theorem R07p09_bound_15 : ∀ j : Fin 22,R07p09_digit 15 j<2 := by decide +kernel

private theorem R07p09_bound_16 : ∀ j : Fin 22,R07p09_digit 16 j<2 := by decide +kernel

private theorem R07p09_bound_17 : ∀ j : Fin 22,R07p09_digit 17 j<2 := by decide +kernel

private theorem R07p09_bound_18 : ∀ j : Fin 22,R07p09_digit 18 j<2 := by decide +kernel

private theorem R07p09_bound_19 : ∀ j : Fin 22,R07p09_digit 19 j<2 := by decide +kernel

private theorem R07p09_bound_20 : ∀ j : Fin 22,R07p09_digit 20 j<2 := by decide +kernel

private theorem R07p09_bound_21 : ∀ j : Fin 22,R07p09_digit 21 j<2 := by decide +kernel

theorem R07p09_bound : ∀ i j : Fin 22,R07p09_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R07p09_bound_00 j
  · exact R07p09_bound_01 j
  · exact R07p09_bound_02 j
  · exact R07p09_bound_03 j
  · exact R07p09_bound_04 j
  · exact R07p09_bound_05 j
  · exact R07p09_bound_06 j
  · exact R07p09_bound_07 j
  · exact R07p09_bound_08 j
  · exact R07p09_bound_09 j
  · exact R07p09_bound_10 j
  · exact R07p09_bound_11 j
  · exact R07p09_bound_12 j
  · exact R07p09_bound_13 j
  · exact R07p09_bound_14 j
  · exact R07p09_bound_15 j
  · exact R07p09_bound_16 j
  · exact R07p09_bound_17 j
  · exact R07p09_bound_18 j
  · exact R07p09_bound_19 j
  · exact R07p09_bound_20 j
  · exact R07p09_bound_21 j

private theorem R07p09_row_00 : pack 32 (R07p09_digit 0)=R07p09_rowCode 0 := by decide +kernel

private theorem R07p09_row_01 : pack 32 (R07p09_digit 1)=R07p09_rowCode 1 := by decide +kernel

private theorem R07p09_row_02 : pack 32 (R07p09_digit 2)=R07p09_rowCode 2 := by decide +kernel

private theorem R07p09_row_03 : pack 32 (R07p09_digit 3)=R07p09_rowCode 3 := by decide +kernel

private theorem R07p09_row_04 : pack 32 (R07p09_digit 4)=R07p09_rowCode 4 := by decide +kernel

private theorem R07p09_row_05 : pack 32 (R07p09_digit 5)=R07p09_rowCode 5 := by decide +kernel

private theorem R07p09_row_06 : pack 32 (R07p09_digit 6)=R07p09_rowCode 6 := by decide +kernel

private theorem R07p09_row_07 : pack 32 (R07p09_digit 7)=R07p09_rowCode 7 := by decide +kernel

private theorem R07p09_row_08 : pack 32 (R07p09_digit 8)=R07p09_rowCode 8 := by decide +kernel

private theorem R07p09_row_09 : pack 32 (R07p09_digit 9)=R07p09_rowCode 9 := by decide +kernel

private theorem R07p09_row_10 : pack 32 (R07p09_digit 10)=R07p09_rowCode 10 := by decide +kernel

private theorem R07p09_row_11 : pack 32 (R07p09_digit 11)=R07p09_rowCode 11 := by decide +kernel

private theorem R07p09_row_12 : pack 32 (R07p09_digit 12)=R07p09_rowCode 12 := by decide +kernel

private theorem R07p09_row_13 : pack 32 (R07p09_digit 13)=R07p09_rowCode 13 := by decide +kernel

private theorem R07p09_row_14 : pack 32 (R07p09_digit 14)=R07p09_rowCode 14 := by decide +kernel

private theorem R07p09_row_15 : pack 32 (R07p09_digit 15)=R07p09_rowCode 15 := by decide +kernel

private theorem R07p09_row_16 : pack 32 (R07p09_digit 16)=R07p09_rowCode 16 := by decide +kernel

private theorem R07p09_row_17 : pack 32 (R07p09_digit 17)=R07p09_rowCode 17 := by decide +kernel

private theorem R07p09_row_18 : pack 32 (R07p09_digit 18)=R07p09_rowCode 18 := by decide +kernel

private theorem R07p09_row_19 : pack 32 (R07p09_digit 19)=R07p09_rowCode 19 := by decide +kernel

private theorem R07p09_row_20 : pack 32 (R07p09_digit 20)=R07p09_rowCode 20 := by decide +kernel

private theorem R07p09_row_21 : pack 32 (R07p09_digit 21)=R07p09_rowCode 21 := by decide +kernel

theorem R07p09_row_binding : ∀ i : Fin 22,pack 32 (R07p09_digit i)=R07p09_rowCode i := by
  intro i
  fin_cases i
  · exact R07p09_row_00
  · exact R07p09_row_01
  · exact R07p09_row_02
  · exact R07p09_row_03
  · exact R07p09_row_04
  · exact R07p09_row_05
  · exact R07p09_row_06
  · exact R07p09_row_07
  · exact R07p09_row_08
  · exact R07p09_row_09
  · exact R07p09_row_10
  · exact R07p09_row_11
  · exact R07p09_row_12
  · exact R07p09_row_13
  · exact R07p09_row_14
  · exact R07p09_row_15
  · exact R07p09_row_16
  · exact R07p09_row_17
  · exact R07p09_row_18
  · exact R07p09_row_19
  · exact R07p09_row_20
  · exact R07p09_row_21

private theorem R07p09_column_00 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 0)=R07p09_columnCode 0 := by decide +kernel

private theorem R07p09_column_01 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 1)=R07p09_columnCode 1 := by decide +kernel

private theorem R07p09_column_02 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 2)=R07p09_columnCode 2 := by decide +kernel

private theorem R07p09_column_03 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 3)=R07p09_columnCode 3 := by decide +kernel

private theorem R07p09_column_04 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 4)=R07p09_columnCode 4 := by decide +kernel

private theorem R07p09_column_05 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 5)=R07p09_columnCode 5 := by decide +kernel

private theorem R07p09_column_06 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 6)=R07p09_columnCode 6 := by decide +kernel

private theorem R07p09_column_07 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 7)=R07p09_columnCode 7 := by decide +kernel

private theorem R07p09_column_08 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 8)=R07p09_columnCode 8 := by decide +kernel

private theorem R07p09_column_09 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 9)=R07p09_columnCode 9 := by decide +kernel

private theorem R07p09_column_10 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 10)=R07p09_columnCode 10 := by decide +kernel

private theorem R07p09_column_11 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 11)=R07p09_columnCode 11 := by decide +kernel

private theorem R07p09_column_12 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 12)=R07p09_columnCode 12 := by decide +kernel

private theorem R07p09_column_13 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 13)=R07p09_columnCode 13 := by decide +kernel

private theorem R07p09_column_14 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 14)=R07p09_columnCode 14 := by decide +kernel

private theorem R07p09_column_15 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 15)=R07p09_columnCode 15 := by decide +kernel

private theorem R07p09_column_16 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 16)=R07p09_columnCode 16 := by decide +kernel

private theorem R07p09_column_17 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 17)=R07p09_columnCode 17 := by decide +kernel

private theorem R07p09_column_18 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 18)=R07p09_columnCode 18 := by decide +kernel

private theorem R07p09_column_19 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 19)=R07p09_columnCode 19 := by decide +kernel

private theorem R07p09_column_20 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 20)=R07p09_columnCode 20 := by decide +kernel

private theorem R07p09_column_21 : reversePack 32 (fun j : Fin 22 => R07p09_digit j 21)=R07p09_columnCode 21 := by decide +kernel

theorem R07p09_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R07p09_digit j i)=R07p09_columnCode i := by
  intro i
  fin_cases i
  · exact R07p09_column_00
  · exact R07p09_column_01
  · exact R07p09_column_02
  · exact R07p09_column_03
  · exact R07p09_column_04
  · exact R07p09_column_05
  · exact R07p09_column_06
  · exact R07p09_column_07
  · exact R07p09_column_08
  · exact R07p09_column_09
  · exact R07p09_column_10
  · exact R07p09_column_11
  · exact R07p09_column_12
  · exact R07p09_column_13
  · exact R07p09_column_14
  · exact R07p09_column_15
  · exact R07p09_column_16
  · exact R07p09_column_17
  · exact R07p09_column_18
  · exact R07p09_column_19
  · exact R07p09_column_20
  · exact R07p09_column_21

def R07p09_data : PackedData 22 2 32 where
  raw := R07p09_digit
  digit_lt := R07p09_bound
  rowCode := R07p09_rowCode
  columnCode := R07p09_columnCode
  row_binding := R07p09_row_binding
  column_binding := R07p09_column_binding

def R07p10_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3014742
  | 1 => 1983068
  | 2 => 1358530
  | 3 => 957410
  | 4 => 2269325
  | 5 => 3336473
  | 6 => 644301
  | 7 => 2638707
  | 8 => 3455881
  | 9 => 3341081
  | 10 => 2792383
  | 11 => 1642662
  | 12 => 51816
  | 13 => 1824924
  | 14 => 3821815
  | 15 => 2017900
  | 16 => 3228530
  | 17 => 957122
  | 18 => 446634
  | 19 => 574034
  | 20 => 2097152
  | 21 => 3416064
  | _ => 0

def R07p10_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1180592782936669945856
  | 1 => 40891917029093607283133285377
  | 2 => 38996454126519992713249
  | 3 => 1237977856264815068985688096
  | 4 => 39615291400438053409449312289
  | 5 => 1239187925818554814539268096
  | 6 => 39654014769855856774150652961
  | 7 => 1276626883035313070832387072
  | 8 => 1208925820776847358590976
  | 9 => 39654013589265398239456166944
  | 10 => 1073741824
  | 11 => 38723443207102926602404864
  | 12 => 1276626883035348255203427328
  | 13 => 40564819207303340884178420892672
  | 14 => 40853269219807092247283892256
  | 15 => 40890744739624651999348294656
  | 16 => 1208962749131574686515200
  | 17 => 1276664661931181314795405345
  | 18 => 40566095870747785760359665665057
  | 19 => 39652805879813963484714008609
  | 20 => 40564820455225613499426605630496
  | 21 => 41832471017637982646955976687617
  | _ => 0

def R07p10_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1307303404890521101384228570113
  | 1 => 40890744702730001701391074336
  | 2 => 1267650639188906968860747399200
  | 3 => 1267651848151620070537830630400
  | 4 => 40605671229780350018784171393025
  | 5 => 40566095833005748511485264396321
  | 6 => 40605671267559317944657604772864
  | 7 => 41832509739900595804797518480385
  | 8 => 40566057148561265420723703283745
  | 9 => 40566095833006901468174243332129
  | 10 => 41873361724598674272680433157121
  | 11 => 1307265891591772840824466834464
  | 12 => 1239186745190905301182709760
  | 13 => 40890708103237999042420016160
  | 14 => 41872123822300273219844048946209
  | 15 => 40853268002323074097955767328
  | 16 => 1267690532597254956903049461793
  | 17 => 1267650639188906967761236820992
  | 18 => 1268889750373926052337994989568
  | 19 => 1267689323634541854127495840768
  | 20 => 1
  | 21 => 1099511660577
  | _ => 0

def R07p10_digit (i j : Fin 22) : ℕ := packedDigit 1 (R07p10_lowColumnCode j) i.val

private theorem R07p10_bound_00 : ∀ j : Fin 22,R07p10_digit 0 j<2 := by decide +kernel

private theorem R07p10_bound_01 : ∀ j : Fin 22,R07p10_digit 1 j<2 := by decide +kernel

private theorem R07p10_bound_02 : ∀ j : Fin 22,R07p10_digit 2 j<2 := by decide +kernel

private theorem R07p10_bound_03 : ∀ j : Fin 22,R07p10_digit 3 j<2 := by decide +kernel

private theorem R07p10_bound_04 : ∀ j : Fin 22,R07p10_digit 4 j<2 := by decide +kernel

private theorem R07p10_bound_05 : ∀ j : Fin 22,R07p10_digit 5 j<2 := by decide +kernel

private theorem R07p10_bound_06 : ∀ j : Fin 22,R07p10_digit 6 j<2 := by decide +kernel

private theorem R07p10_bound_07 : ∀ j : Fin 22,R07p10_digit 7 j<2 := by decide +kernel

private theorem R07p10_bound_08 : ∀ j : Fin 22,R07p10_digit 8 j<2 := by decide +kernel

private theorem R07p10_bound_09 : ∀ j : Fin 22,R07p10_digit 9 j<2 := by decide +kernel

private theorem R07p10_bound_10 : ∀ j : Fin 22,R07p10_digit 10 j<2 := by decide +kernel

private theorem R07p10_bound_11 : ∀ j : Fin 22,R07p10_digit 11 j<2 := by decide +kernel

private theorem R07p10_bound_12 : ∀ j : Fin 22,R07p10_digit 12 j<2 := by decide +kernel

private theorem R07p10_bound_13 : ∀ j : Fin 22,R07p10_digit 13 j<2 := by decide +kernel

private theorem R07p10_bound_14 : ∀ j : Fin 22,R07p10_digit 14 j<2 := by decide +kernel

private theorem R07p10_bound_15 : ∀ j : Fin 22,R07p10_digit 15 j<2 := by decide +kernel

private theorem R07p10_bound_16 : ∀ j : Fin 22,R07p10_digit 16 j<2 := by decide +kernel

private theorem R07p10_bound_17 : ∀ j : Fin 22,R07p10_digit 17 j<2 := by decide +kernel

private theorem R07p10_bound_18 : ∀ j : Fin 22,R07p10_digit 18 j<2 := by decide +kernel

private theorem R07p10_bound_19 : ∀ j : Fin 22,R07p10_digit 19 j<2 := by decide +kernel

private theorem R07p10_bound_20 : ∀ j : Fin 22,R07p10_digit 20 j<2 := by decide +kernel

private theorem R07p10_bound_21 : ∀ j : Fin 22,R07p10_digit 21 j<2 := by decide +kernel

theorem R07p10_bound : ∀ i j : Fin 22,R07p10_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R07p10_bound_00 j
  · exact R07p10_bound_01 j
  · exact R07p10_bound_02 j
  · exact R07p10_bound_03 j
  · exact R07p10_bound_04 j
  · exact R07p10_bound_05 j
  · exact R07p10_bound_06 j
  · exact R07p10_bound_07 j
  · exact R07p10_bound_08 j
  · exact R07p10_bound_09 j
  · exact R07p10_bound_10 j
  · exact R07p10_bound_11 j
  · exact R07p10_bound_12 j
  · exact R07p10_bound_13 j
  · exact R07p10_bound_14 j
  · exact R07p10_bound_15 j
  · exact R07p10_bound_16 j
  · exact R07p10_bound_17 j
  · exact R07p10_bound_18 j
  · exact R07p10_bound_19 j
  · exact R07p10_bound_20 j
  · exact R07p10_bound_21 j

private theorem R07p10_row_00 : pack 32 (R07p10_digit 0)=R07p10_rowCode 0 := by decide +kernel

private theorem R07p10_row_01 : pack 32 (R07p10_digit 1)=R07p10_rowCode 1 := by decide +kernel

private theorem R07p10_row_02 : pack 32 (R07p10_digit 2)=R07p10_rowCode 2 := by decide +kernel

private theorem R07p10_row_03 : pack 32 (R07p10_digit 3)=R07p10_rowCode 3 := by decide +kernel

private theorem R07p10_row_04 : pack 32 (R07p10_digit 4)=R07p10_rowCode 4 := by decide +kernel

private theorem R07p10_row_05 : pack 32 (R07p10_digit 5)=R07p10_rowCode 5 := by decide +kernel

private theorem R07p10_row_06 : pack 32 (R07p10_digit 6)=R07p10_rowCode 6 := by decide +kernel

private theorem R07p10_row_07 : pack 32 (R07p10_digit 7)=R07p10_rowCode 7 := by decide +kernel

private theorem R07p10_row_08 : pack 32 (R07p10_digit 8)=R07p10_rowCode 8 := by decide +kernel

private theorem R07p10_row_09 : pack 32 (R07p10_digit 9)=R07p10_rowCode 9 := by decide +kernel

private theorem R07p10_row_10 : pack 32 (R07p10_digit 10)=R07p10_rowCode 10 := by decide +kernel

private theorem R07p10_row_11 : pack 32 (R07p10_digit 11)=R07p10_rowCode 11 := by decide +kernel

private theorem R07p10_row_12 : pack 32 (R07p10_digit 12)=R07p10_rowCode 12 := by decide +kernel

private theorem R07p10_row_13 : pack 32 (R07p10_digit 13)=R07p10_rowCode 13 := by decide +kernel

private theorem R07p10_row_14 : pack 32 (R07p10_digit 14)=R07p10_rowCode 14 := by decide +kernel

private theorem R07p10_row_15 : pack 32 (R07p10_digit 15)=R07p10_rowCode 15 := by decide +kernel

private theorem R07p10_row_16 : pack 32 (R07p10_digit 16)=R07p10_rowCode 16 := by decide +kernel

private theorem R07p10_row_17 : pack 32 (R07p10_digit 17)=R07p10_rowCode 17 := by decide +kernel

private theorem R07p10_row_18 : pack 32 (R07p10_digit 18)=R07p10_rowCode 18 := by decide +kernel

private theorem R07p10_row_19 : pack 32 (R07p10_digit 19)=R07p10_rowCode 19 := by decide +kernel

private theorem R07p10_row_20 : pack 32 (R07p10_digit 20)=R07p10_rowCode 20 := by decide +kernel

private theorem R07p10_row_21 : pack 32 (R07p10_digit 21)=R07p10_rowCode 21 := by decide +kernel

theorem R07p10_row_binding : ∀ i : Fin 22,pack 32 (R07p10_digit i)=R07p10_rowCode i := by
  intro i
  fin_cases i
  · exact R07p10_row_00
  · exact R07p10_row_01
  · exact R07p10_row_02
  · exact R07p10_row_03
  · exact R07p10_row_04
  · exact R07p10_row_05
  · exact R07p10_row_06
  · exact R07p10_row_07
  · exact R07p10_row_08
  · exact R07p10_row_09
  · exact R07p10_row_10
  · exact R07p10_row_11
  · exact R07p10_row_12
  · exact R07p10_row_13
  · exact R07p10_row_14
  · exact R07p10_row_15
  · exact R07p10_row_16
  · exact R07p10_row_17
  · exact R07p10_row_18
  · exact R07p10_row_19
  · exact R07p10_row_20
  · exact R07p10_row_21

private theorem R07p10_column_00 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 0)=R07p10_columnCode 0 := by decide +kernel

private theorem R07p10_column_01 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 1)=R07p10_columnCode 1 := by decide +kernel

private theorem R07p10_column_02 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 2)=R07p10_columnCode 2 := by decide +kernel

private theorem R07p10_column_03 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 3)=R07p10_columnCode 3 := by decide +kernel

private theorem R07p10_column_04 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 4)=R07p10_columnCode 4 := by decide +kernel

private theorem R07p10_column_05 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 5)=R07p10_columnCode 5 := by decide +kernel

private theorem R07p10_column_06 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 6)=R07p10_columnCode 6 := by decide +kernel

private theorem R07p10_column_07 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 7)=R07p10_columnCode 7 := by decide +kernel

private theorem R07p10_column_08 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 8)=R07p10_columnCode 8 := by decide +kernel

private theorem R07p10_column_09 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 9)=R07p10_columnCode 9 := by decide +kernel

private theorem R07p10_column_10 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 10)=R07p10_columnCode 10 := by decide +kernel

private theorem R07p10_column_11 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 11)=R07p10_columnCode 11 := by decide +kernel

private theorem R07p10_column_12 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 12)=R07p10_columnCode 12 := by decide +kernel

private theorem R07p10_column_13 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 13)=R07p10_columnCode 13 := by decide +kernel

private theorem R07p10_column_14 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 14)=R07p10_columnCode 14 := by decide +kernel

private theorem R07p10_column_15 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 15)=R07p10_columnCode 15 := by decide +kernel

private theorem R07p10_column_16 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 16)=R07p10_columnCode 16 := by decide +kernel

private theorem R07p10_column_17 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 17)=R07p10_columnCode 17 := by decide +kernel

private theorem R07p10_column_18 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 18)=R07p10_columnCode 18 := by decide +kernel

private theorem R07p10_column_19 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 19)=R07p10_columnCode 19 := by decide +kernel

private theorem R07p10_column_20 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 20)=R07p10_columnCode 20 := by decide +kernel

private theorem R07p10_column_21 : reversePack 32 (fun j : Fin 22 => R07p10_digit j 21)=R07p10_columnCode 21 := by decide +kernel

theorem R07p10_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R07p10_digit j i)=R07p10_columnCode i := by
  intro i
  fin_cases i
  · exact R07p10_column_00
  · exact R07p10_column_01
  · exact R07p10_column_02
  · exact R07p10_column_03
  · exact R07p10_column_04
  · exact R07p10_column_05
  · exact R07p10_column_06
  · exact R07p10_column_07
  · exact R07p10_column_08
  · exact R07p10_column_09
  · exact R07p10_column_10
  · exact R07p10_column_11
  · exact R07p10_column_12
  · exact R07p10_column_13
  · exact R07p10_column_14
  · exact R07p10_column_15
  · exact R07p10_column_16
  · exact R07p10_column_17
  · exact R07p10_column_18
  · exact R07p10_column_19
  · exact R07p10_column_20
  · exact R07p10_column_21

def R07p10_data : PackedData 22 2 32 where
  raw := R07p10_digit
  digit_lt := R07p10_bound
  rowCode := R07p10_rowCode
  columnCode := R07p10_columnCode
  row_binding := R07p10_row_binding
  column_binding := R07p10_column_binding

def R07p11_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1860467
  | 1 => 2777692
  | 2 => 2892153
  | 3 => 2777686
  | 4 => 7139
  | 5 => 3814360
  | 6 => 415888
  | 7 => 3539372
  | 8 => 3814136
  | 9 => 409891
  | 10 => 3370511
  | 11 => 412451
  | 12 => 414499
  | 13 => 1631023
  | 14 => 2875404
  | 15 => 3433042
  | 16 => 3416064
  | 17 => 2727948
  | 18 => 3424783
  | 19 => 3990098
  | 20 => 893216
  | 21 => 2097152
  | _ => 0

def R07p11_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1237940077368979808224019457
  | 1 => 40852059113433011562157735937
  | 2 => 1276626882999283207586742304
  | 3 => 1276626882999284307131892768
  | 4 => 39614119036064032854552642593
  | 5 => 1267650600266311876263992624129
  | 6 => 39614119036064032853479949345
  | 7 => 1134979710976
  | 8 => 1267650600266311875164514550785
  | 9 => 40852059113432977477330829345
  | 10 => 1125899906842624
  | 11 => 37154698000596992
  | 12 => 1152922605226819584
  | 13 => 1307304615033826951877684659233
  | 14 => 40852060294024632280641732641
  | 15 => 1307303368329074347291896184832
  | 16 => 1267689287035049816247611949056
  | 17 => 1181781733238294741024
  | 18 => 1308503868230587413676142101505
  | 19 => 1307303368329074348391441400865
  | 20 => 40853268038063641839238381569
  | 21 => 40605711162111330290437323785248
  | _ => 0

def R07p11_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41832509739900595805897030140960
  | 1 => 40890744702730002800902669313
  | 2 => 40566097079710498863136259474433
  | 3 => 1307303404891674024022706750465
  | 4 => 41832471055454960918431258378240
  | 5 => 1276664663082978018973451297
  | 6 => 38686806820449969641652224
  | 7 => 40853231439722272565677293601
  | 8 => 1277873552009104500729054241
  | 9 => 41832471016494283352202160406528
  | 10 => 41873321828829177875798315499553
  | 11 => 41832471016495437399606674096128
  | 12 => 41832471016495436308891139342336
  | 13 => 41873323037791853823879022642208
  | 14 => 40852021296417550206650811393
  | 15 => 1267689323634541855225933758497
  | 16 => 1099511660577
  | 17 => 40852021296417550172290024449
  | 18 => 41873321828829140720001843494945
  | 19 => 1267689323634541855227007501345
  | 20 => 1208962713103877212767232
  | 21 => 1
  | _ => 0

def R07p11_digit (i j : Fin 22) : ℕ := packedDigit 1 (R07p11_lowColumnCode j) i.val

private theorem R07p11_bound_00 : ∀ j : Fin 22,R07p11_digit 0 j<2 := by decide +kernel

private theorem R07p11_bound_01 : ∀ j : Fin 22,R07p11_digit 1 j<2 := by decide +kernel

private theorem R07p11_bound_02 : ∀ j : Fin 22,R07p11_digit 2 j<2 := by decide +kernel

private theorem R07p11_bound_03 : ∀ j : Fin 22,R07p11_digit 3 j<2 := by decide +kernel

private theorem R07p11_bound_04 : ∀ j : Fin 22,R07p11_digit 4 j<2 := by decide +kernel

private theorem R07p11_bound_05 : ∀ j : Fin 22,R07p11_digit 5 j<2 := by decide +kernel

private theorem R07p11_bound_06 : ∀ j : Fin 22,R07p11_digit 6 j<2 := by decide +kernel

private theorem R07p11_bound_07 : ∀ j : Fin 22,R07p11_digit 7 j<2 := by decide +kernel

private theorem R07p11_bound_08 : ∀ j : Fin 22,R07p11_digit 8 j<2 := by decide +kernel

private theorem R07p11_bound_09 : ∀ j : Fin 22,R07p11_digit 9 j<2 := by decide +kernel

private theorem R07p11_bound_10 : ∀ j : Fin 22,R07p11_digit 10 j<2 := by decide +kernel

private theorem R07p11_bound_11 : ∀ j : Fin 22,R07p11_digit 11 j<2 := by decide +kernel

private theorem R07p11_bound_12 : ∀ j : Fin 22,R07p11_digit 12 j<2 := by decide +kernel

private theorem R07p11_bound_13 : ∀ j : Fin 22,R07p11_digit 13 j<2 := by decide +kernel

private theorem R07p11_bound_14 : ∀ j : Fin 22,R07p11_digit 14 j<2 := by decide +kernel

private theorem R07p11_bound_15 : ∀ j : Fin 22,R07p11_digit 15 j<2 := by decide +kernel

private theorem R07p11_bound_16 : ∀ j : Fin 22,R07p11_digit 16 j<2 := by decide +kernel

private theorem R07p11_bound_17 : ∀ j : Fin 22,R07p11_digit 17 j<2 := by decide +kernel

private theorem R07p11_bound_18 : ∀ j : Fin 22,R07p11_digit 18 j<2 := by decide +kernel

private theorem R07p11_bound_19 : ∀ j : Fin 22,R07p11_digit 19 j<2 := by decide +kernel

private theorem R07p11_bound_20 : ∀ j : Fin 22,R07p11_digit 20 j<2 := by decide +kernel

private theorem R07p11_bound_21 : ∀ j : Fin 22,R07p11_digit 21 j<2 := by decide +kernel

theorem R07p11_bound : ∀ i j : Fin 22,R07p11_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R07p11_bound_00 j
  · exact R07p11_bound_01 j
  · exact R07p11_bound_02 j
  · exact R07p11_bound_03 j
  · exact R07p11_bound_04 j
  · exact R07p11_bound_05 j
  · exact R07p11_bound_06 j
  · exact R07p11_bound_07 j
  · exact R07p11_bound_08 j
  · exact R07p11_bound_09 j
  · exact R07p11_bound_10 j
  · exact R07p11_bound_11 j
  · exact R07p11_bound_12 j
  · exact R07p11_bound_13 j
  · exact R07p11_bound_14 j
  · exact R07p11_bound_15 j
  · exact R07p11_bound_16 j
  · exact R07p11_bound_17 j
  · exact R07p11_bound_18 j
  · exact R07p11_bound_19 j
  · exact R07p11_bound_20 j
  · exact R07p11_bound_21 j

private theorem R07p11_row_00 : pack 32 (R07p11_digit 0)=R07p11_rowCode 0 := by decide +kernel

private theorem R07p11_row_01 : pack 32 (R07p11_digit 1)=R07p11_rowCode 1 := by decide +kernel

private theorem R07p11_row_02 : pack 32 (R07p11_digit 2)=R07p11_rowCode 2 := by decide +kernel

private theorem R07p11_row_03 : pack 32 (R07p11_digit 3)=R07p11_rowCode 3 := by decide +kernel

private theorem R07p11_row_04 : pack 32 (R07p11_digit 4)=R07p11_rowCode 4 := by decide +kernel

private theorem R07p11_row_05 : pack 32 (R07p11_digit 5)=R07p11_rowCode 5 := by decide +kernel

private theorem R07p11_row_06 : pack 32 (R07p11_digit 6)=R07p11_rowCode 6 := by decide +kernel

private theorem R07p11_row_07 : pack 32 (R07p11_digit 7)=R07p11_rowCode 7 := by decide +kernel

private theorem R07p11_row_08 : pack 32 (R07p11_digit 8)=R07p11_rowCode 8 := by decide +kernel

private theorem R07p11_row_09 : pack 32 (R07p11_digit 9)=R07p11_rowCode 9 := by decide +kernel

private theorem R07p11_row_10 : pack 32 (R07p11_digit 10)=R07p11_rowCode 10 := by decide +kernel

private theorem R07p11_row_11 : pack 32 (R07p11_digit 11)=R07p11_rowCode 11 := by decide +kernel

private theorem R07p11_row_12 : pack 32 (R07p11_digit 12)=R07p11_rowCode 12 := by decide +kernel

private theorem R07p11_row_13 : pack 32 (R07p11_digit 13)=R07p11_rowCode 13 := by decide +kernel

private theorem R07p11_row_14 : pack 32 (R07p11_digit 14)=R07p11_rowCode 14 := by decide +kernel

private theorem R07p11_row_15 : pack 32 (R07p11_digit 15)=R07p11_rowCode 15 := by decide +kernel

private theorem R07p11_row_16 : pack 32 (R07p11_digit 16)=R07p11_rowCode 16 := by decide +kernel

private theorem R07p11_row_17 : pack 32 (R07p11_digit 17)=R07p11_rowCode 17 := by decide +kernel

private theorem R07p11_row_18 : pack 32 (R07p11_digit 18)=R07p11_rowCode 18 := by decide +kernel

private theorem R07p11_row_19 : pack 32 (R07p11_digit 19)=R07p11_rowCode 19 := by decide +kernel

private theorem R07p11_row_20 : pack 32 (R07p11_digit 20)=R07p11_rowCode 20 := by decide +kernel

private theorem R07p11_row_21 : pack 32 (R07p11_digit 21)=R07p11_rowCode 21 := by decide +kernel

theorem R07p11_row_binding : ∀ i : Fin 22,pack 32 (R07p11_digit i)=R07p11_rowCode i := by
  intro i
  fin_cases i
  · exact R07p11_row_00
  · exact R07p11_row_01
  · exact R07p11_row_02
  · exact R07p11_row_03
  · exact R07p11_row_04
  · exact R07p11_row_05
  · exact R07p11_row_06
  · exact R07p11_row_07
  · exact R07p11_row_08
  · exact R07p11_row_09
  · exact R07p11_row_10
  · exact R07p11_row_11
  · exact R07p11_row_12
  · exact R07p11_row_13
  · exact R07p11_row_14
  · exact R07p11_row_15
  · exact R07p11_row_16
  · exact R07p11_row_17
  · exact R07p11_row_18
  · exact R07p11_row_19
  · exact R07p11_row_20
  · exact R07p11_row_21

private theorem R07p11_column_00 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 0)=R07p11_columnCode 0 := by decide +kernel

private theorem R07p11_column_01 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 1)=R07p11_columnCode 1 := by decide +kernel

private theorem R07p11_column_02 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 2)=R07p11_columnCode 2 := by decide +kernel

private theorem R07p11_column_03 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 3)=R07p11_columnCode 3 := by decide +kernel

private theorem R07p11_column_04 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 4)=R07p11_columnCode 4 := by decide +kernel

private theorem R07p11_column_05 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 5)=R07p11_columnCode 5 := by decide +kernel

private theorem R07p11_column_06 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 6)=R07p11_columnCode 6 := by decide +kernel

private theorem R07p11_column_07 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 7)=R07p11_columnCode 7 := by decide +kernel

private theorem R07p11_column_08 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 8)=R07p11_columnCode 8 := by decide +kernel

private theorem R07p11_column_09 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 9)=R07p11_columnCode 9 := by decide +kernel

private theorem R07p11_column_10 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 10)=R07p11_columnCode 10 := by decide +kernel

private theorem R07p11_column_11 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 11)=R07p11_columnCode 11 := by decide +kernel

private theorem R07p11_column_12 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 12)=R07p11_columnCode 12 := by decide +kernel

private theorem R07p11_column_13 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 13)=R07p11_columnCode 13 := by decide +kernel

private theorem R07p11_column_14 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 14)=R07p11_columnCode 14 := by decide +kernel

private theorem R07p11_column_15 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 15)=R07p11_columnCode 15 := by decide +kernel

private theorem R07p11_column_16 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 16)=R07p11_columnCode 16 := by decide +kernel

private theorem R07p11_column_17 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 17)=R07p11_columnCode 17 := by decide +kernel

private theorem R07p11_column_18 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 18)=R07p11_columnCode 18 := by decide +kernel

private theorem R07p11_column_19 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 19)=R07p11_columnCode 19 := by decide +kernel

private theorem R07p11_column_20 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 20)=R07p11_columnCode 20 := by decide +kernel

private theorem R07p11_column_21 : reversePack 32 (fun j : Fin 22 => R07p11_digit j 21)=R07p11_columnCode 21 := by decide +kernel

theorem R07p11_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R07p11_digit j i)=R07p11_columnCode i := by
  intro i
  fin_cases i
  · exact R07p11_column_00
  · exact R07p11_column_01
  · exact R07p11_column_02
  · exact R07p11_column_03
  · exact R07p11_column_04
  · exact R07p11_column_05
  · exact R07p11_column_06
  · exact R07p11_column_07
  · exact R07p11_column_08
  · exact R07p11_column_09
  · exact R07p11_column_10
  · exact R07p11_column_11
  · exact R07p11_column_12
  · exact R07p11_column_13
  · exact R07p11_column_14
  · exact R07p11_column_15
  · exact R07p11_column_16
  · exact R07p11_column_17
  · exact R07p11_column_18
  · exact R07p11_column_19
  · exact R07p11_column_20
  · exact R07p11_column_21

def R07p11_data : PackedData 22 2 32 where
  raw := R07p11_digit
  digit_lt := R07p11_bound
  rowCode := R07p11_rowCode
  columnCode := R07p11_columnCode
  row_binding := R07p11_row_binding
  column_binding := R07p11_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches06

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches07
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R08p02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1142949
  | 1 => 3271396
  | 2 => 1298432
  | 3 => 400065
  | 4 => 1562088
  | 5 => 3189580
  | 6 => 1477931
  | 7 => 2152648
  | 8 => 1026892
  | 9 => 1392644
  | 10 => 327680
  | 11 => 3162112
  | 12 => 3494784
  | 13 => 1337344
  | 14 => 447136
  | 15 => 3492864
  | 16 => 471184
  | 17 => 230400
  | 18 => 18432
  | 19 => 429568
  | 20 => 1474560
  | 21 => 1220608
  | _ => 0

def R08p02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1073774593
  | 1 => 1073741824
  | 2 => 36283917271073
  | 3 => 1134979710976
  | 4 => 1208925819614629174706176
  | 5 => 1180591620718486093857
  | 6 => 1133906001952
  | 7 => 1210107564156885553676321
  | 8 => 1152922605226819584
  | 9 => 39614082438876712118335340576
  | 10 => 39652804662291699888599072768
  | 11 => 40852059112242901311230607392
  | 12 => 1210107564156885553677313
  | 13 => 40564820416266053951770641563681
  | 14 => 1237979036891337617249928225
  | 15 => 41872122575595521708173959365664
  | 16 => 39932332133229408325469217
  | 17 => 41872123784521341322768740811776
  | 18 => 1307265929408752240434114232320
  | 19 => 1099511627776
  | 20 => 41832469845348584585982892835873
  | 21 => 37780120813293180813344
  | _ => 0

def R08p02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40604434498666884288356137566240
  | 1 => 39615329143629315640012046369
  | 2 => 35219840172064
  | 3 => 40564819246264018414157962444800
  | 4 => 1239187961558030742925115424
  | 5 => 40852059113396948681350971425
  | 6 => 41833708956533605887140699340832
  | 7 => 1237978998810025069184548865
  | 8 => 40852059113396948681385608192
  | 9 => 39614081257132168831165300768
  | 10 => 33587200
  | 11 => 34359738401
  | 12 => 1218638065588202668065
  | 13 => 1127033778241568
  | 14 => 1210107564192070999506944
  | 15 => 37154731319132193
  | 16 => 38686806819325134920253440
  | 17 => 36028798127308800
  | 18 => 1125934266580992
  | 19 => 1190076202607476736
  | 20 => 1074823200
  | 21 => 1100586418208
  | _ => 0

def R08p02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R08p02_lowColumnCode j) i.val

private theorem R08p02_bound_00 : ∀ j : Fin 22,R08p02_digit 0 j<2 := by decide +kernel

private theorem R08p02_bound_01 : ∀ j : Fin 22,R08p02_digit 1 j<2 := by decide +kernel

private theorem R08p02_bound_02 : ∀ j : Fin 22,R08p02_digit 2 j<2 := by decide +kernel

private theorem R08p02_bound_03 : ∀ j : Fin 22,R08p02_digit 3 j<2 := by decide +kernel

private theorem R08p02_bound_04 : ∀ j : Fin 22,R08p02_digit 4 j<2 := by decide +kernel

private theorem R08p02_bound_05 : ∀ j : Fin 22,R08p02_digit 5 j<2 := by decide +kernel

private theorem R08p02_bound_06 : ∀ j : Fin 22,R08p02_digit 6 j<2 := by decide +kernel

private theorem R08p02_bound_07 : ∀ j : Fin 22,R08p02_digit 7 j<2 := by decide +kernel

private theorem R08p02_bound_08 : ∀ j : Fin 22,R08p02_digit 8 j<2 := by decide +kernel

private theorem R08p02_bound_09 : ∀ j : Fin 22,R08p02_digit 9 j<2 := by decide +kernel

private theorem R08p02_bound_10 : ∀ j : Fin 22,R08p02_digit 10 j<2 := by decide +kernel

private theorem R08p02_bound_11 : ∀ j : Fin 22,R08p02_digit 11 j<2 := by decide +kernel

private theorem R08p02_bound_12 : ∀ j : Fin 22,R08p02_digit 12 j<2 := by decide +kernel

private theorem R08p02_bound_13 : ∀ j : Fin 22,R08p02_digit 13 j<2 := by decide +kernel

private theorem R08p02_bound_14 : ∀ j : Fin 22,R08p02_digit 14 j<2 := by decide +kernel

private theorem R08p02_bound_15 : ∀ j : Fin 22,R08p02_digit 15 j<2 := by decide +kernel

private theorem R08p02_bound_16 : ∀ j : Fin 22,R08p02_digit 16 j<2 := by decide +kernel

private theorem R08p02_bound_17 : ∀ j : Fin 22,R08p02_digit 17 j<2 := by decide +kernel

private theorem R08p02_bound_18 : ∀ j : Fin 22,R08p02_digit 18 j<2 := by decide +kernel

private theorem R08p02_bound_19 : ∀ j : Fin 22,R08p02_digit 19 j<2 := by decide +kernel

private theorem R08p02_bound_20 : ∀ j : Fin 22,R08p02_digit 20 j<2 := by decide +kernel

private theorem R08p02_bound_21 : ∀ j : Fin 22,R08p02_digit 21 j<2 := by decide +kernel

theorem R08p02_bound : ∀ i j : Fin 22,R08p02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R08p02_bound_00 j
  · exact R08p02_bound_01 j
  · exact R08p02_bound_02 j
  · exact R08p02_bound_03 j
  · exact R08p02_bound_04 j
  · exact R08p02_bound_05 j
  · exact R08p02_bound_06 j
  · exact R08p02_bound_07 j
  · exact R08p02_bound_08 j
  · exact R08p02_bound_09 j
  · exact R08p02_bound_10 j
  · exact R08p02_bound_11 j
  · exact R08p02_bound_12 j
  · exact R08p02_bound_13 j
  · exact R08p02_bound_14 j
  · exact R08p02_bound_15 j
  · exact R08p02_bound_16 j
  · exact R08p02_bound_17 j
  · exact R08p02_bound_18 j
  · exact R08p02_bound_19 j
  · exact R08p02_bound_20 j
  · exact R08p02_bound_21 j

private theorem R08p02_row_00 : pack 32 (R08p02_digit 0)=R08p02_rowCode 0 := by decide +kernel

private theorem R08p02_row_01 : pack 32 (R08p02_digit 1)=R08p02_rowCode 1 := by decide +kernel

private theorem R08p02_row_02 : pack 32 (R08p02_digit 2)=R08p02_rowCode 2 := by decide +kernel

private theorem R08p02_row_03 : pack 32 (R08p02_digit 3)=R08p02_rowCode 3 := by decide +kernel

private theorem R08p02_row_04 : pack 32 (R08p02_digit 4)=R08p02_rowCode 4 := by decide +kernel

private theorem R08p02_row_05 : pack 32 (R08p02_digit 5)=R08p02_rowCode 5 := by decide +kernel

private theorem R08p02_row_06 : pack 32 (R08p02_digit 6)=R08p02_rowCode 6 := by decide +kernel

private theorem R08p02_row_07 : pack 32 (R08p02_digit 7)=R08p02_rowCode 7 := by decide +kernel

private theorem R08p02_row_08 : pack 32 (R08p02_digit 8)=R08p02_rowCode 8 := by decide +kernel

private theorem R08p02_row_09 : pack 32 (R08p02_digit 9)=R08p02_rowCode 9 := by decide +kernel

private theorem R08p02_row_10 : pack 32 (R08p02_digit 10)=R08p02_rowCode 10 := by decide +kernel

private theorem R08p02_row_11 : pack 32 (R08p02_digit 11)=R08p02_rowCode 11 := by decide +kernel

private theorem R08p02_row_12 : pack 32 (R08p02_digit 12)=R08p02_rowCode 12 := by decide +kernel

private theorem R08p02_row_13 : pack 32 (R08p02_digit 13)=R08p02_rowCode 13 := by decide +kernel

private theorem R08p02_row_14 : pack 32 (R08p02_digit 14)=R08p02_rowCode 14 := by decide +kernel

private theorem R08p02_row_15 : pack 32 (R08p02_digit 15)=R08p02_rowCode 15 := by decide +kernel

private theorem R08p02_row_16 : pack 32 (R08p02_digit 16)=R08p02_rowCode 16 := by decide +kernel

private theorem R08p02_row_17 : pack 32 (R08p02_digit 17)=R08p02_rowCode 17 := by decide +kernel

private theorem R08p02_row_18 : pack 32 (R08p02_digit 18)=R08p02_rowCode 18 := by decide +kernel

private theorem R08p02_row_19 : pack 32 (R08p02_digit 19)=R08p02_rowCode 19 := by decide +kernel

private theorem R08p02_row_20 : pack 32 (R08p02_digit 20)=R08p02_rowCode 20 := by decide +kernel

private theorem R08p02_row_21 : pack 32 (R08p02_digit 21)=R08p02_rowCode 21 := by decide +kernel

theorem R08p02_row_binding : ∀ i : Fin 22,pack 32 (R08p02_digit i)=R08p02_rowCode i := by
  intro i
  fin_cases i
  · exact R08p02_row_00
  · exact R08p02_row_01
  · exact R08p02_row_02
  · exact R08p02_row_03
  · exact R08p02_row_04
  · exact R08p02_row_05
  · exact R08p02_row_06
  · exact R08p02_row_07
  · exact R08p02_row_08
  · exact R08p02_row_09
  · exact R08p02_row_10
  · exact R08p02_row_11
  · exact R08p02_row_12
  · exact R08p02_row_13
  · exact R08p02_row_14
  · exact R08p02_row_15
  · exact R08p02_row_16
  · exact R08p02_row_17
  · exact R08p02_row_18
  · exact R08p02_row_19
  · exact R08p02_row_20
  · exact R08p02_row_21

private theorem R08p02_column_00 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 0)=R08p02_columnCode 0 := by decide +kernel

private theorem R08p02_column_01 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 1)=R08p02_columnCode 1 := by decide +kernel

private theorem R08p02_column_02 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 2)=R08p02_columnCode 2 := by decide +kernel

private theorem R08p02_column_03 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 3)=R08p02_columnCode 3 := by decide +kernel

private theorem R08p02_column_04 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 4)=R08p02_columnCode 4 := by decide +kernel

private theorem R08p02_column_05 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 5)=R08p02_columnCode 5 := by decide +kernel

private theorem R08p02_column_06 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 6)=R08p02_columnCode 6 := by decide +kernel

private theorem R08p02_column_07 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 7)=R08p02_columnCode 7 := by decide +kernel

private theorem R08p02_column_08 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 8)=R08p02_columnCode 8 := by decide +kernel

private theorem R08p02_column_09 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 9)=R08p02_columnCode 9 := by decide +kernel

private theorem R08p02_column_10 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 10)=R08p02_columnCode 10 := by decide +kernel

private theorem R08p02_column_11 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 11)=R08p02_columnCode 11 := by decide +kernel

private theorem R08p02_column_12 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 12)=R08p02_columnCode 12 := by decide +kernel

private theorem R08p02_column_13 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 13)=R08p02_columnCode 13 := by decide +kernel

private theorem R08p02_column_14 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 14)=R08p02_columnCode 14 := by decide +kernel

private theorem R08p02_column_15 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 15)=R08p02_columnCode 15 := by decide +kernel

private theorem R08p02_column_16 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 16)=R08p02_columnCode 16 := by decide +kernel

private theorem R08p02_column_17 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 17)=R08p02_columnCode 17 := by decide +kernel

private theorem R08p02_column_18 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 18)=R08p02_columnCode 18 := by decide +kernel

private theorem R08p02_column_19 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 19)=R08p02_columnCode 19 := by decide +kernel

private theorem R08p02_column_20 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 20)=R08p02_columnCode 20 := by decide +kernel

private theorem R08p02_column_21 : reversePack 32 (fun j : Fin 22 => R08p02_digit j 21)=R08p02_columnCode 21 := by decide +kernel

theorem R08p02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R08p02_digit j i)=R08p02_columnCode i := by
  intro i
  fin_cases i
  · exact R08p02_column_00
  · exact R08p02_column_01
  · exact R08p02_column_02
  · exact R08p02_column_03
  · exact R08p02_column_04
  · exact R08p02_column_05
  · exact R08p02_column_06
  · exact R08p02_column_07
  · exact R08p02_column_08
  · exact R08p02_column_09
  · exact R08p02_column_10
  · exact R08p02_column_11
  · exact R08p02_column_12
  · exact R08p02_column_13
  · exact R08p02_column_14
  · exact R08p02_column_15
  · exact R08p02_column_16
  · exact R08p02_column_17
  · exact R08p02_column_18
  · exact R08p02_column_19
  · exact R08p02_column_20
  · exact R08p02_column_21

def R08p02_data : PackedData 22 2 32 where
  raw := R08p02_digit
  digit_lt := R08p02_bound
  rowCode := R08p02_rowCode
  columnCode := R08p02_columnCode
  row_binding := R08p02_row_binding
  column_binding := R08p02_column_binding

def R08p03_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3439313
  | 1 => 3594868
  | 2 => 465885
  | 3 => 2634683
  | 4 => 3151613
  | 5 => 907507
  | 6 => 1377067
  | 7 => 1458229
  | 8 => 4085212
  | 9 => 3001207
  | 10 => 382395
  | 11 => 575356
  | 12 => 3003639
  | 13 => 1194427
  | 14 => 578524
  | 15 => 1999414
  | 16 => 1052160
  | 17 => 1520571
  | 18 => 599372
  | 19 => 114320
  | 20 => 1220608
  | 21 => 471184
  | _ => 0

def R08p03_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 38685664275238905363596289
  | 1 => 38723443207101828164517888
  | 2 => 1237978999997850569342452768
  | 3 => 1276626883035313070832387072
  | 4 => 40604472013184307769166668006433
  | 5 => 38723443243130659544268832
  | 6 => 1237941221065987577854559265
  | 7 => 40604471975405339842193755505665
  | 8 => 1276626883035348255203427328
  | 9 => 39654014768738999216576168993
  | 10 => 40853230223427241001891135488
  | 11 => 39615290219845306757771428897
  | 12 => 40604471975405339842193755505697
  | 13 => 41873360514491108954743886610433
  | 14 => 1181781733237220966433
  | 15 => 1307264720446075165353986490400
  | 16 => 40605709914227140147689757344768
  | 17 => 41832508530973623269763248555040
  | 18 => 40564857930709654462709119321121
  | 19 => 1237978999997850535015251968
  | 20 => 1267690532596102036498995478561
  | 21 => 1152957788491644961
  | _ => 0

def R08p03_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40564857931890246083425423360033
  | 1 => 39654013589265397141019328545
  | 2 => 40605709953223557119510676799488
  | 3 => 41833747643341540979082191176705
  | 4 => 40605711162112518148889509888033
  | 5 => 41832509741043142176948290094080
  | 6 => 41833708956534721653947339145248
  | 7 => 40604473183112520299488400670752
  | 8 => 40890745919098253043005686817
  | 9 => 41872123821157729099495304627201
  | 10 => 41833747643340424085310558732288
  | 11 => 40891953665479133276076508160
  | 12 => 41872123822300309248642174190593
  | 13 => 41833747643340389183477492219936
  | 14 => 40890745920215145751666230272
  | 15 => 1307304576038561774561922155552
  | 16 => 1190076201532653600
  | 17 => 41833747643341540979082225811488
  | 18 => 40852059112278930072816059392
  | 19 => 38686808009401337525567488
  | 20 => 1100586418208
  | 21 => 38686806819325134920253440
  | _ => 0

def R08p03_digit (i j : Fin 22) : ℕ := packedDigit 1 (R08p03_lowColumnCode j) i.val

private theorem R08p03_bound_00 : ∀ j : Fin 22,R08p03_digit 0 j<2 := by decide +kernel

private theorem R08p03_bound_01 : ∀ j : Fin 22,R08p03_digit 1 j<2 := by decide +kernel

private theorem R08p03_bound_02 : ∀ j : Fin 22,R08p03_digit 2 j<2 := by decide +kernel

private theorem R08p03_bound_03 : ∀ j : Fin 22,R08p03_digit 3 j<2 := by decide +kernel

private theorem R08p03_bound_04 : ∀ j : Fin 22,R08p03_digit 4 j<2 := by decide +kernel

private theorem R08p03_bound_05 : ∀ j : Fin 22,R08p03_digit 5 j<2 := by decide +kernel

private theorem R08p03_bound_06 : ∀ j : Fin 22,R08p03_digit 6 j<2 := by decide +kernel

private theorem R08p03_bound_07 : ∀ j : Fin 22,R08p03_digit 7 j<2 := by decide +kernel

private theorem R08p03_bound_08 : ∀ j : Fin 22,R08p03_digit 8 j<2 := by decide +kernel

private theorem R08p03_bound_09 : ∀ j : Fin 22,R08p03_digit 9 j<2 := by decide +kernel

private theorem R08p03_bound_10 : ∀ j : Fin 22,R08p03_digit 10 j<2 := by decide +kernel

private theorem R08p03_bound_11 : ∀ j : Fin 22,R08p03_digit 11 j<2 := by decide +kernel

private theorem R08p03_bound_12 : ∀ j : Fin 22,R08p03_digit 12 j<2 := by decide +kernel

private theorem R08p03_bound_13 : ∀ j : Fin 22,R08p03_digit 13 j<2 := by decide +kernel

private theorem R08p03_bound_14 : ∀ j : Fin 22,R08p03_digit 14 j<2 := by decide +kernel

private theorem R08p03_bound_15 : ∀ j : Fin 22,R08p03_digit 15 j<2 := by decide +kernel

private theorem R08p03_bound_16 : ∀ j : Fin 22,R08p03_digit 16 j<2 := by decide +kernel

private theorem R08p03_bound_17 : ∀ j : Fin 22,R08p03_digit 17 j<2 := by decide +kernel

private theorem R08p03_bound_18 : ∀ j : Fin 22,R08p03_digit 18 j<2 := by decide +kernel

private theorem R08p03_bound_19 : ∀ j : Fin 22,R08p03_digit 19 j<2 := by decide +kernel

private theorem R08p03_bound_20 : ∀ j : Fin 22,R08p03_digit 20 j<2 := by decide +kernel

private theorem R08p03_bound_21 : ∀ j : Fin 22,R08p03_digit 21 j<2 := by decide +kernel

theorem R08p03_bound : ∀ i j : Fin 22,R08p03_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R08p03_bound_00 j
  · exact R08p03_bound_01 j
  · exact R08p03_bound_02 j
  · exact R08p03_bound_03 j
  · exact R08p03_bound_04 j
  · exact R08p03_bound_05 j
  · exact R08p03_bound_06 j
  · exact R08p03_bound_07 j
  · exact R08p03_bound_08 j
  · exact R08p03_bound_09 j
  · exact R08p03_bound_10 j
  · exact R08p03_bound_11 j
  · exact R08p03_bound_12 j
  · exact R08p03_bound_13 j
  · exact R08p03_bound_14 j
  · exact R08p03_bound_15 j
  · exact R08p03_bound_16 j
  · exact R08p03_bound_17 j
  · exact R08p03_bound_18 j
  · exact R08p03_bound_19 j
  · exact R08p03_bound_20 j
  · exact R08p03_bound_21 j

private theorem R08p03_row_00 : pack 32 (R08p03_digit 0)=R08p03_rowCode 0 := by decide +kernel

private theorem R08p03_row_01 : pack 32 (R08p03_digit 1)=R08p03_rowCode 1 := by decide +kernel

private theorem R08p03_row_02 : pack 32 (R08p03_digit 2)=R08p03_rowCode 2 := by decide +kernel

private theorem R08p03_row_03 : pack 32 (R08p03_digit 3)=R08p03_rowCode 3 := by decide +kernel

private theorem R08p03_row_04 : pack 32 (R08p03_digit 4)=R08p03_rowCode 4 := by decide +kernel

private theorem R08p03_row_05 : pack 32 (R08p03_digit 5)=R08p03_rowCode 5 := by decide +kernel

private theorem R08p03_row_06 : pack 32 (R08p03_digit 6)=R08p03_rowCode 6 := by decide +kernel

private theorem R08p03_row_07 : pack 32 (R08p03_digit 7)=R08p03_rowCode 7 := by decide +kernel

private theorem R08p03_row_08 : pack 32 (R08p03_digit 8)=R08p03_rowCode 8 := by decide +kernel

private theorem R08p03_row_09 : pack 32 (R08p03_digit 9)=R08p03_rowCode 9 := by decide +kernel

private theorem R08p03_row_10 : pack 32 (R08p03_digit 10)=R08p03_rowCode 10 := by decide +kernel

private theorem R08p03_row_11 : pack 32 (R08p03_digit 11)=R08p03_rowCode 11 := by decide +kernel

private theorem R08p03_row_12 : pack 32 (R08p03_digit 12)=R08p03_rowCode 12 := by decide +kernel

private theorem R08p03_row_13 : pack 32 (R08p03_digit 13)=R08p03_rowCode 13 := by decide +kernel

private theorem R08p03_row_14 : pack 32 (R08p03_digit 14)=R08p03_rowCode 14 := by decide +kernel

private theorem R08p03_row_15 : pack 32 (R08p03_digit 15)=R08p03_rowCode 15 := by decide +kernel

private theorem R08p03_row_16 : pack 32 (R08p03_digit 16)=R08p03_rowCode 16 := by decide +kernel

private theorem R08p03_row_17 : pack 32 (R08p03_digit 17)=R08p03_rowCode 17 := by decide +kernel

private theorem R08p03_row_18 : pack 32 (R08p03_digit 18)=R08p03_rowCode 18 := by decide +kernel

private theorem R08p03_row_19 : pack 32 (R08p03_digit 19)=R08p03_rowCode 19 := by decide +kernel

private theorem R08p03_row_20 : pack 32 (R08p03_digit 20)=R08p03_rowCode 20 := by decide +kernel

private theorem R08p03_row_21 : pack 32 (R08p03_digit 21)=R08p03_rowCode 21 := by decide +kernel

theorem R08p03_row_binding : ∀ i : Fin 22,pack 32 (R08p03_digit i)=R08p03_rowCode i := by
  intro i
  fin_cases i
  · exact R08p03_row_00
  · exact R08p03_row_01
  · exact R08p03_row_02
  · exact R08p03_row_03
  · exact R08p03_row_04
  · exact R08p03_row_05
  · exact R08p03_row_06
  · exact R08p03_row_07
  · exact R08p03_row_08
  · exact R08p03_row_09
  · exact R08p03_row_10
  · exact R08p03_row_11
  · exact R08p03_row_12
  · exact R08p03_row_13
  · exact R08p03_row_14
  · exact R08p03_row_15
  · exact R08p03_row_16
  · exact R08p03_row_17
  · exact R08p03_row_18
  · exact R08p03_row_19
  · exact R08p03_row_20
  · exact R08p03_row_21

private theorem R08p03_column_00 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 0)=R08p03_columnCode 0 := by decide +kernel

private theorem R08p03_column_01 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 1)=R08p03_columnCode 1 := by decide +kernel

private theorem R08p03_column_02 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 2)=R08p03_columnCode 2 := by decide +kernel

private theorem R08p03_column_03 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 3)=R08p03_columnCode 3 := by decide +kernel

private theorem R08p03_column_04 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 4)=R08p03_columnCode 4 := by decide +kernel

private theorem R08p03_column_05 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 5)=R08p03_columnCode 5 := by decide +kernel

private theorem R08p03_column_06 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 6)=R08p03_columnCode 6 := by decide +kernel

private theorem R08p03_column_07 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 7)=R08p03_columnCode 7 := by decide +kernel

private theorem R08p03_column_08 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 8)=R08p03_columnCode 8 := by decide +kernel

private theorem R08p03_column_09 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 9)=R08p03_columnCode 9 := by decide +kernel

private theorem R08p03_column_10 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 10)=R08p03_columnCode 10 := by decide +kernel

private theorem R08p03_column_11 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 11)=R08p03_columnCode 11 := by decide +kernel

private theorem R08p03_column_12 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 12)=R08p03_columnCode 12 := by decide +kernel

private theorem R08p03_column_13 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 13)=R08p03_columnCode 13 := by decide +kernel

private theorem R08p03_column_14 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 14)=R08p03_columnCode 14 := by decide +kernel

private theorem R08p03_column_15 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 15)=R08p03_columnCode 15 := by decide +kernel

private theorem R08p03_column_16 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 16)=R08p03_columnCode 16 := by decide +kernel

private theorem R08p03_column_17 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 17)=R08p03_columnCode 17 := by decide +kernel

private theorem R08p03_column_18 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 18)=R08p03_columnCode 18 := by decide +kernel

private theorem R08p03_column_19 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 19)=R08p03_columnCode 19 := by decide +kernel

private theorem R08p03_column_20 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 20)=R08p03_columnCode 20 := by decide +kernel

private theorem R08p03_column_21 : reversePack 32 (fun j : Fin 22 => R08p03_digit j 21)=R08p03_columnCode 21 := by decide +kernel

theorem R08p03_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R08p03_digit j i)=R08p03_columnCode i := by
  intro i
  fin_cases i
  · exact R08p03_column_00
  · exact R08p03_column_01
  · exact R08p03_column_02
  · exact R08p03_column_03
  · exact R08p03_column_04
  · exact R08p03_column_05
  · exact R08p03_column_06
  · exact R08p03_column_07
  · exact R08p03_column_08
  · exact R08p03_column_09
  · exact R08p03_column_10
  · exact R08p03_column_11
  · exact R08p03_column_12
  · exact R08p03_column_13
  · exact R08p03_column_14
  · exact R08p03_column_15
  · exact R08p03_column_16
  · exact R08p03_column_17
  · exact R08p03_column_18
  · exact R08p03_column_19
  · exact R08p03_column_20
  · exact R08p03_column_21

def R08p03_data : PackedData 22 2 32 where
  raw := R08p03_digit
  digit_lt := R08p03_bound
  rowCode := R08p03_rowCode
  columnCode := R08p03_columnCode
  row_binding := R08p03_row_binding
  column_binding := R08p03_column_binding

def R08p04_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1372751
  | 1 => 1463018
  | 2 => 3838907
  | 3 => 1424349
  | 4 => 3184062
  | 5 => 4037369
  | 6 => 1409128
  | 7 => 1458229
  | 8 => 923606
  | 9 => 3001207
  | 10 => 382395
  | 11 => 575356
  | 12 => 3003639
  | 13 => 834524
  | 14 => 578524
  | 15 => 2074727
  | 16 => 953447
  | 17 => 1520571
  | 18 => 599372
  | 19 => 38081
  | 20 => 1220608
  | 21 => 471184
  | _ => 0

def R08p04_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 39654013589265397139978093569
  | 1 => 39932332133229408325469217
  | 2 => 1239187962710953345936293889
  | 3 => 1276626883035311971354313761
  | 4 => 40564857894148243737412734321664
  | 5 => 39932332169257141299840032
  | 6 => 40853269219843122109454778401
  | 7 => 40604471975405339842193755505696
  | 8 => 1276626883035348254130734080
  | 9 => 38686843748842079357273121
  | 10 => 40853230223427241001891135488
  | 11 => 1246741645000918161195008
  | 12 => 40604471975405339842193755505697
  | 13 => 41833746471012908648904276344833
  | 14 => 1181781732137675784225
  | 15 => 1307265929408788268131655123969
  | 16 => 40566095870748939841850147110912
  | 17 => 41832509739862549396245004157984
  | 18 => 40564859139672367565485713162273
  | 19 => 1239187962710953311609029632
  | 20 => 1267689323633388932622923629601
  | 21 => 1152956689013539840
  | _ => 0

def R08p04_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41873321866608072619243962662944
  | 1 => 1268889788154010836798689804320
  | 2 => 41833747643341540977983754339361
  | 3 => 40605709953223557120611261120544
  | 4 => 1308542517294215406178434809889
  | 5 => 40566097080855351077196733121569
  | 6 => 1239186744036857862342869024
  | 7 => 40604473183112520299488400670752
  | 8 => 1307303406109195195735056876544
  | 9 => 41872123821157729099495304627201
  | 10 => 41833747643340424085310558732288
  | 11 => 40891953665479133276076508160
  | 12 => 41872123822300309248642174190593
  | 13 => 40890745920216272716724995072
  | 14 => 40890745920215145751666230272
  | 15 => 41872085135493455022774841017376
  | 16 => 41872085135493491050472314799104
  | 17 => 41833747643341540979082225811488
  | 18 => 40852059112278930072816059392
  | 19 => 40564819246262900395551540379648
  | 20 => 1100586418208
  | 21 => 38686806819325134920253440
  | _ => 0

def R08p04_digit (i j : Fin 22) : ℕ := packedDigit 1 (R08p04_lowColumnCode j) i.val

private theorem R08p04_bound_00 : ∀ j : Fin 22,R08p04_digit 0 j<2 := by decide +kernel

private theorem R08p04_bound_01 : ∀ j : Fin 22,R08p04_digit 1 j<2 := by decide +kernel

private theorem R08p04_bound_02 : ∀ j : Fin 22,R08p04_digit 2 j<2 := by decide +kernel

private theorem R08p04_bound_03 : ∀ j : Fin 22,R08p04_digit 3 j<2 := by decide +kernel

private theorem R08p04_bound_04 : ∀ j : Fin 22,R08p04_digit 4 j<2 := by decide +kernel

private theorem R08p04_bound_05 : ∀ j : Fin 22,R08p04_digit 5 j<2 := by decide +kernel

private theorem R08p04_bound_06 : ∀ j : Fin 22,R08p04_digit 6 j<2 := by decide +kernel

private theorem R08p04_bound_07 : ∀ j : Fin 22,R08p04_digit 7 j<2 := by decide +kernel

private theorem R08p04_bound_08 : ∀ j : Fin 22,R08p04_digit 8 j<2 := by decide +kernel

private theorem R08p04_bound_09 : ∀ j : Fin 22,R08p04_digit 9 j<2 := by decide +kernel

private theorem R08p04_bound_10 : ∀ j : Fin 22,R08p04_digit 10 j<2 := by decide +kernel

private theorem R08p04_bound_11 : ∀ j : Fin 22,R08p04_digit 11 j<2 := by decide +kernel

private theorem R08p04_bound_12 : ∀ j : Fin 22,R08p04_digit 12 j<2 := by decide +kernel

private theorem R08p04_bound_13 : ∀ j : Fin 22,R08p04_digit 13 j<2 := by decide +kernel

private theorem R08p04_bound_14 : ∀ j : Fin 22,R08p04_digit 14 j<2 := by decide +kernel

private theorem R08p04_bound_15 : ∀ j : Fin 22,R08p04_digit 15 j<2 := by decide +kernel

private theorem R08p04_bound_16 : ∀ j : Fin 22,R08p04_digit 16 j<2 := by decide +kernel

private theorem R08p04_bound_17 : ∀ j : Fin 22,R08p04_digit 17 j<2 := by decide +kernel

private theorem R08p04_bound_18 : ∀ j : Fin 22,R08p04_digit 18 j<2 := by decide +kernel

private theorem R08p04_bound_19 : ∀ j : Fin 22,R08p04_digit 19 j<2 := by decide +kernel

private theorem R08p04_bound_20 : ∀ j : Fin 22,R08p04_digit 20 j<2 := by decide +kernel

private theorem R08p04_bound_21 : ∀ j : Fin 22,R08p04_digit 21 j<2 := by decide +kernel

theorem R08p04_bound : ∀ i j : Fin 22,R08p04_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R08p04_bound_00 j
  · exact R08p04_bound_01 j
  · exact R08p04_bound_02 j
  · exact R08p04_bound_03 j
  · exact R08p04_bound_04 j
  · exact R08p04_bound_05 j
  · exact R08p04_bound_06 j
  · exact R08p04_bound_07 j
  · exact R08p04_bound_08 j
  · exact R08p04_bound_09 j
  · exact R08p04_bound_10 j
  · exact R08p04_bound_11 j
  · exact R08p04_bound_12 j
  · exact R08p04_bound_13 j
  · exact R08p04_bound_14 j
  · exact R08p04_bound_15 j
  · exact R08p04_bound_16 j
  · exact R08p04_bound_17 j
  · exact R08p04_bound_18 j
  · exact R08p04_bound_19 j
  · exact R08p04_bound_20 j
  · exact R08p04_bound_21 j

private theorem R08p04_row_00 : pack 32 (R08p04_digit 0)=R08p04_rowCode 0 := by decide +kernel

private theorem R08p04_row_01 : pack 32 (R08p04_digit 1)=R08p04_rowCode 1 := by decide +kernel

private theorem R08p04_row_02 : pack 32 (R08p04_digit 2)=R08p04_rowCode 2 := by decide +kernel

private theorem R08p04_row_03 : pack 32 (R08p04_digit 3)=R08p04_rowCode 3 := by decide +kernel

private theorem R08p04_row_04 : pack 32 (R08p04_digit 4)=R08p04_rowCode 4 := by decide +kernel

private theorem R08p04_row_05 : pack 32 (R08p04_digit 5)=R08p04_rowCode 5 := by decide +kernel

private theorem R08p04_row_06 : pack 32 (R08p04_digit 6)=R08p04_rowCode 6 := by decide +kernel

private theorem R08p04_row_07 : pack 32 (R08p04_digit 7)=R08p04_rowCode 7 := by decide +kernel

private theorem R08p04_row_08 : pack 32 (R08p04_digit 8)=R08p04_rowCode 8 := by decide +kernel

private theorem R08p04_row_09 : pack 32 (R08p04_digit 9)=R08p04_rowCode 9 := by decide +kernel

private theorem R08p04_row_10 : pack 32 (R08p04_digit 10)=R08p04_rowCode 10 := by decide +kernel

private theorem R08p04_row_11 : pack 32 (R08p04_digit 11)=R08p04_rowCode 11 := by decide +kernel

private theorem R08p04_row_12 : pack 32 (R08p04_digit 12)=R08p04_rowCode 12 := by decide +kernel

private theorem R08p04_row_13 : pack 32 (R08p04_digit 13)=R08p04_rowCode 13 := by decide +kernel

private theorem R08p04_row_14 : pack 32 (R08p04_digit 14)=R08p04_rowCode 14 := by decide +kernel

private theorem R08p04_row_15 : pack 32 (R08p04_digit 15)=R08p04_rowCode 15 := by decide +kernel

private theorem R08p04_row_16 : pack 32 (R08p04_digit 16)=R08p04_rowCode 16 := by decide +kernel

private theorem R08p04_row_17 : pack 32 (R08p04_digit 17)=R08p04_rowCode 17 := by decide +kernel

private theorem R08p04_row_18 : pack 32 (R08p04_digit 18)=R08p04_rowCode 18 := by decide +kernel

private theorem R08p04_row_19 : pack 32 (R08p04_digit 19)=R08p04_rowCode 19 := by decide +kernel

private theorem R08p04_row_20 : pack 32 (R08p04_digit 20)=R08p04_rowCode 20 := by decide +kernel

private theorem R08p04_row_21 : pack 32 (R08p04_digit 21)=R08p04_rowCode 21 := by decide +kernel

theorem R08p04_row_binding : ∀ i : Fin 22,pack 32 (R08p04_digit i)=R08p04_rowCode i := by
  intro i
  fin_cases i
  · exact R08p04_row_00
  · exact R08p04_row_01
  · exact R08p04_row_02
  · exact R08p04_row_03
  · exact R08p04_row_04
  · exact R08p04_row_05
  · exact R08p04_row_06
  · exact R08p04_row_07
  · exact R08p04_row_08
  · exact R08p04_row_09
  · exact R08p04_row_10
  · exact R08p04_row_11
  · exact R08p04_row_12
  · exact R08p04_row_13
  · exact R08p04_row_14
  · exact R08p04_row_15
  · exact R08p04_row_16
  · exact R08p04_row_17
  · exact R08p04_row_18
  · exact R08p04_row_19
  · exact R08p04_row_20
  · exact R08p04_row_21

private theorem R08p04_column_00 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 0)=R08p04_columnCode 0 := by decide +kernel

private theorem R08p04_column_01 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 1)=R08p04_columnCode 1 := by decide +kernel

private theorem R08p04_column_02 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 2)=R08p04_columnCode 2 := by decide +kernel

private theorem R08p04_column_03 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 3)=R08p04_columnCode 3 := by decide +kernel

private theorem R08p04_column_04 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 4)=R08p04_columnCode 4 := by decide +kernel

private theorem R08p04_column_05 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 5)=R08p04_columnCode 5 := by decide +kernel

private theorem R08p04_column_06 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 6)=R08p04_columnCode 6 := by decide +kernel

private theorem R08p04_column_07 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 7)=R08p04_columnCode 7 := by decide +kernel

private theorem R08p04_column_08 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 8)=R08p04_columnCode 8 := by decide +kernel

private theorem R08p04_column_09 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 9)=R08p04_columnCode 9 := by decide +kernel

private theorem R08p04_column_10 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 10)=R08p04_columnCode 10 := by decide +kernel

private theorem R08p04_column_11 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 11)=R08p04_columnCode 11 := by decide +kernel

private theorem R08p04_column_12 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 12)=R08p04_columnCode 12 := by decide +kernel

private theorem R08p04_column_13 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 13)=R08p04_columnCode 13 := by decide +kernel

private theorem R08p04_column_14 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 14)=R08p04_columnCode 14 := by decide +kernel

private theorem R08p04_column_15 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 15)=R08p04_columnCode 15 := by decide +kernel

private theorem R08p04_column_16 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 16)=R08p04_columnCode 16 := by decide +kernel

private theorem R08p04_column_17 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 17)=R08p04_columnCode 17 := by decide +kernel

private theorem R08p04_column_18 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 18)=R08p04_columnCode 18 := by decide +kernel

private theorem R08p04_column_19 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 19)=R08p04_columnCode 19 := by decide +kernel

private theorem R08p04_column_20 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 20)=R08p04_columnCode 20 := by decide +kernel

private theorem R08p04_column_21 : reversePack 32 (fun j : Fin 22 => R08p04_digit j 21)=R08p04_columnCode 21 := by decide +kernel

theorem R08p04_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R08p04_digit j i)=R08p04_columnCode i := by
  intro i
  fin_cases i
  · exact R08p04_column_00
  · exact R08p04_column_01
  · exact R08p04_column_02
  · exact R08p04_column_03
  · exact R08p04_column_04
  · exact R08p04_column_05
  · exact R08p04_column_06
  · exact R08p04_column_07
  · exact R08p04_column_08
  · exact R08p04_column_09
  · exact R08p04_column_10
  · exact R08p04_column_11
  · exact R08p04_column_12
  · exact R08p04_column_13
  · exact R08p04_column_14
  · exact R08p04_column_15
  · exact R08p04_column_16
  · exact R08p04_column_17
  · exact R08p04_column_18
  · exact R08p04_column_19
  · exact R08p04_column_20
  · exact R08p04_column_21

def R08p04_data : PackedData 22 2 32 where
  raw := R08p04_digit
  digit_lt := R08p04_bound
  rowCode := R08p04_rowCode
  columnCode := R08p04_columnCode
  row_binding := R08p04_row_binding
  column_binding := R08p04_column_binding

def R08p05_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1142949
  | 1 => 1139322
  | 2 => 1298432
  | 3 => 400065
  | 4 => 2848735
  | 5 => 788859
  | 6 => 1550202
  | 7 => 2191834
  | 8 => 950557
  | 9 => 2369631
  | 10 => 361283
  | 11 => 522
  | 12 => 3439057
  | 13 => 1393233
  | 14 => 447136
  | 15 => 3434065
  | 16 => 471184
  | 17 => 1846326
  | 18 => 90705
  | 19 => 500817
  | 20 => 600118
  | 21 => 1220608
  | _ => 0

def R08p05_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40852059113396983864683954177
  | 1 => 1267689285854494259547059781664
  | 2 => 1267689285854457105914178568193
  | 3 => 36065116370763808
  | 4 => 1308542553893672542259679068192
  | 5 => 1267689287035048690348812402721
  | 6 => 40852059113396982800605806624
  | 7 => 1210107564156885553676289
  | 8 => 1154048539493400576
  | 9 => 1237979035739506794891870240
  | 10 => 39652804662291699888599072768
  | 11 => 1267689285855610026319306326016
  | 12 => 1210107564156885553677313
  | 13 => 41873361761160119900907217354785
  | 14 => 1237979036855273635858875425
  | 15 => 40604433289741065764409178063872
  | 16 => 1308503830487361179280309486625
  | 17 => 40604434498666884253138447008768
  | 18 => 39654014806750507071034130432
  | 19 => 1267689285854457070729840033792
  | 20 => 40564857930746546788638354572321
  | 21 => 37780084819680501432320
  | _ => 0

def R08p05_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40604434498666884288356137566240
  | 1 => 1268928472599646850130041110560
  | 2 => 35219840172064
  | 3 => 40564819246264018414157962444800
  | 4 => 41873360553451821425038363460609
  | 5 => 41833747679938729389433357894656
  | 6 => 1268928472636576367041194262560
  | 7 => 1268927264890159458045462052865
  | 8 => 40605709914262879553248258196480
  | 9 => 41873360552233148456553047687169
  | 10 => 41832469845348548522001500766208
  | 11 => 1268888540268667703276209176576
  | 12 => 40564857931925986650068235616289
  | 13 => 40564857930709653300524255051808
  | 14 => 1210107564192070999506944
  | 15 => 40564857930709689330420752089121
  | 16 => 38686806819325134920253440
  | 17 => 1307304576037446008852677952544
  | 18 => 40564857930709653301623766646784
  | 19 => 40564857930708536408882893848576
  | 20 => 1307304576037409980055692510208
  | 21 => 1100586418208
  | _ => 0

def R08p05_digit (i j : Fin 22) : ℕ := packedDigit 1 (R08p05_lowColumnCode j) i.val

private theorem R08p05_bound_00 : ∀ j : Fin 22,R08p05_digit 0 j<2 := by decide +kernel

private theorem R08p05_bound_01 : ∀ j : Fin 22,R08p05_digit 1 j<2 := by decide +kernel

private theorem R08p05_bound_02 : ∀ j : Fin 22,R08p05_digit 2 j<2 := by decide +kernel

private theorem R08p05_bound_03 : ∀ j : Fin 22,R08p05_digit 3 j<2 := by decide +kernel

private theorem R08p05_bound_04 : ∀ j : Fin 22,R08p05_digit 4 j<2 := by decide +kernel

private theorem R08p05_bound_05 : ∀ j : Fin 22,R08p05_digit 5 j<2 := by decide +kernel

private theorem R08p05_bound_06 : ∀ j : Fin 22,R08p05_digit 6 j<2 := by decide +kernel

private theorem R08p05_bound_07 : ∀ j : Fin 22,R08p05_digit 7 j<2 := by decide +kernel

private theorem R08p05_bound_08 : ∀ j : Fin 22,R08p05_digit 8 j<2 := by decide +kernel

private theorem R08p05_bound_09 : ∀ j : Fin 22,R08p05_digit 9 j<2 := by decide +kernel

private theorem R08p05_bound_10 : ∀ j : Fin 22,R08p05_digit 10 j<2 := by decide +kernel

private theorem R08p05_bound_11 : ∀ j : Fin 22,R08p05_digit 11 j<2 := by decide +kernel

private theorem R08p05_bound_12 : ∀ j : Fin 22,R08p05_digit 12 j<2 := by decide +kernel

private theorem R08p05_bound_13 : ∀ j : Fin 22,R08p05_digit 13 j<2 := by decide +kernel

private theorem R08p05_bound_14 : ∀ j : Fin 22,R08p05_digit 14 j<2 := by decide +kernel

private theorem R08p05_bound_15 : ∀ j : Fin 22,R08p05_digit 15 j<2 := by decide +kernel

private theorem R08p05_bound_16 : ∀ j : Fin 22,R08p05_digit 16 j<2 := by decide +kernel

private theorem R08p05_bound_17 : ∀ j : Fin 22,R08p05_digit 17 j<2 := by decide +kernel

private theorem R08p05_bound_18 : ∀ j : Fin 22,R08p05_digit 18 j<2 := by decide +kernel

private theorem R08p05_bound_19 : ∀ j : Fin 22,R08p05_digit 19 j<2 := by decide +kernel

private theorem R08p05_bound_20 : ∀ j : Fin 22,R08p05_digit 20 j<2 := by decide +kernel

private theorem R08p05_bound_21 : ∀ j : Fin 22,R08p05_digit 21 j<2 := by decide +kernel

theorem R08p05_bound : ∀ i j : Fin 22,R08p05_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R08p05_bound_00 j
  · exact R08p05_bound_01 j
  · exact R08p05_bound_02 j
  · exact R08p05_bound_03 j
  · exact R08p05_bound_04 j
  · exact R08p05_bound_05 j
  · exact R08p05_bound_06 j
  · exact R08p05_bound_07 j
  · exact R08p05_bound_08 j
  · exact R08p05_bound_09 j
  · exact R08p05_bound_10 j
  · exact R08p05_bound_11 j
  · exact R08p05_bound_12 j
  · exact R08p05_bound_13 j
  · exact R08p05_bound_14 j
  · exact R08p05_bound_15 j
  · exact R08p05_bound_16 j
  · exact R08p05_bound_17 j
  · exact R08p05_bound_18 j
  · exact R08p05_bound_19 j
  · exact R08p05_bound_20 j
  · exact R08p05_bound_21 j

private theorem R08p05_row_00 : pack 32 (R08p05_digit 0)=R08p05_rowCode 0 := by decide +kernel

private theorem R08p05_row_01 : pack 32 (R08p05_digit 1)=R08p05_rowCode 1 := by decide +kernel

private theorem R08p05_row_02 : pack 32 (R08p05_digit 2)=R08p05_rowCode 2 := by decide +kernel

private theorem R08p05_row_03 : pack 32 (R08p05_digit 3)=R08p05_rowCode 3 := by decide +kernel

private theorem R08p05_row_04 : pack 32 (R08p05_digit 4)=R08p05_rowCode 4 := by decide +kernel

private theorem R08p05_row_05 : pack 32 (R08p05_digit 5)=R08p05_rowCode 5 := by decide +kernel

private theorem R08p05_row_06 : pack 32 (R08p05_digit 6)=R08p05_rowCode 6 := by decide +kernel

private theorem R08p05_row_07 : pack 32 (R08p05_digit 7)=R08p05_rowCode 7 := by decide +kernel

private theorem R08p05_row_08 : pack 32 (R08p05_digit 8)=R08p05_rowCode 8 := by decide +kernel

private theorem R08p05_row_09 : pack 32 (R08p05_digit 9)=R08p05_rowCode 9 := by decide +kernel

private theorem R08p05_row_10 : pack 32 (R08p05_digit 10)=R08p05_rowCode 10 := by decide +kernel

private theorem R08p05_row_11 : pack 32 (R08p05_digit 11)=R08p05_rowCode 11 := by decide +kernel

private theorem R08p05_row_12 : pack 32 (R08p05_digit 12)=R08p05_rowCode 12 := by decide +kernel

private theorem R08p05_row_13 : pack 32 (R08p05_digit 13)=R08p05_rowCode 13 := by decide +kernel

private theorem R08p05_row_14 : pack 32 (R08p05_digit 14)=R08p05_rowCode 14 := by decide +kernel

private theorem R08p05_row_15 : pack 32 (R08p05_digit 15)=R08p05_rowCode 15 := by decide +kernel

private theorem R08p05_row_16 : pack 32 (R08p05_digit 16)=R08p05_rowCode 16 := by decide +kernel

private theorem R08p05_row_17 : pack 32 (R08p05_digit 17)=R08p05_rowCode 17 := by decide +kernel

private theorem R08p05_row_18 : pack 32 (R08p05_digit 18)=R08p05_rowCode 18 := by decide +kernel

private theorem R08p05_row_19 : pack 32 (R08p05_digit 19)=R08p05_rowCode 19 := by decide +kernel

private theorem R08p05_row_20 : pack 32 (R08p05_digit 20)=R08p05_rowCode 20 := by decide +kernel

private theorem R08p05_row_21 : pack 32 (R08p05_digit 21)=R08p05_rowCode 21 := by decide +kernel

theorem R08p05_row_binding : ∀ i : Fin 22,pack 32 (R08p05_digit i)=R08p05_rowCode i := by
  intro i
  fin_cases i
  · exact R08p05_row_00
  · exact R08p05_row_01
  · exact R08p05_row_02
  · exact R08p05_row_03
  · exact R08p05_row_04
  · exact R08p05_row_05
  · exact R08p05_row_06
  · exact R08p05_row_07
  · exact R08p05_row_08
  · exact R08p05_row_09
  · exact R08p05_row_10
  · exact R08p05_row_11
  · exact R08p05_row_12
  · exact R08p05_row_13
  · exact R08p05_row_14
  · exact R08p05_row_15
  · exact R08p05_row_16
  · exact R08p05_row_17
  · exact R08p05_row_18
  · exact R08p05_row_19
  · exact R08p05_row_20
  · exact R08p05_row_21

private theorem R08p05_column_00 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 0)=R08p05_columnCode 0 := by decide +kernel

private theorem R08p05_column_01 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 1)=R08p05_columnCode 1 := by decide +kernel

private theorem R08p05_column_02 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 2)=R08p05_columnCode 2 := by decide +kernel

private theorem R08p05_column_03 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 3)=R08p05_columnCode 3 := by decide +kernel

private theorem R08p05_column_04 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 4)=R08p05_columnCode 4 := by decide +kernel

private theorem R08p05_column_05 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 5)=R08p05_columnCode 5 := by decide +kernel

private theorem R08p05_column_06 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 6)=R08p05_columnCode 6 := by decide +kernel

private theorem R08p05_column_07 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 7)=R08p05_columnCode 7 := by decide +kernel

private theorem R08p05_column_08 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 8)=R08p05_columnCode 8 := by decide +kernel

private theorem R08p05_column_09 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 9)=R08p05_columnCode 9 := by decide +kernel

private theorem R08p05_column_10 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 10)=R08p05_columnCode 10 := by decide +kernel

private theorem R08p05_column_11 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 11)=R08p05_columnCode 11 := by decide +kernel

private theorem R08p05_column_12 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 12)=R08p05_columnCode 12 := by decide +kernel

private theorem R08p05_column_13 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 13)=R08p05_columnCode 13 := by decide +kernel

private theorem R08p05_column_14 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 14)=R08p05_columnCode 14 := by decide +kernel

private theorem R08p05_column_15 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 15)=R08p05_columnCode 15 := by decide +kernel

private theorem R08p05_column_16 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 16)=R08p05_columnCode 16 := by decide +kernel

private theorem R08p05_column_17 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 17)=R08p05_columnCode 17 := by decide +kernel

private theorem R08p05_column_18 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 18)=R08p05_columnCode 18 := by decide +kernel

private theorem R08p05_column_19 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 19)=R08p05_columnCode 19 := by decide +kernel

private theorem R08p05_column_20 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 20)=R08p05_columnCode 20 := by decide +kernel

private theorem R08p05_column_21 : reversePack 32 (fun j : Fin 22 => R08p05_digit j 21)=R08p05_columnCode 21 := by decide +kernel

theorem R08p05_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R08p05_digit j i)=R08p05_columnCode i := by
  intro i
  fin_cases i
  · exact R08p05_column_00
  · exact R08p05_column_01
  · exact R08p05_column_02
  · exact R08p05_column_03
  · exact R08p05_column_04
  · exact R08p05_column_05
  · exact R08p05_column_06
  · exact R08p05_column_07
  · exact R08p05_column_08
  · exact R08p05_column_09
  · exact R08p05_column_10
  · exact R08p05_column_11
  · exact R08p05_column_12
  · exact R08p05_column_13
  · exact R08p05_column_14
  · exact R08p05_column_15
  · exact R08p05_column_16
  · exact R08p05_column_17
  · exact R08p05_column_18
  · exact R08p05_column_19
  · exact R08p05_column_20
  · exact R08p05_column_21

def R08p05_data : PackedData 22 2 32 where
  raw := R08p05_digit
  digit_lt := R08p05_bound
  rowCode := R08p05_rowCode
  columnCode := R08p05_columnCode
  row_binding := R08p05_row_binding
  column_binding := R08p05_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches07

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches08
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R08p06_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2177157
  | 1 => 2173530
  | 2 => 996087
  | 3 => 1767478
  | 4 => 1651132
  | 5 => 2369919
  | 6 => 2482457
  | 7 => 2191834
  | 8 => 2531609
  | 9 => 2369631
  | 10 => 361283
  | 11 => 522
  | 12 => 3439057
  | 13 => 1956599
  | 14 => 447136
  | 15 => 1763894
  | 16 => 1026102
  | 17 => 1846326
  | 18 => 90705
  | 19 => 2697270
  | 20 => 600118
  | 21 => 1220608
  | _ => 0

def R08p06_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1237940077332952111822930945
  | 1 => 1307304613853271394076512519200
  | 2 => 1307304613853234239345228022785
  | 3 => 36065116370763808
  | 4 => 1308542553893672542259679101984
  | 5 => 1307304615033825824878267237376
  | 6 => 1237940077332951045597299744
  | 7 => 1218638030403798041601
  | 8 => 1154048539493400576
  | 9 => 1237979035739506793817048096
  | 10 => 38685626227668133590597632
  | 11 => 1307304613854387160849833820193
  | 12 => 1218638030403798074369
  | 13 => 41873361761160119902006762570785
  | 14 => 1237979036855273636931600384
  | 15 => 40564820455225578561346161639424
  | 16 => 1308503830487361179280309486625
  | 17 => 40564820455188683947297761952768
  | 18 => 39895770686475317100413952
  | 19 => 1307304613853234204160822379520
  | 20 => 40564857930746546788637281910784
  | 21 => 39614081258285126620729573409
  | _ => 0

def R08p06_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40604433289741065799592509964289
  | 1 => 1268927263673828361366413508609
  | 2 => 41872123822301426142413841269760
  | 3 => 1307304576037410015275465573408
  | 4 => 40891917065949976983184081952
  | 5 => 41873361761195861559329641496577
  | 6 => 40566095833005747385585390092289
  | 7 => 1268927264890159458045462052865
  | 8 => 40566095833005747385550997848065
  | 9 => 41873360552233148456553047687169
  | 10 => 41832469845348548522001500766208
  | 11 => 1268888540268667703276209176576
  | 12 => 40564857931925986650068235616289
  | 13 => 41872123822301427267249668916256
  | 14 => 1210107564192070999506944
  | 15 => 1307304576038562901595700331552
  | 16 => 1307304576037409980056767333376
  | 17 => 1307304576037446008852677952544
  | 18 => 40564857930709653301623766646784
  | 19 => 1307304576037409980055692510209
  | 20 => 1307304576037409980055692510208
  | 21 => 1100586418208
  | _ => 0

def R08p06_digit (i j : Fin 22) : ℕ := packedDigit 1 (R08p06_lowColumnCode j) i.val

private theorem R08p06_bound_00 : ∀ j : Fin 22,R08p06_digit 0 j<2 := by decide +kernel

private theorem R08p06_bound_01 : ∀ j : Fin 22,R08p06_digit 1 j<2 := by decide +kernel

private theorem R08p06_bound_02 : ∀ j : Fin 22,R08p06_digit 2 j<2 := by decide +kernel

private theorem R08p06_bound_03 : ∀ j : Fin 22,R08p06_digit 3 j<2 := by decide +kernel

private theorem R08p06_bound_04 : ∀ j : Fin 22,R08p06_digit 4 j<2 := by decide +kernel

private theorem R08p06_bound_05 : ∀ j : Fin 22,R08p06_digit 5 j<2 := by decide +kernel

private theorem R08p06_bound_06 : ∀ j : Fin 22,R08p06_digit 6 j<2 := by decide +kernel

private theorem R08p06_bound_07 : ∀ j : Fin 22,R08p06_digit 7 j<2 := by decide +kernel

private theorem R08p06_bound_08 : ∀ j : Fin 22,R08p06_digit 8 j<2 := by decide +kernel

private theorem R08p06_bound_09 : ∀ j : Fin 22,R08p06_digit 9 j<2 := by decide +kernel

private theorem R08p06_bound_10 : ∀ j : Fin 22,R08p06_digit 10 j<2 := by decide +kernel

private theorem R08p06_bound_11 : ∀ j : Fin 22,R08p06_digit 11 j<2 := by decide +kernel

private theorem R08p06_bound_12 : ∀ j : Fin 22,R08p06_digit 12 j<2 := by decide +kernel

private theorem R08p06_bound_13 : ∀ j : Fin 22,R08p06_digit 13 j<2 := by decide +kernel

private theorem R08p06_bound_14 : ∀ j : Fin 22,R08p06_digit 14 j<2 := by decide +kernel

private theorem R08p06_bound_15 : ∀ j : Fin 22,R08p06_digit 15 j<2 := by decide +kernel

private theorem R08p06_bound_16 : ∀ j : Fin 22,R08p06_digit 16 j<2 := by decide +kernel

private theorem R08p06_bound_17 : ∀ j : Fin 22,R08p06_digit 17 j<2 := by decide +kernel

private theorem R08p06_bound_18 : ∀ j : Fin 22,R08p06_digit 18 j<2 := by decide +kernel

private theorem R08p06_bound_19 : ∀ j : Fin 22,R08p06_digit 19 j<2 := by decide +kernel

private theorem R08p06_bound_20 : ∀ j : Fin 22,R08p06_digit 20 j<2 := by decide +kernel

private theorem R08p06_bound_21 : ∀ j : Fin 22,R08p06_digit 21 j<2 := by decide +kernel

theorem R08p06_bound : ∀ i j : Fin 22,R08p06_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R08p06_bound_00 j
  · exact R08p06_bound_01 j
  · exact R08p06_bound_02 j
  · exact R08p06_bound_03 j
  · exact R08p06_bound_04 j
  · exact R08p06_bound_05 j
  · exact R08p06_bound_06 j
  · exact R08p06_bound_07 j
  · exact R08p06_bound_08 j
  · exact R08p06_bound_09 j
  · exact R08p06_bound_10 j
  · exact R08p06_bound_11 j
  · exact R08p06_bound_12 j
  · exact R08p06_bound_13 j
  · exact R08p06_bound_14 j
  · exact R08p06_bound_15 j
  · exact R08p06_bound_16 j
  · exact R08p06_bound_17 j
  · exact R08p06_bound_18 j
  · exact R08p06_bound_19 j
  · exact R08p06_bound_20 j
  · exact R08p06_bound_21 j

private theorem R08p06_row_00 : pack 32 (R08p06_digit 0)=R08p06_rowCode 0 := by decide +kernel

private theorem R08p06_row_01 : pack 32 (R08p06_digit 1)=R08p06_rowCode 1 := by decide +kernel

private theorem R08p06_row_02 : pack 32 (R08p06_digit 2)=R08p06_rowCode 2 := by decide +kernel

private theorem R08p06_row_03 : pack 32 (R08p06_digit 3)=R08p06_rowCode 3 := by decide +kernel

private theorem R08p06_row_04 : pack 32 (R08p06_digit 4)=R08p06_rowCode 4 := by decide +kernel

private theorem R08p06_row_05 : pack 32 (R08p06_digit 5)=R08p06_rowCode 5 := by decide +kernel

private theorem R08p06_row_06 : pack 32 (R08p06_digit 6)=R08p06_rowCode 6 := by decide +kernel

private theorem R08p06_row_07 : pack 32 (R08p06_digit 7)=R08p06_rowCode 7 := by decide +kernel

private theorem R08p06_row_08 : pack 32 (R08p06_digit 8)=R08p06_rowCode 8 := by decide +kernel

private theorem R08p06_row_09 : pack 32 (R08p06_digit 9)=R08p06_rowCode 9 := by decide +kernel

private theorem R08p06_row_10 : pack 32 (R08p06_digit 10)=R08p06_rowCode 10 := by decide +kernel

private theorem R08p06_row_11 : pack 32 (R08p06_digit 11)=R08p06_rowCode 11 := by decide +kernel

private theorem R08p06_row_12 : pack 32 (R08p06_digit 12)=R08p06_rowCode 12 := by decide +kernel

private theorem R08p06_row_13 : pack 32 (R08p06_digit 13)=R08p06_rowCode 13 := by decide +kernel

private theorem R08p06_row_14 : pack 32 (R08p06_digit 14)=R08p06_rowCode 14 := by decide +kernel

private theorem R08p06_row_15 : pack 32 (R08p06_digit 15)=R08p06_rowCode 15 := by decide +kernel

private theorem R08p06_row_16 : pack 32 (R08p06_digit 16)=R08p06_rowCode 16 := by decide +kernel

private theorem R08p06_row_17 : pack 32 (R08p06_digit 17)=R08p06_rowCode 17 := by decide +kernel

private theorem R08p06_row_18 : pack 32 (R08p06_digit 18)=R08p06_rowCode 18 := by decide +kernel

private theorem R08p06_row_19 : pack 32 (R08p06_digit 19)=R08p06_rowCode 19 := by decide +kernel

private theorem R08p06_row_20 : pack 32 (R08p06_digit 20)=R08p06_rowCode 20 := by decide +kernel

private theorem R08p06_row_21 : pack 32 (R08p06_digit 21)=R08p06_rowCode 21 := by decide +kernel

theorem R08p06_row_binding : ∀ i : Fin 22,pack 32 (R08p06_digit i)=R08p06_rowCode i := by
  intro i
  fin_cases i
  · exact R08p06_row_00
  · exact R08p06_row_01
  · exact R08p06_row_02
  · exact R08p06_row_03
  · exact R08p06_row_04
  · exact R08p06_row_05
  · exact R08p06_row_06
  · exact R08p06_row_07
  · exact R08p06_row_08
  · exact R08p06_row_09
  · exact R08p06_row_10
  · exact R08p06_row_11
  · exact R08p06_row_12
  · exact R08p06_row_13
  · exact R08p06_row_14
  · exact R08p06_row_15
  · exact R08p06_row_16
  · exact R08p06_row_17
  · exact R08p06_row_18
  · exact R08p06_row_19
  · exact R08p06_row_20
  · exact R08p06_row_21

private theorem R08p06_column_00 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 0)=R08p06_columnCode 0 := by decide +kernel

private theorem R08p06_column_01 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 1)=R08p06_columnCode 1 := by decide +kernel

private theorem R08p06_column_02 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 2)=R08p06_columnCode 2 := by decide +kernel

private theorem R08p06_column_03 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 3)=R08p06_columnCode 3 := by decide +kernel

private theorem R08p06_column_04 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 4)=R08p06_columnCode 4 := by decide +kernel

private theorem R08p06_column_05 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 5)=R08p06_columnCode 5 := by decide +kernel

private theorem R08p06_column_06 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 6)=R08p06_columnCode 6 := by decide +kernel

private theorem R08p06_column_07 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 7)=R08p06_columnCode 7 := by decide +kernel

private theorem R08p06_column_08 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 8)=R08p06_columnCode 8 := by decide +kernel

private theorem R08p06_column_09 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 9)=R08p06_columnCode 9 := by decide +kernel

private theorem R08p06_column_10 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 10)=R08p06_columnCode 10 := by decide +kernel

private theorem R08p06_column_11 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 11)=R08p06_columnCode 11 := by decide +kernel

private theorem R08p06_column_12 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 12)=R08p06_columnCode 12 := by decide +kernel

private theorem R08p06_column_13 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 13)=R08p06_columnCode 13 := by decide +kernel

private theorem R08p06_column_14 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 14)=R08p06_columnCode 14 := by decide +kernel

private theorem R08p06_column_15 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 15)=R08p06_columnCode 15 := by decide +kernel

private theorem R08p06_column_16 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 16)=R08p06_columnCode 16 := by decide +kernel

private theorem R08p06_column_17 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 17)=R08p06_columnCode 17 := by decide +kernel

private theorem R08p06_column_18 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 18)=R08p06_columnCode 18 := by decide +kernel

private theorem R08p06_column_19 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 19)=R08p06_columnCode 19 := by decide +kernel

private theorem R08p06_column_20 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 20)=R08p06_columnCode 20 := by decide +kernel

private theorem R08p06_column_21 : reversePack 32 (fun j : Fin 22 => R08p06_digit j 21)=R08p06_columnCode 21 := by decide +kernel

theorem R08p06_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R08p06_digit j i)=R08p06_columnCode i := by
  intro i
  fin_cases i
  · exact R08p06_column_00
  · exact R08p06_column_01
  · exact R08p06_column_02
  · exact R08p06_column_03
  · exact R08p06_column_04
  · exact R08p06_column_05
  · exact R08p06_column_06
  · exact R08p06_column_07
  · exact R08p06_column_08
  · exact R08p06_column_09
  · exact R08p06_column_10
  · exact R08p06_column_11
  · exact R08p06_column_12
  · exact R08p06_column_13
  · exact R08p06_column_14
  · exact R08p06_column_15
  · exact R08p06_column_16
  · exact R08p06_column_17
  · exact R08p06_column_18
  · exact R08p06_column_19
  · exact R08p06_column_20
  · exact R08p06_column_21

def R08p06_data : PackedData 22 2 32 where
  raw := R08p06_digit
  digit_lt := R08p06_bound
  rowCode := R08p06_rowCode
  columnCode := R08p06_columnCode
  row_binding := R08p06_row_binding
  column_binding := R08p06_column_binding

def R08p07_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1082187
  | 1 => 950892
  | 2 => 2146625
  | 3 => 917792
  | 4 => 2660525
  | 5 => 1986734
  | 6 => 1595828
  | 7 => 2131998
  | 8 => 20650
  | 9 => 3195721
  | 10 => 2043765
  | 11 => 3065965
  | 12 => 3199305
  | 13 => 2763637
  | 14 => 3123772
  | 15 => 917504
  | 16 => 3416064
  | 17 => 1034860
  | 18 => 2532115
  | 19 => 425984
  | 20 => 1026102
  | 21 => 2097152
  | _ => 0

def R08p07_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1237940077368979808224019457
  | 1 => 1268888540267514782905507250177
  | 2 => 1267689287071979333227518099488
  | 3 => 38686808008275470905770017
  | 4 => 1268888541485001016571773059072
  | 5 => 1267689287071979334292670021664
  | 6 => 38685664311267666914444321
  | 7 => 1100619972608
  | 8 => 1237940077332951012277781505
  | 9 => 1276626882999318357599060001
  | 10 => 1125899906842624
  | 11 => 1267689287071979333227484545024
  | 12 => 1152922605226819584
  | 13 => 1268889750410820631165514285056
  | 14 => 38685627416654720207422464
  | 15 => 1308541308332655224939734893601
  | 16 => 1267689287035049816247611949056
  | 17 => 1308541346147328745220916412448
  | 18 => 1308542555036254871702672015392
  | 19 => 1267689324850911196150320103456
  | 20 => 1208926973697219167780865
  | 21 => 40566058357487119937183765496832
  | _ => 0

def R08p07_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41833707785387833902276366303264
  | 1 => 40853268002321948163689186304
  | 2 => 40564819245119166199034516865025
  | 3 => 1208962713102776594891776
  | 4 => 40605672438706170793398112355329
  | 5 => 1308503831631058221133693223968
  | 6 => 39653977026665721543006356512
  | 7 => 1308541307150875744602945486849
  | 8 => 1268889750373926052336920166400
  | 9 => 40566057185159604500814022836257
  | 10 => 40604473220929535727859699581984
  | 11 => 40605672475304511000487851492353
  | 12 => 40566057185158451614493788078113
  | 13 => 40604473220929499699062647030785
  | 14 => 40891915849618880339570099201
  | 15 => 1082368
  | 16 => 1099511660577
  | 17 => 40853268002323074097989321728
  | 18 => 41832508493195844328277408776193
  | 19 => 1074823168
  | 20 => 1307304576037409980056767333376
  | 21 => 1
  | _ => 0

def R08p07_digit (i j : Fin 22) : ℕ := packedDigit 1 (R08p07_lowColumnCode j) i.val

private theorem R08p07_bound_00 : ∀ j : Fin 22,R08p07_digit 0 j<2 := by decide +kernel

private theorem R08p07_bound_01 : ∀ j : Fin 22,R08p07_digit 1 j<2 := by decide +kernel

private theorem R08p07_bound_02 : ∀ j : Fin 22,R08p07_digit 2 j<2 := by decide +kernel

private theorem R08p07_bound_03 : ∀ j : Fin 22,R08p07_digit 3 j<2 := by decide +kernel

private theorem R08p07_bound_04 : ∀ j : Fin 22,R08p07_digit 4 j<2 := by decide +kernel

private theorem R08p07_bound_05 : ∀ j : Fin 22,R08p07_digit 5 j<2 := by decide +kernel

private theorem R08p07_bound_06 : ∀ j : Fin 22,R08p07_digit 6 j<2 := by decide +kernel

private theorem R08p07_bound_07 : ∀ j : Fin 22,R08p07_digit 7 j<2 := by decide +kernel

private theorem R08p07_bound_08 : ∀ j : Fin 22,R08p07_digit 8 j<2 := by decide +kernel

private theorem R08p07_bound_09 : ∀ j : Fin 22,R08p07_digit 9 j<2 := by decide +kernel

private theorem R08p07_bound_10 : ∀ j : Fin 22,R08p07_digit 10 j<2 := by decide +kernel

private theorem R08p07_bound_11 : ∀ j : Fin 22,R08p07_digit 11 j<2 := by decide +kernel

private theorem R08p07_bound_12 : ∀ j : Fin 22,R08p07_digit 12 j<2 := by decide +kernel

private theorem R08p07_bound_13 : ∀ j : Fin 22,R08p07_digit 13 j<2 := by decide +kernel

private theorem R08p07_bound_14 : ∀ j : Fin 22,R08p07_digit 14 j<2 := by decide +kernel

private theorem R08p07_bound_15 : ∀ j : Fin 22,R08p07_digit 15 j<2 := by decide +kernel

private theorem R08p07_bound_16 : ∀ j : Fin 22,R08p07_digit 16 j<2 := by decide +kernel

private theorem R08p07_bound_17 : ∀ j : Fin 22,R08p07_digit 17 j<2 := by decide +kernel

private theorem R08p07_bound_18 : ∀ j : Fin 22,R08p07_digit 18 j<2 := by decide +kernel

private theorem R08p07_bound_19 : ∀ j : Fin 22,R08p07_digit 19 j<2 := by decide +kernel

private theorem R08p07_bound_20 : ∀ j : Fin 22,R08p07_digit 20 j<2 := by decide +kernel

private theorem R08p07_bound_21 : ∀ j : Fin 22,R08p07_digit 21 j<2 := by decide +kernel

theorem R08p07_bound : ∀ i j : Fin 22,R08p07_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R08p07_bound_00 j
  · exact R08p07_bound_01 j
  · exact R08p07_bound_02 j
  · exact R08p07_bound_03 j
  · exact R08p07_bound_04 j
  · exact R08p07_bound_05 j
  · exact R08p07_bound_06 j
  · exact R08p07_bound_07 j
  · exact R08p07_bound_08 j
  · exact R08p07_bound_09 j
  · exact R08p07_bound_10 j
  · exact R08p07_bound_11 j
  · exact R08p07_bound_12 j
  · exact R08p07_bound_13 j
  · exact R08p07_bound_14 j
  · exact R08p07_bound_15 j
  · exact R08p07_bound_16 j
  · exact R08p07_bound_17 j
  · exact R08p07_bound_18 j
  · exact R08p07_bound_19 j
  · exact R08p07_bound_20 j
  · exact R08p07_bound_21 j

private theorem R08p07_row_00 : pack 32 (R08p07_digit 0)=R08p07_rowCode 0 := by decide +kernel

private theorem R08p07_row_01 : pack 32 (R08p07_digit 1)=R08p07_rowCode 1 := by decide +kernel

private theorem R08p07_row_02 : pack 32 (R08p07_digit 2)=R08p07_rowCode 2 := by decide +kernel

private theorem R08p07_row_03 : pack 32 (R08p07_digit 3)=R08p07_rowCode 3 := by decide +kernel

private theorem R08p07_row_04 : pack 32 (R08p07_digit 4)=R08p07_rowCode 4 := by decide +kernel

private theorem R08p07_row_05 : pack 32 (R08p07_digit 5)=R08p07_rowCode 5 := by decide +kernel

private theorem R08p07_row_06 : pack 32 (R08p07_digit 6)=R08p07_rowCode 6 := by decide +kernel

private theorem R08p07_row_07 : pack 32 (R08p07_digit 7)=R08p07_rowCode 7 := by decide +kernel

private theorem R08p07_row_08 : pack 32 (R08p07_digit 8)=R08p07_rowCode 8 := by decide +kernel

private theorem R08p07_row_09 : pack 32 (R08p07_digit 9)=R08p07_rowCode 9 := by decide +kernel

private theorem R08p07_row_10 : pack 32 (R08p07_digit 10)=R08p07_rowCode 10 := by decide +kernel

private theorem R08p07_row_11 : pack 32 (R08p07_digit 11)=R08p07_rowCode 11 := by decide +kernel

private theorem R08p07_row_12 : pack 32 (R08p07_digit 12)=R08p07_rowCode 12 := by decide +kernel

private theorem R08p07_row_13 : pack 32 (R08p07_digit 13)=R08p07_rowCode 13 := by decide +kernel

private theorem R08p07_row_14 : pack 32 (R08p07_digit 14)=R08p07_rowCode 14 := by decide +kernel

private theorem R08p07_row_15 : pack 32 (R08p07_digit 15)=R08p07_rowCode 15 := by decide +kernel

private theorem R08p07_row_16 : pack 32 (R08p07_digit 16)=R08p07_rowCode 16 := by decide +kernel

private theorem R08p07_row_17 : pack 32 (R08p07_digit 17)=R08p07_rowCode 17 := by decide +kernel

private theorem R08p07_row_18 : pack 32 (R08p07_digit 18)=R08p07_rowCode 18 := by decide +kernel

private theorem R08p07_row_19 : pack 32 (R08p07_digit 19)=R08p07_rowCode 19 := by decide +kernel

private theorem R08p07_row_20 : pack 32 (R08p07_digit 20)=R08p07_rowCode 20 := by decide +kernel

private theorem R08p07_row_21 : pack 32 (R08p07_digit 21)=R08p07_rowCode 21 := by decide +kernel

theorem R08p07_row_binding : ∀ i : Fin 22,pack 32 (R08p07_digit i)=R08p07_rowCode i := by
  intro i
  fin_cases i
  · exact R08p07_row_00
  · exact R08p07_row_01
  · exact R08p07_row_02
  · exact R08p07_row_03
  · exact R08p07_row_04
  · exact R08p07_row_05
  · exact R08p07_row_06
  · exact R08p07_row_07
  · exact R08p07_row_08
  · exact R08p07_row_09
  · exact R08p07_row_10
  · exact R08p07_row_11
  · exact R08p07_row_12
  · exact R08p07_row_13
  · exact R08p07_row_14
  · exact R08p07_row_15
  · exact R08p07_row_16
  · exact R08p07_row_17
  · exact R08p07_row_18
  · exact R08p07_row_19
  · exact R08p07_row_20
  · exact R08p07_row_21

private theorem R08p07_column_00 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 0)=R08p07_columnCode 0 := by decide +kernel

private theorem R08p07_column_01 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 1)=R08p07_columnCode 1 := by decide +kernel

private theorem R08p07_column_02 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 2)=R08p07_columnCode 2 := by decide +kernel

private theorem R08p07_column_03 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 3)=R08p07_columnCode 3 := by decide +kernel

private theorem R08p07_column_04 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 4)=R08p07_columnCode 4 := by decide +kernel

private theorem R08p07_column_05 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 5)=R08p07_columnCode 5 := by decide +kernel

private theorem R08p07_column_06 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 6)=R08p07_columnCode 6 := by decide +kernel

private theorem R08p07_column_07 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 7)=R08p07_columnCode 7 := by decide +kernel

private theorem R08p07_column_08 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 8)=R08p07_columnCode 8 := by decide +kernel

private theorem R08p07_column_09 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 9)=R08p07_columnCode 9 := by decide +kernel

private theorem R08p07_column_10 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 10)=R08p07_columnCode 10 := by decide +kernel

private theorem R08p07_column_11 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 11)=R08p07_columnCode 11 := by decide +kernel

private theorem R08p07_column_12 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 12)=R08p07_columnCode 12 := by decide +kernel

private theorem R08p07_column_13 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 13)=R08p07_columnCode 13 := by decide +kernel

private theorem R08p07_column_14 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 14)=R08p07_columnCode 14 := by decide +kernel

private theorem R08p07_column_15 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 15)=R08p07_columnCode 15 := by decide +kernel

private theorem R08p07_column_16 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 16)=R08p07_columnCode 16 := by decide +kernel

private theorem R08p07_column_17 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 17)=R08p07_columnCode 17 := by decide +kernel

private theorem R08p07_column_18 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 18)=R08p07_columnCode 18 := by decide +kernel

private theorem R08p07_column_19 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 19)=R08p07_columnCode 19 := by decide +kernel

private theorem R08p07_column_20 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 20)=R08p07_columnCode 20 := by decide +kernel

private theorem R08p07_column_21 : reversePack 32 (fun j : Fin 22 => R08p07_digit j 21)=R08p07_columnCode 21 := by decide +kernel

theorem R08p07_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R08p07_digit j i)=R08p07_columnCode i := by
  intro i
  fin_cases i
  · exact R08p07_column_00
  · exact R08p07_column_01
  · exact R08p07_column_02
  · exact R08p07_column_03
  · exact R08p07_column_04
  · exact R08p07_column_05
  · exact R08p07_column_06
  · exact R08p07_column_07
  · exact R08p07_column_08
  · exact R08p07_column_09
  · exact R08p07_column_10
  · exact R08p07_column_11
  · exact R08p07_column_12
  · exact R08p07_column_13
  · exact R08p07_column_14
  · exact R08p07_column_15
  · exact R08p07_column_16
  · exact R08p07_column_17
  · exact R08p07_column_18
  · exact R08p07_column_19
  · exact R08p07_column_20
  · exact R08p07_column_21

def R08p07_data : PackedData 22 2 32 where
  raw := R08p07_digit
  digit_lt := R08p07_bound
  rowCode := R08p07_rowCode
  columnCode := R08p07_columnCode
  row_binding := R08p07_row_binding
  column_binding := R08p07_column_binding

def R08e02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3760742
  | 1 => 3793741
  | 2 => 598121
  | 3 => 3271035
  | 4 => 3539646
  | 5 => 2203777
  | 6 => 936664
  | 7 => 529101
  | 8 => 2171017
  | 9 => 3689014
  | 10 => 2223482
  | 11 => 3719454
  | 12 => 3692598
  | 13 => 256298
  | 14 => 1696076
  | 15 => 3139967
  | 16 => 2302032
  | 17 => 827676
  | 18 => 2836579
  | 19 => 2582911
  | 20 => 631113
  | 21 => 2097152
  | _ => 0

def R08e02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1308502659303578814659440968736
  | 1 => 40852059113433011562157735937
  | 2 => 39652805844072306125294272545
  | 3 => 1307303406108043366080929891360
  | 4 => 39654013589301425903678554112
  | 5 => 40852059113396982765138772993
  | 6 => 1308503869409991174807462380577
  | 7 => 1134979710976
  | 8 => 1307303406108043364945983733792
  | 9 => 35219806617633
  | 10 => 1125899906842624
  | 11 => 40852059113396982766211465216
  | 12 => 1152921538966585344
  | 13 => 1307304615033826951877684659233
  | 14 => 40852060294024632280641732641
  | 15 => 1267689324850911196149245313056
  | 16 => 1308503869446884664018993185825
  | 17 => 40853268038062514806501408768
  | 18 => 39652804662291699888599072768
  | 19 => 1268927264854454919101197321249
  | 20 => 1181780606203410284577
  | 21 => 40605672475305699987037961093153
  | _ => 0

def R08e02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1307265928191265970518323364897
  | 1 => 40605671266416736670710339994657
  | 2 => 40566058394047377706855283295232
  | 3 => 41833747679938729390568336523297
  | 4 => 1308542517258438775553158840353
  | 5 => 40564819208483932469712532799489
  | 6 => 1276664626190579521937245184
  | 7 => 40605671267560434837329725621248
  | 8 => 40566057148523217849986358181889
  | 9 => 1307304576038562900495113913377
  | 10 => 1268928472635424571470852915201
  | 11 => 1308541307187768106884817486881
  | 12 => 1307304576037410014174879155233
  | 13 => 1268889749230229011583082692608
  | 14 => 40852059112242901311230575648
  | 15 => 41873361761195861559365109580801
  | 16 => 38723405159532190298537985
  | 17 => 40890706959538706453266203648
  | 18 => 41832471054236322852911843378177
  | 19 => 41873361761195861559364035837953
  | 20 => 40566057185158451580374601434112
  | 21 => 1
  | _ => 0

def R08e02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R08e02_lowColumnCode j) i.val

private theorem R08e02_bound_00 : ∀ j : Fin 22,R08e02_digit 0 j<2 := by decide +kernel

private theorem R08e02_bound_01 : ∀ j : Fin 22,R08e02_digit 1 j<2 := by decide +kernel

private theorem R08e02_bound_02 : ∀ j : Fin 22,R08e02_digit 2 j<2 := by decide +kernel

private theorem R08e02_bound_03 : ∀ j : Fin 22,R08e02_digit 3 j<2 := by decide +kernel

private theorem R08e02_bound_04 : ∀ j : Fin 22,R08e02_digit 4 j<2 := by decide +kernel

private theorem R08e02_bound_05 : ∀ j : Fin 22,R08e02_digit 5 j<2 := by decide +kernel

private theorem R08e02_bound_06 : ∀ j : Fin 22,R08e02_digit 6 j<2 := by decide +kernel

private theorem R08e02_bound_07 : ∀ j : Fin 22,R08e02_digit 7 j<2 := by decide +kernel

private theorem R08e02_bound_08 : ∀ j : Fin 22,R08e02_digit 8 j<2 := by decide +kernel

private theorem R08e02_bound_09 : ∀ j : Fin 22,R08e02_digit 9 j<2 := by decide +kernel

private theorem R08e02_bound_10 : ∀ j : Fin 22,R08e02_digit 10 j<2 := by decide +kernel

private theorem R08e02_bound_11 : ∀ j : Fin 22,R08e02_digit 11 j<2 := by decide +kernel

private theorem R08e02_bound_12 : ∀ j : Fin 22,R08e02_digit 12 j<2 := by decide +kernel

private theorem R08e02_bound_13 : ∀ j : Fin 22,R08e02_digit 13 j<2 := by decide +kernel

private theorem R08e02_bound_14 : ∀ j : Fin 22,R08e02_digit 14 j<2 := by decide +kernel

private theorem R08e02_bound_15 : ∀ j : Fin 22,R08e02_digit 15 j<2 := by decide +kernel

private theorem R08e02_bound_16 : ∀ j : Fin 22,R08e02_digit 16 j<2 := by decide +kernel

private theorem R08e02_bound_17 : ∀ j : Fin 22,R08e02_digit 17 j<2 := by decide +kernel

private theorem R08e02_bound_18 : ∀ j : Fin 22,R08e02_digit 18 j<2 := by decide +kernel

private theorem R08e02_bound_19 : ∀ j : Fin 22,R08e02_digit 19 j<2 := by decide +kernel

private theorem R08e02_bound_20 : ∀ j : Fin 22,R08e02_digit 20 j<2 := by decide +kernel

private theorem R08e02_bound_21 : ∀ j : Fin 22,R08e02_digit 21 j<2 := by decide +kernel

theorem R08e02_bound : ∀ i j : Fin 22,R08e02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R08e02_bound_00 j
  · exact R08e02_bound_01 j
  · exact R08e02_bound_02 j
  · exact R08e02_bound_03 j
  · exact R08e02_bound_04 j
  · exact R08e02_bound_05 j
  · exact R08e02_bound_06 j
  · exact R08e02_bound_07 j
  · exact R08e02_bound_08 j
  · exact R08e02_bound_09 j
  · exact R08e02_bound_10 j
  · exact R08e02_bound_11 j
  · exact R08e02_bound_12 j
  · exact R08e02_bound_13 j
  · exact R08e02_bound_14 j
  · exact R08e02_bound_15 j
  · exact R08e02_bound_16 j
  · exact R08e02_bound_17 j
  · exact R08e02_bound_18 j
  · exact R08e02_bound_19 j
  · exact R08e02_bound_20 j
  · exact R08e02_bound_21 j

private theorem R08e02_row_00 : pack 32 (R08e02_digit 0)=R08e02_rowCode 0 := by decide +kernel

private theorem R08e02_row_01 : pack 32 (R08e02_digit 1)=R08e02_rowCode 1 := by decide +kernel

private theorem R08e02_row_02 : pack 32 (R08e02_digit 2)=R08e02_rowCode 2 := by decide +kernel

private theorem R08e02_row_03 : pack 32 (R08e02_digit 3)=R08e02_rowCode 3 := by decide +kernel

private theorem R08e02_row_04 : pack 32 (R08e02_digit 4)=R08e02_rowCode 4 := by decide +kernel

private theorem R08e02_row_05 : pack 32 (R08e02_digit 5)=R08e02_rowCode 5 := by decide +kernel

private theorem R08e02_row_06 : pack 32 (R08e02_digit 6)=R08e02_rowCode 6 := by decide +kernel

private theorem R08e02_row_07 : pack 32 (R08e02_digit 7)=R08e02_rowCode 7 := by decide +kernel

private theorem R08e02_row_08 : pack 32 (R08e02_digit 8)=R08e02_rowCode 8 := by decide +kernel

private theorem R08e02_row_09 : pack 32 (R08e02_digit 9)=R08e02_rowCode 9 := by decide +kernel

private theorem R08e02_row_10 : pack 32 (R08e02_digit 10)=R08e02_rowCode 10 := by decide +kernel

private theorem R08e02_row_11 : pack 32 (R08e02_digit 11)=R08e02_rowCode 11 := by decide +kernel

private theorem R08e02_row_12 : pack 32 (R08e02_digit 12)=R08e02_rowCode 12 := by decide +kernel

private theorem R08e02_row_13 : pack 32 (R08e02_digit 13)=R08e02_rowCode 13 := by decide +kernel

private theorem R08e02_row_14 : pack 32 (R08e02_digit 14)=R08e02_rowCode 14 := by decide +kernel

private theorem R08e02_row_15 : pack 32 (R08e02_digit 15)=R08e02_rowCode 15 := by decide +kernel

private theorem R08e02_row_16 : pack 32 (R08e02_digit 16)=R08e02_rowCode 16 := by decide +kernel

private theorem R08e02_row_17 : pack 32 (R08e02_digit 17)=R08e02_rowCode 17 := by decide +kernel

private theorem R08e02_row_18 : pack 32 (R08e02_digit 18)=R08e02_rowCode 18 := by decide +kernel

private theorem R08e02_row_19 : pack 32 (R08e02_digit 19)=R08e02_rowCode 19 := by decide +kernel

private theorem R08e02_row_20 : pack 32 (R08e02_digit 20)=R08e02_rowCode 20 := by decide +kernel

private theorem R08e02_row_21 : pack 32 (R08e02_digit 21)=R08e02_rowCode 21 := by decide +kernel

theorem R08e02_row_binding : ∀ i : Fin 22,pack 32 (R08e02_digit i)=R08e02_rowCode i := by
  intro i
  fin_cases i
  · exact R08e02_row_00
  · exact R08e02_row_01
  · exact R08e02_row_02
  · exact R08e02_row_03
  · exact R08e02_row_04
  · exact R08e02_row_05
  · exact R08e02_row_06
  · exact R08e02_row_07
  · exact R08e02_row_08
  · exact R08e02_row_09
  · exact R08e02_row_10
  · exact R08e02_row_11
  · exact R08e02_row_12
  · exact R08e02_row_13
  · exact R08e02_row_14
  · exact R08e02_row_15
  · exact R08e02_row_16
  · exact R08e02_row_17
  · exact R08e02_row_18
  · exact R08e02_row_19
  · exact R08e02_row_20
  · exact R08e02_row_21

private theorem R08e02_column_00 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 0)=R08e02_columnCode 0 := by decide +kernel

private theorem R08e02_column_01 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 1)=R08e02_columnCode 1 := by decide +kernel

private theorem R08e02_column_02 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 2)=R08e02_columnCode 2 := by decide +kernel

private theorem R08e02_column_03 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 3)=R08e02_columnCode 3 := by decide +kernel

private theorem R08e02_column_04 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 4)=R08e02_columnCode 4 := by decide +kernel

private theorem R08e02_column_05 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 5)=R08e02_columnCode 5 := by decide +kernel

private theorem R08e02_column_06 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 6)=R08e02_columnCode 6 := by decide +kernel

private theorem R08e02_column_07 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 7)=R08e02_columnCode 7 := by decide +kernel

private theorem R08e02_column_08 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 8)=R08e02_columnCode 8 := by decide +kernel

private theorem R08e02_column_09 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 9)=R08e02_columnCode 9 := by decide +kernel

private theorem R08e02_column_10 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 10)=R08e02_columnCode 10 := by decide +kernel

private theorem R08e02_column_11 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 11)=R08e02_columnCode 11 := by decide +kernel

private theorem R08e02_column_12 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 12)=R08e02_columnCode 12 := by decide +kernel

private theorem R08e02_column_13 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 13)=R08e02_columnCode 13 := by decide +kernel

private theorem R08e02_column_14 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 14)=R08e02_columnCode 14 := by decide +kernel

private theorem R08e02_column_15 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 15)=R08e02_columnCode 15 := by decide +kernel

private theorem R08e02_column_16 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 16)=R08e02_columnCode 16 := by decide +kernel

private theorem R08e02_column_17 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 17)=R08e02_columnCode 17 := by decide +kernel

private theorem R08e02_column_18 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 18)=R08e02_columnCode 18 := by decide +kernel

private theorem R08e02_column_19 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 19)=R08e02_columnCode 19 := by decide +kernel

private theorem R08e02_column_20 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 20)=R08e02_columnCode 20 := by decide +kernel

private theorem R08e02_column_21 : reversePack 32 (fun j : Fin 22 => R08e02_digit j 21)=R08e02_columnCode 21 := by decide +kernel

theorem R08e02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R08e02_digit j i)=R08e02_columnCode i := by
  intro i
  fin_cases i
  · exact R08e02_column_00
  · exact R08e02_column_01
  · exact R08e02_column_02
  · exact R08e02_column_03
  · exact R08e02_column_04
  · exact R08e02_column_05
  · exact R08e02_column_06
  · exact R08e02_column_07
  · exact R08e02_column_08
  · exact R08e02_column_09
  · exact R08e02_column_10
  · exact R08e02_column_11
  · exact R08e02_column_12
  · exact R08e02_column_13
  · exact R08e02_column_14
  · exact R08e02_column_15
  · exact R08e02_column_16
  · exact R08e02_column_17
  · exact R08e02_column_18
  · exact R08e02_column_19
  · exact R08e02_column_20
  · exact R08e02_column_21

def R08e02_data : PackedData 22 2 32 where
  raw := R08e02_digit
  digit_lt := R08e02_bound
  rowCode := R08e02_rowCode
  columnCode := R08e02_columnCode
  row_binding := R08e02_row_binding
  column_binding := R08e02_column_binding

def R09p05_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3396058
  | 1 => 246394
  | 2 => 3392261
  | 3 => 3943527
  | 4 => 2598283
  | 5 => 938231
  | 6 => 1804391
  | 7 => 2032212
  | 8 => 1336832
  | 9 => 279373
  | 10 => 1649484
  | 11 => 1917772
  | 12 => 2908777
  | 13 => 830244
  | 14 => 1294427
  | 15 => 3945447
  | 16 => 1220608
  | 17 => 1862198
  | 18 => 5280
  | 19 => 1377361
  | 20 => 1193153
  | 21 => 600118
  | _ => 0

def R09p05_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1307264720446038010658135507968
  | 1 => 40564857931889091999703774560289
  | 2 => 40564857930745431057049438946304
  | 3 => 1181781732103317094433
  | 4 => 40604471975367292305576669741089
  | 5 => 40566095870785832168913287282720
  | 6 => 1307264720446075165389420003361
  | 7 => 1268888578046446644728798642177
  | 8 => 37815862540985879757825
  | 9 => 38723443243131757947520032
  | 10 => 1308502621524646951667887013888
  | 11 => 40564857892966463130076492890112
  | 12 => 1268888578046446644728797593601
  | 13 => 41832509739900596931762578292736
  | 14 => 38686808008275436544984097
  | 15 => 1210143304723495079904289
  | 16 => 40604433289741101792141046187041
  | 17 => 1267651810334640636878757299233
  | 18 => 39652804700374174654847287296
  | 19 => 40564857930746583943369673703424
  | 20 => 1307304614996969492562684445697
  | 21 => 37780084784461769638913
  | _ => 0

def R09p05_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1268927264890159456947025215521
  | 1 => 1268928472599646849031604273152
  | 2 => 40604433288598519426378768580641
  | 3 => 41872085135493491051570751636513
  | 4 => 41833707748788376768428574277633
  | 5 => 41872123822300273219844048978944
  | 6 => 41872085135493455021675329356832
  | 7 => 39652804663444621392165766176
  | 8 => 1188951435497209888
  | 9 => 40605671266416736669609721102336
  | 10 => 40852059113396948680310785056
  | 11 => 40852059113395821715252085792
  | 12 => 40566058394048530628394216358913
  | 13 => 39615290220999320078464877568
  | 14 => 41833746470976015160792325292064
  | 15 => 41872085136712091962427635172385
  | 16 => 1100586418208
  | 17 => 1307304576038562901594625573920
  | 18 => 1210106447299327977062400
  | 19 => 40564857930708536407782307430432
  | 20 => 40564819246262900396649979314208
  | 21 => 1307304576037409980055692510208
  | _ => 0

def R09p05_digit (i j : Fin 22) : ℕ := packedDigit 1 (R09p05_lowColumnCode j) i.val

private theorem R09p05_bound_00 : ∀ j : Fin 22,R09p05_digit 0 j<2 := by decide +kernel

private theorem R09p05_bound_01 : ∀ j : Fin 22,R09p05_digit 1 j<2 := by decide +kernel

private theorem R09p05_bound_02 : ∀ j : Fin 22,R09p05_digit 2 j<2 := by decide +kernel

private theorem R09p05_bound_03 : ∀ j : Fin 22,R09p05_digit 3 j<2 := by decide +kernel

private theorem R09p05_bound_04 : ∀ j : Fin 22,R09p05_digit 4 j<2 := by decide +kernel

private theorem R09p05_bound_05 : ∀ j : Fin 22,R09p05_digit 5 j<2 := by decide +kernel

private theorem R09p05_bound_06 : ∀ j : Fin 22,R09p05_digit 6 j<2 := by decide +kernel

private theorem R09p05_bound_07 : ∀ j : Fin 22,R09p05_digit 7 j<2 := by decide +kernel

private theorem R09p05_bound_08 : ∀ j : Fin 22,R09p05_digit 8 j<2 := by decide +kernel

private theorem R09p05_bound_09 : ∀ j : Fin 22,R09p05_digit 9 j<2 := by decide +kernel

private theorem R09p05_bound_10 : ∀ j : Fin 22,R09p05_digit 10 j<2 := by decide +kernel

private theorem R09p05_bound_11 : ∀ j : Fin 22,R09p05_digit 11 j<2 := by decide +kernel

private theorem R09p05_bound_12 : ∀ j : Fin 22,R09p05_digit 12 j<2 := by decide +kernel

private theorem R09p05_bound_13 : ∀ j : Fin 22,R09p05_digit 13 j<2 := by decide +kernel

private theorem R09p05_bound_14 : ∀ j : Fin 22,R09p05_digit 14 j<2 := by decide +kernel

private theorem R09p05_bound_15 : ∀ j : Fin 22,R09p05_digit 15 j<2 := by decide +kernel

private theorem R09p05_bound_16 : ∀ j : Fin 22,R09p05_digit 16 j<2 := by decide +kernel

private theorem R09p05_bound_17 : ∀ j : Fin 22,R09p05_digit 17 j<2 := by decide +kernel

private theorem R09p05_bound_18 : ∀ j : Fin 22,R09p05_digit 18 j<2 := by decide +kernel

private theorem R09p05_bound_19 : ∀ j : Fin 22,R09p05_digit 19 j<2 := by decide +kernel

private theorem R09p05_bound_20 : ∀ j : Fin 22,R09p05_digit 20 j<2 := by decide +kernel

private theorem R09p05_bound_21 : ∀ j : Fin 22,R09p05_digit 21 j<2 := by decide +kernel

theorem R09p05_bound : ∀ i j : Fin 22,R09p05_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R09p05_bound_00 j
  · exact R09p05_bound_01 j
  · exact R09p05_bound_02 j
  · exact R09p05_bound_03 j
  · exact R09p05_bound_04 j
  · exact R09p05_bound_05 j
  · exact R09p05_bound_06 j
  · exact R09p05_bound_07 j
  · exact R09p05_bound_08 j
  · exact R09p05_bound_09 j
  · exact R09p05_bound_10 j
  · exact R09p05_bound_11 j
  · exact R09p05_bound_12 j
  · exact R09p05_bound_13 j
  · exact R09p05_bound_14 j
  · exact R09p05_bound_15 j
  · exact R09p05_bound_16 j
  · exact R09p05_bound_17 j
  · exact R09p05_bound_18 j
  · exact R09p05_bound_19 j
  · exact R09p05_bound_20 j
  · exact R09p05_bound_21 j

private theorem R09p05_row_00 : pack 32 (R09p05_digit 0)=R09p05_rowCode 0 := by decide +kernel

private theorem R09p05_row_01 : pack 32 (R09p05_digit 1)=R09p05_rowCode 1 := by decide +kernel

private theorem R09p05_row_02 : pack 32 (R09p05_digit 2)=R09p05_rowCode 2 := by decide +kernel

private theorem R09p05_row_03 : pack 32 (R09p05_digit 3)=R09p05_rowCode 3 := by decide +kernel

private theorem R09p05_row_04 : pack 32 (R09p05_digit 4)=R09p05_rowCode 4 := by decide +kernel

private theorem R09p05_row_05 : pack 32 (R09p05_digit 5)=R09p05_rowCode 5 := by decide +kernel

private theorem R09p05_row_06 : pack 32 (R09p05_digit 6)=R09p05_rowCode 6 := by decide +kernel

private theorem R09p05_row_07 : pack 32 (R09p05_digit 7)=R09p05_rowCode 7 := by decide +kernel

private theorem R09p05_row_08 : pack 32 (R09p05_digit 8)=R09p05_rowCode 8 := by decide +kernel

private theorem R09p05_row_09 : pack 32 (R09p05_digit 9)=R09p05_rowCode 9 := by decide +kernel

private theorem R09p05_row_10 : pack 32 (R09p05_digit 10)=R09p05_rowCode 10 := by decide +kernel

private theorem R09p05_row_11 : pack 32 (R09p05_digit 11)=R09p05_rowCode 11 := by decide +kernel

private theorem R09p05_row_12 : pack 32 (R09p05_digit 12)=R09p05_rowCode 12 := by decide +kernel

private theorem R09p05_row_13 : pack 32 (R09p05_digit 13)=R09p05_rowCode 13 := by decide +kernel

private theorem R09p05_row_14 : pack 32 (R09p05_digit 14)=R09p05_rowCode 14 := by decide +kernel

private theorem R09p05_row_15 : pack 32 (R09p05_digit 15)=R09p05_rowCode 15 := by decide +kernel

private theorem R09p05_row_16 : pack 32 (R09p05_digit 16)=R09p05_rowCode 16 := by decide +kernel

private theorem R09p05_row_17 : pack 32 (R09p05_digit 17)=R09p05_rowCode 17 := by decide +kernel

private theorem R09p05_row_18 : pack 32 (R09p05_digit 18)=R09p05_rowCode 18 := by decide +kernel

private theorem R09p05_row_19 : pack 32 (R09p05_digit 19)=R09p05_rowCode 19 := by decide +kernel

private theorem R09p05_row_20 : pack 32 (R09p05_digit 20)=R09p05_rowCode 20 := by decide +kernel

private theorem R09p05_row_21 : pack 32 (R09p05_digit 21)=R09p05_rowCode 21 := by decide +kernel

theorem R09p05_row_binding : ∀ i : Fin 22,pack 32 (R09p05_digit i)=R09p05_rowCode i := by
  intro i
  fin_cases i
  · exact R09p05_row_00
  · exact R09p05_row_01
  · exact R09p05_row_02
  · exact R09p05_row_03
  · exact R09p05_row_04
  · exact R09p05_row_05
  · exact R09p05_row_06
  · exact R09p05_row_07
  · exact R09p05_row_08
  · exact R09p05_row_09
  · exact R09p05_row_10
  · exact R09p05_row_11
  · exact R09p05_row_12
  · exact R09p05_row_13
  · exact R09p05_row_14
  · exact R09p05_row_15
  · exact R09p05_row_16
  · exact R09p05_row_17
  · exact R09p05_row_18
  · exact R09p05_row_19
  · exact R09p05_row_20
  · exact R09p05_row_21

private theorem R09p05_column_00 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 0)=R09p05_columnCode 0 := by decide +kernel

private theorem R09p05_column_01 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 1)=R09p05_columnCode 1 := by decide +kernel

private theorem R09p05_column_02 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 2)=R09p05_columnCode 2 := by decide +kernel

private theorem R09p05_column_03 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 3)=R09p05_columnCode 3 := by decide +kernel

private theorem R09p05_column_04 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 4)=R09p05_columnCode 4 := by decide +kernel

private theorem R09p05_column_05 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 5)=R09p05_columnCode 5 := by decide +kernel

private theorem R09p05_column_06 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 6)=R09p05_columnCode 6 := by decide +kernel

private theorem R09p05_column_07 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 7)=R09p05_columnCode 7 := by decide +kernel

private theorem R09p05_column_08 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 8)=R09p05_columnCode 8 := by decide +kernel

private theorem R09p05_column_09 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 9)=R09p05_columnCode 9 := by decide +kernel

private theorem R09p05_column_10 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 10)=R09p05_columnCode 10 := by decide +kernel

private theorem R09p05_column_11 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 11)=R09p05_columnCode 11 := by decide +kernel

private theorem R09p05_column_12 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 12)=R09p05_columnCode 12 := by decide +kernel

private theorem R09p05_column_13 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 13)=R09p05_columnCode 13 := by decide +kernel

private theorem R09p05_column_14 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 14)=R09p05_columnCode 14 := by decide +kernel

private theorem R09p05_column_15 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 15)=R09p05_columnCode 15 := by decide +kernel

private theorem R09p05_column_16 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 16)=R09p05_columnCode 16 := by decide +kernel

private theorem R09p05_column_17 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 17)=R09p05_columnCode 17 := by decide +kernel

private theorem R09p05_column_18 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 18)=R09p05_columnCode 18 := by decide +kernel

private theorem R09p05_column_19 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 19)=R09p05_columnCode 19 := by decide +kernel

private theorem R09p05_column_20 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 20)=R09p05_columnCode 20 := by decide +kernel

private theorem R09p05_column_21 : reversePack 32 (fun j : Fin 22 => R09p05_digit j 21)=R09p05_columnCode 21 := by decide +kernel

theorem R09p05_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R09p05_digit j i)=R09p05_columnCode i := by
  intro i
  fin_cases i
  · exact R09p05_column_00
  · exact R09p05_column_01
  · exact R09p05_column_02
  · exact R09p05_column_03
  · exact R09p05_column_04
  · exact R09p05_column_05
  · exact R09p05_column_06
  · exact R09p05_column_07
  · exact R09p05_column_08
  · exact R09p05_column_09
  · exact R09p05_column_10
  · exact R09p05_column_11
  · exact R09p05_column_12
  · exact R09p05_column_13
  · exact R09p05_column_14
  · exact R09p05_column_15
  · exact R09p05_column_16
  · exact R09p05_column_17
  · exact R09p05_column_18
  · exact R09p05_column_19
  · exact R09p05_column_20
  · exact R09p05_column_21

def R09p05_data : PackedData 22 2 32 where
  raw := R09p05_digit
  digit_lt := R09p05_bound
  rowCode := R09p05_rowCode
  columnCode := R09p05_columnCode
  row_binding := R09p05_row_binding
  column_binding := R09p05_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches08

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches09
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R09p06_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1927514
  | 1 => 2980602
  | 2 => 3020966
  | 3 => 2226116
  | 4 => 3806683
  | 5 => 3692935
  | 6 => 407607
  | 7 => 2032212
  | 8 => 2256752
  | 9 => 279373
  | 10 => 1649484
  | 11 => 1917772
  | 12 => 2908777
  | 13 => 632919
  | 14 => 1294427
  | 15 => 621255
  | 16 => 1549171
  | 17 => 1862198
  | 18 => 5280
  | 19 => 2116977
  | 20 => 1193153
  | 21 => 600118
  | _ => 0

def R09p06_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1307265929408751113434729283584
  | 1 => 40564859140851805102480368337953
  | 2 => 40564857930745431057049438946304
  | 3 => 1181781732103317094433
  | 4 => 40604473184330005409453816414241
  | 5 => 40605711123152958602334131192864
  | 6 => 1307265929408788269264419192865
  | 7 => 1268888578046446644728798676000
  | 8 => 39615290182988974406790840321
  | 9 => 39932332169258239703154720
  | 10 => 1308502621524646951667887013888
  | 11 => 40604472012002527162929971725345
  | 12 => 1268888578046446644729872417824
  | 13 => 41832509739900596931763650986017
  | 14 => 39652805844072307190478700577
  | 15 => 1210143304723494005145600
  | 16 => 40564820455225614589076954972193
  | 17 => 1267651810334640637978235372544
  | 18 => 39894553236268284196684833
  | 19 => 40564857930746583943368600978465
  | 20 => 1267690495960905459708199960577
  | 21 => 39614081258285091400925086752
  | _ => 0

def R09p06_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1268927263709568928043585537056
  | 1 => 1268928473780239631931731379201
  | 2 => 1307265891591773966724341203969
  | 3 => 39614120254738127239740653569
  | 4 => 41833746472193536333603079717921
  | 5 => 41872083890006188688171446830113
  | 6 => 41872123783340750863134534696960
  | 7 => 39652804663444621392165766176
  | 8 => 39932369062711202751184897
  | 9 => 40605671266416736669609721102336
  | 10 => 40852059113396948680310785056
  | 11 => 40852059113395821715252085792
  | 12 => 40566058394048530628394216358913
  | 13 => 41872122612193863076279255827456
  | 14 => 41833746470976015160792325292064
  | 15 => 41872083927749379985585341465600
  | 16 => 41832509739900595805863778746400
  | 17 => 1307304576038562901594625573920
  | 18 => 1210106447299327977062400
  | 19 => 40564859139671250636493134233601
  | 20 => 40564819246262900396649979314208
  | 21 => 1307304576037409980055692510208
  | _ => 0

def R09p06_digit (i j : Fin 22) : ℕ := packedDigit 1 (R09p06_lowColumnCode j) i.val

private theorem R09p06_bound_00 : ∀ j : Fin 22,R09p06_digit 0 j<2 := by decide +kernel

private theorem R09p06_bound_01 : ∀ j : Fin 22,R09p06_digit 1 j<2 := by decide +kernel

private theorem R09p06_bound_02 : ∀ j : Fin 22,R09p06_digit 2 j<2 := by decide +kernel

private theorem R09p06_bound_03 : ∀ j : Fin 22,R09p06_digit 3 j<2 := by decide +kernel

private theorem R09p06_bound_04 : ∀ j : Fin 22,R09p06_digit 4 j<2 := by decide +kernel

private theorem R09p06_bound_05 : ∀ j : Fin 22,R09p06_digit 5 j<2 := by decide +kernel

private theorem R09p06_bound_06 : ∀ j : Fin 22,R09p06_digit 6 j<2 := by decide +kernel

private theorem R09p06_bound_07 : ∀ j : Fin 22,R09p06_digit 7 j<2 := by decide +kernel

private theorem R09p06_bound_08 : ∀ j : Fin 22,R09p06_digit 8 j<2 := by decide +kernel

private theorem R09p06_bound_09 : ∀ j : Fin 22,R09p06_digit 9 j<2 := by decide +kernel

private theorem R09p06_bound_10 : ∀ j : Fin 22,R09p06_digit 10 j<2 := by decide +kernel

private theorem R09p06_bound_11 : ∀ j : Fin 22,R09p06_digit 11 j<2 := by decide +kernel

private theorem R09p06_bound_12 : ∀ j : Fin 22,R09p06_digit 12 j<2 := by decide +kernel

private theorem R09p06_bound_13 : ∀ j : Fin 22,R09p06_digit 13 j<2 := by decide +kernel

private theorem R09p06_bound_14 : ∀ j : Fin 22,R09p06_digit 14 j<2 := by decide +kernel

private theorem R09p06_bound_15 : ∀ j : Fin 22,R09p06_digit 15 j<2 := by decide +kernel

private theorem R09p06_bound_16 : ∀ j : Fin 22,R09p06_digit 16 j<2 := by decide +kernel

private theorem R09p06_bound_17 : ∀ j : Fin 22,R09p06_digit 17 j<2 := by decide +kernel

private theorem R09p06_bound_18 : ∀ j : Fin 22,R09p06_digit 18 j<2 := by decide +kernel

private theorem R09p06_bound_19 : ∀ j : Fin 22,R09p06_digit 19 j<2 := by decide +kernel

private theorem R09p06_bound_20 : ∀ j : Fin 22,R09p06_digit 20 j<2 := by decide +kernel

private theorem R09p06_bound_21 : ∀ j : Fin 22,R09p06_digit 21 j<2 := by decide +kernel

theorem R09p06_bound : ∀ i j : Fin 22,R09p06_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R09p06_bound_00 j
  · exact R09p06_bound_01 j
  · exact R09p06_bound_02 j
  · exact R09p06_bound_03 j
  · exact R09p06_bound_04 j
  · exact R09p06_bound_05 j
  · exact R09p06_bound_06 j
  · exact R09p06_bound_07 j
  · exact R09p06_bound_08 j
  · exact R09p06_bound_09 j
  · exact R09p06_bound_10 j
  · exact R09p06_bound_11 j
  · exact R09p06_bound_12 j
  · exact R09p06_bound_13 j
  · exact R09p06_bound_14 j
  · exact R09p06_bound_15 j
  · exact R09p06_bound_16 j
  · exact R09p06_bound_17 j
  · exact R09p06_bound_18 j
  · exact R09p06_bound_19 j
  · exact R09p06_bound_20 j
  · exact R09p06_bound_21 j

private theorem R09p06_row_00 : pack 32 (R09p06_digit 0)=R09p06_rowCode 0 := by decide +kernel

private theorem R09p06_row_01 : pack 32 (R09p06_digit 1)=R09p06_rowCode 1 := by decide +kernel

private theorem R09p06_row_02 : pack 32 (R09p06_digit 2)=R09p06_rowCode 2 := by decide +kernel

private theorem R09p06_row_03 : pack 32 (R09p06_digit 3)=R09p06_rowCode 3 := by decide +kernel

private theorem R09p06_row_04 : pack 32 (R09p06_digit 4)=R09p06_rowCode 4 := by decide +kernel

private theorem R09p06_row_05 : pack 32 (R09p06_digit 5)=R09p06_rowCode 5 := by decide +kernel

private theorem R09p06_row_06 : pack 32 (R09p06_digit 6)=R09p06_rowCode 6 := by decide +kernel

private theorem R09p06_row_07 : pack 32 (R09p06_digit 7)=R09p06_rowCode 7 := by decide +kernel

private theorem R09p06_row_08 : pack 32 (R09p06_digit 8)=R09p06_rowCode 8 := by decide +kernel

private theorem R09p06_row_09 : pack 32 (R09p06_digit 9)=R09p06_rowCode 9 := by decide +kernel

private theorem R09p06_row_10 : pack 32 (R09p06_digit 10)=R09p06_rowCode 10 := by decide +kernel

private theorem R09p06_row_11 : pack 32 (R09p06_digit 11)=R09p06_rowCode 11 := by decide +kernel

private theorem R09p06_row_12 : pack 32 (R09p06_digit 12)=R09p06_rowCode 12 := by decide +kernel

private theorem R09p06_row_13 : pack 32 (R09p06_digit 13)=R09p06_rowCode 13 := by decide +kernel

private theorem R09p06_row_14 : pack 32 (R09p06_digit 14)=R09p06_rowCode 14 := by decide +kernel

private theorem R09p06_row_15 : pack 32 (R09p06_digit 15)=R09p06_rowCode 15 := by decide +kernel

private theorem R09p06_row_16 : pack 32 (R09p06_digit 16)=R09p06_rowCode 16 := by decide +kernel

private theorem R09p06_row_17 : pack 32 (R09p06_digit 17)=R09p06_rowCode 17 := by decide +kernel

private theorem R09p06_row_18 : pack 32 (R09p06_digit 18)=R09p06_rowCode 18 := by decide +kernel

private theorem R09p06_row_19 : pack 32 (R09p06_digit 19)=R09p06_rowCode 19 := by decide +kernel

private theorem R09p06_row_20 : pack 32 (R09p06_digit 20)=R09p06_rowCode 20 := by decide +kernel

private theorem R09p06_row_21 : pack 32 (R09p06_digit 21)=R09p06_rowCode 21 := by decide +kernel

theorem R09p06_row_binding : ∀ i : Fin 22,pack 32 (R09p06_digit i)=R09p06_rowCode i := by
  intro i
  fin_cases i
  · exact R09p06_row_00
  · exact R09p06_row_01
  · exact R09p06_row_02
  · exact R09p06_row_03
  · exact R09p06_row_04
  · exact R09p06_row_05
  · exact R09p06_row_06
  · exact R09p06_row_07
  · exact R09p06_row_08
  · exact R09p06_row_09
  · exact R09p06_row_10
  · exact R09p06_row_11
  · exact R09p06_row_12
  · exact R09p06_row_13
  · exact R09p06_row_14
  · exact R09p06_row_15
  · exact R09p06_row_16
  · exact R09p06_row_17
  · exact R09p06_row_18
  · exact R09p06_row_19
  · exact R09p06_row_20
  · exact R09p06_row_21

private theorem R09p06_column_00 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 0)=R09p06_columnCode 0 := by decide +kernel

private theorem R09p06_column_01 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 1)=R09p06_columnCode 1 := by decide +kernel

private theorem R09p06_column_02 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 2)=R09p06_columnCode 2 := by decide +kernel

private theorem R09p06_column_03 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 3)=R09p06_columnCode 3 := by decide +kernel

private theorem R09p06_column_04 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 4)=R09p06_columnCode 4 := by decide +kernel

private theorem R09p06_column_05 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 5)=R09p06_columnCode 5 := by decide +kernel

private theorem R09p06_column_06 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 6)=R09p06_columnCode 6 := by decide +kernel

private theorem R09p06_column_07 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 7)=R09p06_columnCode 7 := by decide +kernel

private theorem R09p06_column_08 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 8)=R09p06_columnCode 8 := by decide +kernel

private theorem R09p06_column_09 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 9)=R09p06_columnCode 9 := by decide +kernel

private theorem R09p06_column_10 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 10)=R09p06_columnCode 10 := by decide +kernel

private theorem R09p06_column_11 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 11)=R09p06_columnCode 11 := by decide +kernel

private theorem R09p06_column_12 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 12)=R09p06_columnCode 12 := by decide +kernel

private theorem R09p06_column_13 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 13)=R09p06_columnCode 13 := by decide +kernel

private theorem R09p06_column_14 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 14)=R09p06_columnCode 14 := by decide +kernel

private theorem R09p06_column_15 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 15)=R09p06_columnCode 15 := by decide +kernel

private theorem R09p06_column_16 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 16)=R09p06_columnCode 16 := by decide +kernel

private theorem R09p06_column_17 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 17)=R09p06_columnCode 17 := by decide +kernel

private theorem R09p06_column_18 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 18)=R09p06_columnCode 18 := by decide +kernel

private theorem R09p06_column_19 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 19)=R09p06_columnCode 19 := by decide +kernel

private theorem R09p06_column_20 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 20)=R09p06_columnCode 20 := by decide +kernel

private theorem R09p06_column_21 : reversePack 32 (fun j : Fin 22 => R09p06_digit j 21)=R09p06_columnCode 21 := by decide +kernel

theorem R09p06_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R09p06_digit j i)=R09p06_columnCode i := by
  intro i
  fin_cases i
  · exact R09p06_column_00
  · exact R09p06_column_01
  · exact R09p06_column_02
  · exact R09p06_column_03
  · exact R09p06_column_04
  · exact R09p06_column_05
  · exact R09p06_column_06
  · exact R09p06_column_07
  · exact R09p06_column_08
  · exact R09p06_column_09
  · exact R09p06_column_10
  · exact R09p06_column_11
  · exact R09p06_column_12
  · exact R09p06_column_13
  · exact R09p06_column_14
  · exact R09p06_column_15
  · exact R09p06_column_16
  · exact R09p06_column_17
  · exact R09p06_column_18
  · exact R09p06_column_19
  · exact R09p06_column_20
  · exact R09p06_column_21

def R09p06_data : PackedData 22 2 32 where
  raw := R09p06_digit
  digit_lt := R09p06_bound
  rowCode := R09p06_rowCode
  columnCode := R09p06_columnCode
  row_binding := R09p06_row_binding
  column_binding := R09p06_column_binding

def R09p07_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1153743
  | 1 => 565305
  | 2 => 3783371
  | 3 => 2486670
  | 4 => 456174
  | 5 => 905386
  | 6 => 1082139
  | 7 => 3920325
  | 8 => 726181
  | 9 => 2672644
  | 10 => 54984
  | 11 => 3706159
  | 12 => 17671
  | 13 => 3993999
  | 14 => 3709327
  | 15 => 1698628
  | 16 => 4113972
  | 17 => 3852728
  | 18 => 4140092
  | 19 => 366514
  | 20 => 1549171
  | 21 => 3307952
  | _ => 0

def R09p07_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267650601446903461798104532001
  | 1 => 1307264682704035629461039776769
  | 2 => 1239187962710953345936293889
  | 3 => 1276626883035311971354313761
  | 4 => 41873361723380035081226715922464
  | 5 => 41873361723380071111122207375392
  | 6 => 1267650638007162390388132545537
  | 7 => 40604471975404186920723508397057
  | 8 => 41872122613412536008480620838912
  | 9 => 1307265928190114173780792181761
  | 10 => 40853230223427241001891135488
  | 11 => 40566095871928413443958956360705
  | 12 => 40604433289777959252589917799425
  | 13 => 41833707785386680980770686796832
  | 14 => 40564859139672367564385128841216
  | 15 => 1307304615033863014794998613025
  | 16 => 1308502659303578814659440968705
  | 17 => 41833747642122902913562742620160
  | 18 => 1308503830487360053345002749952
  | 19 => 1277873587785699974952518688
  | 20 => 41833747681119355913083314766849
  | 21 => 40566097043112194683812748231680
  | _ => 0

def R09p07_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41873321867788665364727442964512
  | 1 => 40566097041894673512032752370688
  | 2 => 41833707786531533197030182618145
  | 3 => 1308502622742132095752555495425
  | 4 => 1308503869446919602135878369280
  | 5 => 1268889750373926052338027496448
  | 6 => 41833746433235129707452795191328
  | 7 => 40604433327556890023733106836513
  | 8 => 40604434498666920316019286213632
  | 9 => 39614081257133294732112299009
  | 10 => 1237978999997849470903517184
  | 11 => 41873323037790738055937470235681
  | 12 => 41872083888825631935166775558144
  | 13 => 41873321830045472943647024514081
  | 14 => 41873321830045474068413059957793
  | 15 => 39614119074111568440845141024
  | 16 => 39653975810368401896597652513
  | 17 => 1277835808818897837836207137
  | 18 => 40891915848501987630908474401
  | 19 => 1267690495998950778611404144640
  | 20 => 41832509739900595805863778746400
  | 21 => 39895769533553845747056673
  | _ => 0

def R09p07_digit (i j : Fin 22) : ℕ := packedDigit 1 (R09p07_lowColumnCode j) i.val

private theorem R09p07_bound_00 : ∀ j : Fin 22,R09p07_digit 0 j<2 := by decide +kernel

private theorem R09p07_bound_01 : ∀ j : Fin 22,R09p07_digit 1 j<2 := by decide +kernel

private theorem R09p07_bound_02 : ∀ j : Fin 22,R09p07_digit 2 j<2 := by decide +kernel

private theorem R09p07_bound_03 : ∀ j : Fin 22,R09p07_digit 3 j<2 := by decide +kernel

private theorem R09p07_bound_04 : ∀ j : Fin 22,R09p07_digit 4 j<2 := by decide +kernel

private theorem R09p07_bound_05 : ∀ j : Fin 22,R09p07_digit 5 j<2 := by decide +kernel

private theorem R09p07_bound_06 : ∀ j : Fin 22,R09p07_digit 6 j<2 := by decide +kernel

private theorem R09p07_bound_07 : ∀ j : Fin 22,R09p07_digit 7 j<2 := by decide +kernel

private theorem R09p07_bound_08 : ∀ j : Fin 22,R09p07_digit 8 j<2 := by decide +kernel

private theorem R09p07_bound_09 : ∀ j : Fin 22,R09p07_digit 9 j<2 := by decide +kernel

private theorem R09p07_bound_10 : ∀ j : Fin 22,R09p07_digit 10 j<2 := by decide +kernel

private theorem R09p07_bound_11 : ∀ j : Fin 22,R09p07_digit 11 j<2 := by decide +kernel

private theorem R09p07_bound_12 : ∀ j : Fin 22,R09p07_digit 12 j<2 := by decide +kernel

private theorem R09p07_bound_13 : ∀ j : Fin 22,R09p07_digit 13 j<2 := by decide +kernel

private theorem R09p07_bound_14 : ∀ j : Fin 22,R09p07_digit 14 j<2 := by decide +kernel

private theorem R09p07_bound_15 : ∀ j : Fin 22,R09p07_digit 15 j<2 := by decide +kernel

private theorem R09p07_bound_16 : ∀ j : Fin 22,R09p07_digit 16 j<2 := by decide +kernel

private theorem R09p07_bound_17 : ∀ j : Fin 22,R09p07_digit 17 j<2 := by decide +kernel

private theorem R09p07_bound_18 : ∀ j : Fin 22,R09p07_digit 18 j<2 := by decide +kernel

private theorem R09p07_bound_19 : ∀ j : Fin 22,R09p07_digit 19 j<2 := by decide +kernel

private theorem R09p07_bound_20 : ∀ j : Fin 22,R09p07_digit 20 j<2 := by decide +kernel

private theorem R09p07_bound_21 : ∀ j : Fin 22,R09p07_digit 21 j<2 := by decide +kernel

theorem R09p07_bound : ∀ i j : Fin 22,R09p07_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R09p07_bound_00 j
  · exact R09p07_bound_01 j
  · exact R09p07_bound_02 j
  · exact R09p07_bound_03 j
  · exact R09p07_bound_04 j
  · exact R09p07_bound_05 j
  · exact R09p07_bound_06 j
  · exact R09p07_bound_07 j
  · exact R09p07_bound_08 j
  · exact R09p07_bound_09 j
  · exact R09p07_bound_10 j
  · exact R09p07_bound_11 j
  · exact R09p07_bound_12 j
  · exact R09p07_bound_13 j
  · exact R09p07_bound_14 j
  · exact R09p07_bound_15 j
  · exact R09p07_bound_16 j
  · exact R09p07_bound_17 j
  · exact R09p07_bound_18 j
  · exact R09p07_bound_19 j
  · exact R09p07_bound_20 j
  · exact R09p07_bound_21 j

private theorem R09p07_row_00 : pack 32 (R09p07_digit 0)=R09p07_rowCode 0 := by decide +kernel

private theorem R09p07_row_01 : pack 32 (R09p07_digit 1)=R09p07_rowCode 1 := by decide +kernel

private theorem R09p07_row_02 : pack 32 (R09p07_digit 2)=R09p07_rowCode 2 := by decide +kernel

private theorem R09p07_row_03 : pack 32 (R09p07_digit 3)=R09p07_rowCode 3 := by decide +kernel

private theorem R09p07_row_04 : pack 32 (R09p07_digit 4)=R09p07_rowCode 4 := by decide +kernel

private theorem R09p07_row_05 : pack 32 (R09p07_digit 5)=R09p07_rowCode 5 := by decide +kernel

private theorem R09p07_row_06 : pack 32 (R09p07_digit 6)=R09p07_rowCode 6 := by decide +kernel

private theorem R09p07_row_07 : pack 32 (R09p07_digit 7)=R09p07_rowCode 7 := by decide +kernel

private theorem R09p07_row_08 : pack 32 (R09p07_digit 8)=R09p07_rowCode 8 := by decide +kernel

private theorem R09p07_row_09 : pack 32 (R09p07_digit 9)=R09p07_rowCode 9 := by decide +kernel

private theorem R09p07_row_10 : pack 32 (R09p07_digit 10)=R09p07_rowCode 10 := by decide +kernel

private theorem R09p07_row_11 : pack 32 (R09p07_digit 11)=R09p07_rowCode 11 := by decide +kernel

private theorem R09p07_row_12 : pack 32 (R09p07_digit 12)=R09p07_rowCode 12 := by decide +kernel

private theorem R09p07_row_13 : pack 32 (R09p07_digit 13)=R09p07_rowCode 13 := by decide +kernel

private theorem R09p07_row_14 : pack 32 (R09p07_digit 14)=R09p07_rowCode 14 := by decide +kernel

private theorem R09p07_row_15 : pack 32 (R09p07_digit 15)=R09p07_rowCode 15 := by decide +kernel

private theorem R09p07_row_16 : pack 32 (R09p07_digit 16)=R09p07_rowCode 16 := by decide +kernel

private theorem R09p07_row_17 : pack 32 (R09p07_digit 17)=R09p07_rowCode 17 := by decide +kernel

private theorem R09p07_row_18 : pack 32 (R09p07_digit 18)=R09p07_rowCode 18 := by decide +kernel

private theorem R09p07_row_19 : pack 32 (R09p07_digit 19)=R09p07_rowCode 19 := by decide +kernel

private theorem R09p07_row_20 : pack 32 (R09p07_digit 20)=R09p07_rowCode 20 := by decide +kernel

private theorem R09p07_row_21 : pack 32 (R09p07_digit 21)=R09p07_rowCode 21 := by decide +kernel

theorem R09p07_row_binding : ∀ i : Fin 22,pack 32 (R09p07_digit i)=R09p07_rowCode i := by
  intro i
  fin_cases i
  · exact R09p07_row_00
  · exact R09p07_row_01
  · exact R09p07_row_02
  · exact R09p07_row_03
  · exact R09p07_row_04
  · exact R09p07_row_05
  · exact R09p07_row_06
  · exact R09p07_row_07
  · exact R09p07_row_08
  · exact R09p07_row_09
  · exact R09p07_row_10
  · exact R09p07_row_11
  · exact R09p07_row_12
  · exact R09p07_row_13
  · exact R09p07_row_14
  · exact R09p07_row_15
  · exact R09p07_row_16
  · exact R09p07_row_17
  · exact R09p07_row_18
  · exact R09p07_row_19
  · exact R09p07_row_20
  · exact R09p07_row_21

private theorem R09p07_column_00 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 0)=R09p07_columnCode 0 := by decide +kernel

private theorem R09p07_column_01 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 1)=R09p07_columnCode 1 := by decide +kernel

private theorem R09p07_column_02 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 2)=R09p07_columnCode 2 := by decide +kernel

private theorem R09p07_column_03 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 3)=R09p07_columnCode 3 := by decide +kernel

private theorem R09p07_column_04 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 4)=R09p07_columnCode 4 := by decide +kernel

private theorem R09p07_column_05 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 5)=R09p07_columnCode 5 := by decide +kernel

private theorem R09p07_column_06 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 6)=R09p07_columnCode 6 := by decide +kernel

private theorem R09p07_column_07 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 7)=R09p07_columnCode 7 := by decide +kernel

private theorem R09p07_column_08 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 8)=R09p07_columnCode 8 := by decide +kernel

private theorem R09p07_column_09 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 9)=R09p07_columnCode 9 := by decide +kernel

private theorem R09p07_column_10 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 10)=R09p07_columnCode 10 := by decide +kernel

private theorem R09p07_column_11 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 11)=R09p07_columnCode 11 := by decide +kernel

private theorem R09p07_column_12 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 12)=R09p07_columnCode 12 := by decide +kernel

private theorem R09p07_column_13 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 13)=R09p07_columnCode 13 := by decide +kernel

private theorem R09p07_column_14 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 14)=R09p07_columnCode 14 := by decide +kernel

private theorem R09p07_column_15 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 15)=R09p07_columnCode 15 := by decide +kernel

private theorem R09p07_column_16 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 16)=R09p07_columnCode 16 := by decide +kernel

private theorem R09p07_column_17 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 17)=R09p07_columnCode 17 := by decide +kernel

private theorem R09p07_column_18 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 18)=R09p07_columnCode 18 := by decide +kernel

private theorem R09p07_column_19 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 19)=R09p07_columnCode 19 := by decide +kernel

private theorem R09p07_column_20 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 20)=R09p07_columnCode 20 := by decide +kernel

private theorem R09p07_column_21 : reversePack 32 (fun j : Fin 22 => R09p07_digit j 21)=R09p07_columnCode 21 := by decide +kernel

theorem R09p07_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R09p07_digit j i)=R09p07_columnCode i := by
  intro i
  fin_cases i
  · exact R09p07_column_00
  · exact R09p07_column_01
  · exact R09p07_column_02
  · exact R09p07_column_03
  · exact R09p07_column_04
  · exact R09p07_column_05
  · exact R09p07_column_06
  · exact R09p07_column_07
  · exact R09p07_column_08
  · exact R09p07_column_09
  · exact R09p07_column_10
  · exact R09p07_column_11
  · exact R09p07_column_12
  · exact R09p07_column_13
  · exact R09p07_column_14
  · exact R09p07_column_15
  · exact R09p07_column_16
  · exact R09p07_column_17
  · exact R09p07_column_18
  · exact R09p07_column_19
  · exact R09p07_column_20
  · exact R09p07_column_21

def R09p07_data : PackedData 22 2 32 where
  raw := R09p07_digit
  digit_lt := R09p07_bound
  rowCode := R09p07_rowCode
  columnCode := R09p07_columnCode
  row_binding := R09p07_row_binding
  column_binding := R09p07_column_binding

def R09p08_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2787330
  | 1 => 3388148
  | 2 => 3298045
  | 3 => 3021240
  | 4 => 3073789
  | 5 => 4035232
  | 6 => 3706888
  | 7 => 3920325
  | 8 => 3888815
  | 9 => 2672644
  | 10 => 54984
  | 11 => 3706159
  | 12 => 17671
  | 13 => 2371787
  | 14 => 3709327
  | 15 => 29238
  | 16 => 2492272
  | 17 => 3852728
  | 18 => 4140092
  | 19 => 1838784
  | 20 => 1549171
  | 21 => 3307952
  | _ => 0

def R09p08_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267650601446903461797031838720
  | 1 => 1267650639225835324719832760321
  | 2 => 1237978999997850569342452768
  | 3 => 1276626883035313070832387072
  | 4 => 41833747679901834775386032997408
  | 5 => 41833747679901870805282597143584
  | 6 => 1307265890448075799004336620576
  | 7 => 40604471975404186920723508397088
  | 8 => 41832509703265398103207367966720
  | 9 => 1307265928190114174879264670752
  | 10 => 40853230223427241001891135488
  | 11 => 40605709915406613749798566658049
  | 12 => 40564819246299758946751380227104
  | 13 => 41833707785386680980770686763040
  | 14 => 40564857930709654462708013073408
  | 15 => 1267689287035085880264471085089
  | 16 => 1268888540267514782905507250208
  | 17 => 41833747642122902913562742653985
  | 18 => 1308503830487360053345002749952
  | 19 => 40890708103272903039043796993
  | 20 => 41873360515634843117245876405280
  | 21 => 40566097043112194684913368204321
  | _ => 0

def R09p08_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267650600228230527397684839425
  | 1 => 39654014769855893023709200417
  | 2 => 40605711162112482120126851711009
  | 3 => 1277835808818932986774848513
  | 4 => 40605711162112518114840083989505
  | 5 => 1210107564192036672275489
  | 6 => 1237940039285415460344955937
  | 7 => 40604433327556890023733106836513
  | 8 => 41873323038935588019329855128609
  | 9 => 39614081257133294732112299009
  | 10 => 1237978999997849470903517184
  | 11 => 41873323037790738055937470235681
  | 12 => 41872083888825631935166775558144
  | 13 => 41833707786530379149624561664001
  | 14 => 41873321830045474068413059957793
  | 15 => 1307304576038561810879090786304
  | 16 => 39932369061584168973008897
  | 17 => 1277835808818897837836207137
  | 18 => 40891915848501987630908474401
  | 19 => 38960713559876105700384
  | 20 => 41832509739900595805863778746400
  | 21 => 39895769533553845747056673
  | _ => 0

def R09p08_digit (i j : Fin 22) : ℕ := packedDigit 1 (R09p08_lowColumnCode j) i.val

private theorem R09p08_bound_00 : ∀ j : Fin 22,R09p08_digit 0 j<2 := by decide +kernel

private theorem R09p08_bound_01 : ∀ j : Fin 22,R09p08_digit 1 j<2 := by decide +kernel

private theorem R09p08_bound_02 : ∀ j : Fin 22,R09p08_digit 2 j<2 := by decide +kernel

private theorem R09p08_bound_03 : ∀ j : Fin 22,R09p08_digit 3 j<2 := by decide +kernel

private theorem R09p08_bound_04 : ∀ j : Fin 22,R09p08_digit 4 j<2 := by decide +kernel

private theorem R09p08_bound_05 : ∀ j : Fin 22,R09p08_digit 5 j<2 := by decide +kernel

private theorem R09p08_bound_06 : ∀ j : Fin 22,R09p08_digit 6 j<2 := by decide +kernel

private theorem R09p08_bound_07 : ∀ j : Fin 22,R09p08_digit 7 j<2 := by decide +kernel

private theorem R09p08_bound_08 : ∀ j : Fin 22,R09p08_digit 8 j<2 := by decide +kernel

private theorem R09p08_bound_09 : ∀ j : Fin 22,R09p08_digit 9 j<2 := by decide +kernel

private theorem R09p08_bound_10 : ∀ j : Fin 22,R09p08_digit 10 j<2 := by decide +kernel

private theorem R09p08_bound_11 : ∀ j : Fin 22,R09p08_digit 11 j<2 := by decide +kernel

private theorem R09p08_bound_12 : ∀ j : Fin 22,R09p08_digit 12 j<2 := by decide +kernel

private theorem R09p08_bound_13 : ∀ j : Fin 22,R09p08_digit 13 j<2 := by decide +kernel

private theorem R09p08_bound_14 : ∀ j : Fin 22,R09p08_digit 14 j<2 := by decide +kernel

private theorem R09p08_bound_15 : ∀ j : Fin 22,R09p08_digit 15 j<2 := by decide +kernel

private theorem R09p08_bound_16 : ∀ j : Fin 22,R09p08_digit 16 j<2 := by decide +kernel

private theorem R09p08_bound_17 : ∀ j : Fin 22,R09p08_digit 17 j<2 := by decide +kernel

private theorem R09p08_bound_18 : ∀ j : Fin 22,R09p08_digit 18 j<2 := by decide +kernel

private theorem R09p08_bound_19 : ∀ j : Fin 22,R09p08_digit 19 j<2 := by decide +kernel

private theorem R09p08_bound_20 : ∀ j : Fin 22,R09p08_digit 20 j<2 := by decide +kernel

private theorem R09p08_bound_21 : ∀ j : Fin 22,R09p08_digit 21 j<2 := by decide +kernel

theorem R09p08_bound : ∀ i j : Fin 22,R09p08_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R09p08_bound_00 j
  · exact R09p08_bound_01 j
  · exact R09p08_bound_02 j
  · exact R09p08_bound_03 j
  · exact R09p08_bound_04 j
  · exact R09p08_bound_05 j
  · exact R09p08_bound_06 j
  · exact R09p08_bound_07 j
  · exact R09p08_bound_08 j
  · exact R09p08_bound_09 j
  · exact R09p08_bound_10 j
  · exact R09p08_bound_11 j
  · exact R09p08_bound_12 j
  · exact R09p08_bound_13 j
  · exact R09p08_bound_14 j
  · exact R09p08_bound_15 j
  · exact R09p08_bound_16 j
  · exact R09p08_bound_17 j
  · exact R09p08_bound_18 j
  · exact R09p08_bound_19 j
  · exact R09p08_bound_20 j
  · exact R09p08_bound_21 j

private theorem R09p08_row_00 : pack 32 (R09p08_digit 0)=R09p08_rowCode 0 := by decide +kernel

private theorem R09p08_row_01 : pack 32 (R09p08_digit 1)=R09p08_rowCode 1 := by decide +kernel

private theorem R09p08_row_02 : pack 32 (R09p08_digit 2)=R09p08_rowCode 2 := by decide +kernel

private theorem R09p08_row_03 : pack 32 (R09p08_digit 3)=R09p08_rowCode 3 := by decide +kernel

private theorem R09p08_row_04 : pack 32 (R09p08_digit 4)=R09p08_rowCode 4 := by decide +kernel

private theorem R09p08_row_05 : pack 32 (R09p08_digit 5)=R09p08_rowCode 5 := by decide +kernel

private theorem R09p08_row_06 : pack 32 (R09p08_digit 6)=R09p08_rowCode 6 := by decide +kernel

private theorem R09p08_row_07 : pack 32 (R09p08_digit 7)=R09p08_rowCode 7 := by decide +kernel

private theorem R09p08_row_08 : pack 32 (R09p08_digit 8)=R09p08_rowCode 8 := by decide +kernel

private theorem R09p08_row_09 : pack 32 (R09p08_digit 9)=R09p08_rowCode 9 := by decide +kernel

private theorem R09p08_row_10 : pack 32 (R09p08_digit 10)=R09p08_rowCode 10 := by decide +kernel

private theorem R09p08_row_11 : pack 32 (R09p08_digit 11)=R09p08_rowCode 11 := by decide +kernel

private theorem R09p08_row_12 : pack 32 (R09p08_digit 12)=R09p08_rowCode 12 := by decide +kernel

private theorem R09p08_row_13 : pack 32 (R09p08_digit 13)=R09p08_rowCode 13 := by decide +kernel

private theorem R09p08_row_14 : pack 32 (R09p08_digit 14)=R09p08_rowCode 14 := by decide +kernel

private theorem R09p08_row_15 : pack 32 (R09p08_digit 15)=R09p08_rowCode 15 := by decide +kernel

private theorem R09p08_row_16 : pack 32 (R09p08_digit 16)=R09p08_rowCode 16 := by decide +kernel

private theorem R09p08_row_17 : pack 32 (R09p08_digit 17)=R09p08_rowCode 17 := by decide +kernel

private theorem R09p08_row_18 : pack 32 (R09p08_digit 18)=R09p08_rowCode 18 := by decide +kernel

private theorem R09p08_row_19 : pack 32 (R09p08_digit 19)=R09p08_rowCode 19 := by decide +kernel

private theorem R09p08_row_20 : pack 32 (R09p08_digit 20)=R09p08_rowCode 20 := by decide +kernel

private theorem R09p08_row_21 : pack 32 (R09p08_digit 21)=R09p08_rowCode 21 := by decide +kernel

theorem R09p08_row_binding : ∀ i : Fin 22,pack 32 (R09p08_digit i)=R09p08_rowCode i := by
  intro i
  fin_cases i
  · exact R09p08_row_00
  · exact R09p08_row_01
  · exact R09p08_row_02
  · exact R09p08_row_03
  · exact R09p08_row_04
  · exact R09p08_row_05
  · exact R09p08_row_06
  · exact R09p08_row_07
  · exact R09p08_row_08
  · exact R09p08_row_09
  · exact R09p08_row_10
  · exact R09p08_row_11
  · exact R09p08_row_12
  · exact R09p08_row_13
  · exact R09p08_row_14
  · exact R09p08_row_15
  · exact R09p08_row_16
  · exact R09p08_row_17
  · exact R09p08_row_18
  · exact R09p08_row_19
  · exact R09p08_row_20
  · exact R09p08_row_21

private theorem R09p08_column_00 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 0)=R09p08_columnCode 0 := by decide +kernel

private theorem R09p08_column_01 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 1)=R09p08_columnCode 1 := by decide +kernel

private theorem R09p08_column_02 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 2)=R09p08_columnCode 2 := by decide +kernel

private theorem R09p08_column_03 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 3)=R09p08_columnCode 3 := by decide +kernel

private theorem R09p08_column_04 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 4)=R09p08_columnCode 4 := by decide +kernel

private theorem R09p08_column_05 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 5)=R09p08_columnCode 5 := by decide +kernel

private theorem R09p08_column_06 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 6)=R09p08_columnCode 6 := by decide +kernel

private theorem R09p08_column_07 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 7)=R09p08_columnCode 7 := by decide +kernel

private theorem R09p08_column_08 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 8)=R09p08_columnCode 8 := by decide +kernel

private theorem R09p08_column_09 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 9)=R09p08_columnCode 9 := by decide +kernel

private theorem R09p08_column_10 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 10)=R09p08_columnCode 10 := by decide +kernel

private theorem R09p08_column_11 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 11)=R09p08_columnCode 11 := by decide +kernel

private theorem R09p08_column_12 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 12)=R09p08_columnCode 12 := by decide +kernel

private theorem R09p08_column_13 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 13)=R09p08_columnCode 13 := by decide +kernel

private theorem R09p08_column_14 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 14)=R09p08_columnCode 14 := by decide +kernel

private theorem R09p08_column_15 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 15)=R09p08_columnCode 15 := by decide +kernel

private theorem R09p08_column_16 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 16)=R09p08_columnCode 16 := by decide +kernel

private theorem R09p08_column_17 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 17)=R09p08_columnCode 17 := by decide +kernel

private theorem R09p08_column_18 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 18)=R09p08_columnCode 18 := by decide +kernel

private theorem R09p08_column_19 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 19)=R09p08_columnCode 19 := by decide +kernel

private theorem R09p08_column_20 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 20)=R09p08_columnCode 20 := by decide +kernel

private theorem R09p08_column_21 : reversePack 32 (fun j : Fin 22 => R09p08_digit j 21)=R09p08_columnCode 21 := by decide +kernel

theorem R09p08_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R09p08_digit j i)=R09p08_columnCode i := by
  intro i
  fin_cases i
  · exact R09p08_column_00
  · exact R09p08_column_01
  · exact R09p08_column_02
  · exact R09p08_column_03
  · exact R09p08_column_04
  · exact R09p08_column_05
  · exact R09p08_column_06
  · exact R09p08_column_07
  · exact R09p08_column_08
  · exact R09p08_column_09
  · exact R09p08_column_10
  · exact R09p08_column_11
  · exact R09p08_column_12
  · exact R09p08_column_13
  · exact R09p08_column_14
  · exact R09p08_column_15
  · exact R09p08_column_16
  · exact R09p08_column_17
  · exact R09p08_column_18
  · exact R09p08_column_19
  · exact R09p08_column_20
  · exact R09p08_column_21

def R09p08_data : PackedData 22 2 32 where
  raw := R09p08_digit
  digit_lt := R09p08_bound
  rowCode := R09p08_rowCode
  columnCode := R09p08_columnCode
  row_binding := R09p08_row_binding
  column_binding := R09p08_column_binding

def R09p09_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 632949
  | 1 => 117572
  | 2 => 1086083
  | 3 => 2875586
  | 4 => 2618440
  | 5 => 363340
  | 6 => 2541432
  | 7 => 3883080
  | 8 => 1137484
  | 9 => 1441876
  | 10 => 3153920
  | 11 => 3539747
  | 12 => 219888
  | 13 => 1337344
  | 14 => 3528867
  | 15 => 2873331
  | 16 => 3307952
  | 17 => 3182083
  | 18 => 1817459
  | 19 => 3045232
  | 20 => 552960
  | 21 => 1549171
  | _ => 0

def R09p09_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40566095871928413408774584271873
  | 1 => 40566095871928413408774584304640
  | 2 => 36283917271073
  | 3 => 1134979710976
  | 4 => 40605672475305662831242562764801
  | 5 => 40605672476486290445572620943361
  | 6 => 40605671266379843217747294060577
  | 7 => 1247886496019808354599936
  | 8 => 40605672475304545904450147975200
  | 9 => 40605709952006106879459170714656
  | 10 => 39652804662291699888599072768
  | 11 => 1277835809970694506646863905
  | 12 => 1308503869411142971476241548288
  | 13 => 41873323037790702027139378610177
  | 14 => 1307265929408751079384195039264
  | 15 => 40566095871928377379978673685537
  | 16 => 40566057186303302634482487558177
  | 17 => 40605672475305698860073942548480
  | 18 => 40604433289777994189538604351488
  | 19 => 1308502659303578813559895785473
  | 20 => 40566097043112195810812166669312
  | 21 => 39654014768740089966470660096
  | _ => 0

def R09p09_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40604473220891453289411727328256
  | 1 => 39614119074111567341333512192
  | 2 => 41832469808713314826798669758496
  | 3 => 1267650639187752886306255930369
  | 4 => 1237977818253308348431630337
  | 5 => 40852059113396947581872930816
  | 6 => 1277872408346964479305613313
  | 7 => 1237977818217243266455176225
  | 8 => 40852059113396982799530983456
  | 9 => 39652804662291699887525363744
  | 10 => 1099511627809
  | 11 => 41832471016495436273672407515169
  | 12 => 39933512724849060618436608
  | 13 => 1127033778241568
  | 14 => 41832471017637982645857537785889
  | 15 => 41832509741081223489497429181441
  | 16 => 39895769533553845747056673
  | 17 => 41832469807532760325593812172833
  | 18 => 41832509739900596966948057646112
  | 19 => 39932369061620487216464897
  | 20 => 36318243456000
  | 21 => 41832509739900595805863778746400
  | _ => 0

def R09p09_digit (i j : Fin 22) : ℕ := packedDigit 1 (R09p09_lowColumnCode j) i.val

private theorem R09p09_bound_00 : ∀ j : Fin 22,R09p09_digit 0 j<2 := by decide +kernel

private theorem R09p09_bound_01 : ∀ j : Fin 22,R09p09_digit 1 j<2 := by decide +kernel

private theorem R09p09_bound_02 : ∀ j : Fin 22,R09p09_digit 2 j<2 := by decide +kernel

private theorem R09p09_bound_03 : ∀ j : Fin 22,R09p09_digit 3 j<2 := by decide +kernel

private theorem R09p09_bound_04 : ∀ j : Fin 22,R09p09_digit 4 j<2 := by decide +kernel

private theorem R09p09_bound_05 : ∀ j : Fin 22,R09p09_digit 5 j<2 := by decide +kernel

private theorem R09p09_bound_06 : ∀ j : Fin 22,R09p09_digit 6 j<2 := by decide +kernel

private theorem R09p09_bound_07 : ∀ j : Fin 22,R09p09_digit 7 j<2 := by decide +kernel

private theorem R09p09_bound_08 : ∀ j : Fin 22,R09p09_digit 8 j<2 := by decide +kernel

private theorem R09p09_bound_09 : ∀ j : Fin 22,R09p09_digit 9 j<2 := by decide +kernel

private theorem R09p09_bound_10 : ∀ j : Fin 22,R09p09_digit 10 j<2 := by decide +kernel

private theorem R09p09_bound_11 : ∀ j : Fin 22,R09p09_digit 11 j<2 := by decide +kernel

private theorem R09p09_bound_12 : ∀ j : Fin 22,R09p09_digit 12 j<2 := by decide +kernel

private theorem R09p09_bound_13 : ∀ j : Fin 22,R09p09_digit 13 j<2 := by decide +kernel

private theorem R09p09_bound_14 : ∀ j : Fin 22,R09p09_digit 14 j<2 := by decide +kernel

private theorem R09p09_bound_15 : ∀ j : Fin 22,R09p09_digit 15 j<2 := by decide +kernel

private theorem R09p09_bound_16 : ∀ j : Fin 22,R09p09_digit 16 j<2 := by decide +kernel

private theorem R09p09_bound_17 : ∀ j : Fin 22,R09p09_digit 17 j<2 := by decide +kernel

private theorem R09p09_bound_18 : ∀ j : Fin 22,R09p09_digit 18 j<2 := by decide +kernel

private theorem R09p09_bound_19 : ∀ j : Fin 22,R09p09_digit 19 j<2 := by decide +kernel

private theorem R09p09_bound_20 : ∀ j : Fin 22,R09p09_digit 20 j<2 := by decide +kernel

private theorem R09p09_bound_21 : ∀ j : Fin 22,R09p09_digit 21 j<2 := by decide +kernel

theorem R09p09_bound : ∀ i j : Fin 22,R09p09_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R09p09_bound_00 j
  · exact R09p09_bound_01 j
  · exact R09p09_bound_02 j
  · exact R09p09_bound_03 j
  · exact R09p09_bound_04 j
  · exact R09p09_bound_05 j
  · exact R09p09_bound_06 j
  · exact R09p09_bound_07 j
  · exact R09p09_bound_08 j
  · exact R09p09_bound_09 j
  · exact R09p09_bound_10 j
  · exact R09p09_bound_11 j
  · exact R09p09_bound_12 j
  · exact R09p09_bound_13 j
  · exact R09p09_bound_14 j
  · exact R09p09_bound_15 j
  · exact R09p09_bound_16 j
  · exact R09p09_bound_17 j
  · exact R09p09_bound_18 j
  · exact R09p09_bound_19 j
  · exact R09p09_bound_20 j
  · exact R09p09_bound_21 j

private theorem R09p09_row_00 : pack 32 (R09p09_digit 0)=R09p09_rowCode 0 := by decide +kernel

private theorem R09p09_row_01 : pack 32 (R09p09_digit 1)=R09p09_rowCode 1 := by decide +kernel

private theorem R09p09_row_02 : pack 32 (R09p09_digit 2)=R09p09_rowCode 2 := by decide +kernel

private theorem R09p09_row_03 : pack 32 (R09p09_digit 3)=R09p09_rowCode 3 := by decide +kernel

private theorem R09p09_row_04 : pack 32 (R09p09_digit 4)=R09p09_rowCode 4 := by decide +kernel

private theorem R09p09_row_05 : pack 32 (R09p09_digit 5)=R09p09_rowCode 5 := by decide +kernel

private theorem R09p09_row_06 : pack 32 (R09p09_digit 6)=R09p09_rowCode 6 := by decide +kernel

private theorem R09p09_row_07 : pack 32 (R09p09_digit 7)=R09p09_rowCode 7 := by decide +kernel

private theorem R09p09_row_08 : pack 32 (R09p09_digit 8)=R09p09_rowCode 8 := by decide +kernel

private theorem R09p09_row_09 : pack 32 (R09p09_digit 9)=R09p09_rowCode 9 := by decide +kernel

private theorem R09p09_row_10 : pack 32 (R09p09_digit 10)=R09p09_rowCode 10 := by decide +kernel

private theorem R09p09_row_11 : pack 32 (R09p09_digit 11)=R09p09_rowCode 11 := by decide +kernel

private theorem R09p09_row_12 : pack 32 (R09p09_digit 12)=R09p09_rowCode 12 := by decide +kernel

private theorem R09p09_row_13 : pack 32 (R09p09_digit 13)=R09p09_rowCode 13 := by decide +kernel

private theorem R09p09_row_14 : pack 32 (R09p09_digit 14)=R09p09_rowCode 14 := by decide +kernel

private theorem R09p09_row_15 : pack 32 (R09p09_digit 15)=R09p09_rowCode 15 := by decide +kernel

private theorem R09p09_row_16 : pack 32 (R09p09_digit 16)=R09p09_rowCode 16 := by decide +kernel

private theorem R09p09_row_17 : pack 32 (R09p09_digit 17)=R09p09_rowCode 17 := by decide +kernel

private theorem R09p09_row_18 : pack 32 (R09p09_digit 18)=R09p09_rowCode 18 := by decide +kernel

private theorem R09p09_row_19 : pack 32 (R09p09_digit 19)=R09p09_rowCode 19 := by decide +kernel

private theorem R09p09_row_20 : pack 32 (R09p09_digit 20)=R09p09_rowCode 20 := by decide +kernel

private theorem R09p09_row_21 : pack 32 (R09p09_digit 21)=R09p09_rowCode 21 := by decide +kernel

theorem R09p09_row_binding : ∀ i : Fin 22,pack 32 (R09p09_digit i)=R09p09_rowCode i := by
  intro i
  fin_cases i
  · exact R09p09_row_00
  · exact R09p09_row_01
  · exact R09p09_row_02
  · exact R09p09_row_03
  · exact R09p09_row_04
  · exact R09p09_row_05
  · exact R09p09_row_06
  · exact R09p09_row_07
  · exact R09p09_row_08
  · exact R09p09_row_09
  · exact R09p09_row_10
  · exact R09p09_row_11
  · exact R09p09_row_12
  · exact R09p09_row_13
  · exact R09p09_row_14
  · exact R09p09_row_15
  · exact R09p09_row_16
  · exact R09p09_row_17
  · exact R09p09_row_18
  · exact R09p09_row_19
  · exact R09p09_row_20
  · exact R09p09_row_21

private theorem R09p09_column_00 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 0)=R09p09_columnCode 0 := by decide +kernel

private theorem R09p09_column_01 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 1)=R09p09_columnCode 1 := by decide +kernel

private theorem R09p09_column_02 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 2)=R09p09_columnCode 2 := by decide +kernel

private theorem R09p09_column_03 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 3)=R09p09_columnCode 3 := by decide +kernel

private theorem R09p09_column_04 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 4)=R09p09_columnCode 4 := by decide +kernel

private theorem R09p09_column_05 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 5)=R09p09_columnCode 5 := by decide +kernel

private theorem R09p09_column_06 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 6)=R09p09_columnCode 6 := by decide +kernel

private theorem R09p09_column_07 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 7)=R09p09_columnCode 7 := by decide +kernel

private theorem R09p09_column_08 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 8)=R09p09_columnCode 8 := by decide +kernel

private theorem R09p09_column_09 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 9)=R09p09_columnCode 9 := by decide +kernel

private theorem R09p09_column_10 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 10)=R09p09_columnCode 10 := by decide +kernel

private theorem R09p09_column_11 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 11)=R09p09_columnCode 11 := by decide +kernel

private theorem R09p09_column_12 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 12)=R09p09_columnCode 12 := by decide +kernel

private theorem R09p09_column_13 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 13)=R09p09_columnCode 13 := by decide +kernel

private theorem R09p09_column_14 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 14)=R09p09_columnCode 14 := by decide +kernel

private theorem R09p09_column_15 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 15)=R09p09_columnCode 15 := by decide +kernel

private theorem R09p09_column_16 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 16)=R09p09_columnCode 16 := by decide +kernel

private theorem R09p09_column_17 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 17)=R09p09_columnCode 17 := by decide +kernel

private theorem R09p09_column_18 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 18)=R09p09_columnCode 18 := by decide +kernel

private theorem R09p09_column_19 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 19)=R09p09_columnCode 19 := by decide +kernel

private theorem R09p09_column_20 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 20)=R09p09_columnCode 20 := by decide +kernel

private theorem R09p09_column_21 : reversePack 32 (fun j : Fin 22 => R09p09_digit j 21)=R09p09_columnCode 21 := by decide +kernel

theorem R09p09_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R09p09_digit j i)=R09p09_columnCode i := by
  intro i
  fin_cases i
  · exact R09p09_column_00
  · exact R09p09_column_01
  · exact R09p09_column_02
  · exact R09p09_column_03
  · exact R09p09_column_04
  · exact R09p09_column_05
  · exact R09p09_column_06
  · exact R09p09_column_07
  · exact R09p09_column_08
  · exact R09p09_column_09
  · exact R09p09_column_10
  · exact R09p09_column_11
  · exact R09p09_column_12
  · exact R09p09_column_13
  · exact R09p09_column_14
  · exact R09p09_column_15
  · exact R09p09_column_16
  · exact R09p09_column_17
  · exact R09p09_column_18
  · exact R09p09_column_19
  · exact R09p09_column_20
  · exact R09p09_column_21

def R09p09_data : PackedData 22 2 32 where
  raw := R09p09_digit
  digit_lt := R09p09_bound
  rowCode := R09p09_rowCode
  columnCode := R09p09_columnCode
  row_binding := R09p09_row_binding
  column_binding := R09p09_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches09

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches10
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R09p10_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3518656
  | 1 => 4051953
  | 2 => 2330818
  | 3 => 1630851
  | 4 => 3552048
  | 5 => 2134739
  | 6 => 3604480
  | 7 => 3883080
  | 8 => 3424979
  | 9 => 1441876
  | 10 => 3153920
  | 11 => 3539747
  | 12 => 219888
  | 13 => 3543472
  | 14 => 3528867
  | 15 => 344576
  | 16 => 1048576
  | 17 => 3182083
  | 18 => 1817459
  | 19 => 57987
  | 20 => 552960
  | 21 => 1549171
  | _ => 0

def R09p10_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40605709915406613715713739751456
  | 1 => 40605709915406613715713739752448
  | 2 => 35184372088832
  | 3 => 34359738368
  | 4 => 40566057147380672674105345966112
  | 5 => 40566057148561300287335858962464
  | 6 => 40566057147343779185992285553697
  | 7 => 39614082475770200265754444833
  | 8 => 40566057147379555745113840812064
  | 9 => 40605709952006106879458098053152
  | 10 => 38685626227668133590597632
  | 11 => 1276626847257590630507872256
  | 12 => 1268888541486152812141074187297
  | 13 => 41873321828827988924362784800769
  | 14 => 1307264720446037976606526439456
  | 15 => 40605709915406577685817209160737
  | 16 => 40566057186303302633384015037473
  | 17 => 40566057147380708701838253229056
  | 18 => 40564819246299793884798472159265
  | 19 => 1268888540267514781805962100768
  | 20 => 40566097043112195810813241491489
  | 21 => 38686843749932830326522913
  | _ => 0

def R09p10_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 38959523519959564058657
  | 1 => 40564859140852958059203705996321
  | 2 => 1267650639187752920356756652033
  | 3 => 41832469808713314792748169036832
  | 4 => 39894590093728698676052001
  | 5 => 41832508532118474357889422065665
  | 6 => 34635809
  | 7 => 1237977818217243266455176225
  | 8 => 41832508532118474322738336006177
  | 9 => 39652804662291699887525363744
  | 10 => 1099511627809
  | 11 => 41832471016495436273672407515169
  | 12 => 39933512724849060618436608
  | 13 => 39895769532426811968880673
  | 14 => 41832471017637982645857537785889
  | 15 => 1152921539000172544
  | 16 => 32
  | 17 => 41832469807532760325593812172833
  | 18 => 41832509739900596966948057646112
  | 19 => 41832469808713314792748169035776
  | 20 => 36318243456000
  | 21 => 41832509739900595805863778746400
  | _ => 0

def R09p10_digit (i j : Fin 22) : ℕ := packedDigit 1 (R09p10_lowColumnCode j) i.val

private theorem R09p10_bound_00 : ∀ j : Fin 22,R09p10_digit 0 j<2 := by decide +kernel

private theorem R09p10_bound_01 : ∀ j : Fin 22,R09p10_digit 1 j<2 := by decide +kernel

private theorem R09p10_bound_02 : ∀ j : Fin 22,R09p10_digit 2 j<2 := by decide +kernel

private theorem R09p10_bound_03 : ∀ j : Fin 22,R09p10_digit 3 j<2 := by decide +kernel

private theorem R09p10_bound_04 : ∀ j : Fin 22,R09p10_digit 4 j<2 := by decide +kernel

private theorem R09p10_bound_05 : ∀ j : Fin 22,R09p10_digit 5 j<2 := by decide +kernel

private theorem R09p10_bound_06 : ∀ j : Fin 22,R09p10_digit 6 j<2 := by decide +kernel

private theorem R09p10_bound_07 : ∀ j : Fin 22,R09p10_digit 7 j<2 := by decide +kernel

private theorem R09p10_bound_08 : ∀ j : Fin 22,R09p10_digit 8 j<2 := by decide +kernel

private theorem R09p10_bound_09 : ∀ j : Fin 22,R09p10_digit 9 j<2 := by decide +kernel

private theorem R09p10_bound_10 : ∀ j : Fin 22,R09p10_digit 10 j<2 := by decide +kernel

private theorem R09p10_bound_11 : ∀ j : Fin 22,R09p10_digit 11 j<2 := by decide +kernel

private theorem R09p10_bound_12 : ∀ j : Fin 22,R09p10_digit 12 j<2 := by decide +kernel

private theorem R09p10_bound_13 : ∀ j : Fin 22,R09p10_digit 13 j<2 := by decide +kernel

private theorem R09p10_bound_14 : ∀ j : Fin 22,R09p10_digit 14 j<2 := by decide +kernel

private theorem R09p10_bound_15 : ∀ j : Fin 22,R09p10_digit 15 j<2 := by decide +kernel

private theorem R09p10_bound_16 : ∀ j : Fin 22,R09p10_digit 16 j<2 := by decide +kernel

private theorem R09p10_bound_17 : ∀ j : Fin 22,R09p10_digit 17 j<2 := by decide +kernel

private theorem R09p10_bound_18 : ∀ j : Fin 22,R09p10_digit 18 j<2 := by decide +kernel

private theorem R09p10_bound_19 : ∀ j : Fin 22,R09p10_digit 19 j<2 := by decide +kernel

private theorem R09p10_bound_20 : ∀ j : Fin 22,R09p10_digit 20 j<2 := by decide +kernel

private theorem R09p10_bound_21 : ∀ j : Fin 22,R09p10_digit 21 j<2 := by decide +kernel

theorem R09p10_bound : ∀ i j : Fin 22,R09p10_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R09p10_bound_00 j
  · exact R09p10_bound_01 j
  · exact R09p10_bound_02 j
  · exact R09p10_bound_03 j
  · exact R09p10_bound_04 j
  · exact R09p10_bound_05 j
  · exact R09p10_bound_06 j
  · exact R09p10_bound_07 j
  · exact R09p10_bound_08 j
  · exact R09p10_bound_09 j
  · exact R09p10_bound_10 j
  · exact R09p10_bound_11 j
  · exact R09p10_bound_12 j
  · exact R09p10_bound_13 j
  · exact R09p10_bound_14 j
  · exact R09p10_bound_15 j
  · exact R09p10_bound_16 j
  · exact R09p10_bound_17 j
  · exact R09p10_bound_18 j
  · exact R09p10_bound_19 j
  · exact R09p10_bound_20 j
  · exact R09p10_bound_21 j

private theorem R09p10_row_00 : pack 32 (R09p10_digit 0)=R09p10_rowCode 0 := by decide +kernel

private theorem R09p10_row_01 : pack 32 (R09p10_digit 1)=R09p10_rowCode 1 := by decide +kernel

private theorem R09p10_row_02 : pack 32 (R09p10_digit 2)=R09p10_rowCode 2 := by decide +kernel

private theorem R09p10_row_03 : pack 32 (R09p10_digit 3)=R09p10_rowCode 3 := by decide +kernel

private theorem R09p10_row_04 : pack 32 (R09p10_digit 4)=R09p10_rowCode 4 := by decide +kernel

private theorem R09p10_row_05 : pack 32 (R09p10_digit 5)=R09p10_rowCode 5 := by decide +kernel

private theorem R09p10_row_06 : pack 32 (R09p10_digit 6)=R09p10_rowCode 6 := by decide +kernel

private theorem R09p10_row_07 : pack 32 (R09p10_digit 7)=R09p10_rowCode 7 := by decide +kernel

private theorem R09p10_row_08 : pack 32 (R09p10_digit 8)=R09p10_rowCode 8 := by decide +kernel

private theorem R09p10_row_09 : pack 32 (R09p10_digit 9)=R09p10_rowCode 9 := by decide +kernel

private theorem R09p10_row_10 : pack 32 (R09p10_digit 10)=R09p10_rowCode 10 := by decide +kernel

private theorem R09p10_row_11 : pack 32 (R09p10_digit 11)=R09p10_rowCode 11 := by decide +kernel

private theorem R09p10_row_12 : pack 32 (R09p10_digit 12)=R09p10_rowCode 12 := by decide +kernel

private theorem R09p10_row_13 : pack 32 (R09p10_digit 13)=R09p10_rowCode 13 := by decide +kernel

private theorem R09p10_row_14 : pack 32 (R09p10_digit 14)=R09p10_rowCode 14 := by decide +kernel

private theorem R09p10_row_15 : pack 32 (R09p10_digit 15)=R09p10_rowCode 15 := by decide +kernel

private theorem R09p10_row_16 : pack 32 (R09p10_digit 16)=R09p10_rowCode 16 := by decide +kernel

private theorem R09p10_row_17 : pack 32 (R09p10_digit 17)=R09p10_rowCode 17 := by decide +kernel

private theorem R09p10_row_18 : pack 32 (R09p10_digit 18)=R09p10_rowCode 18 := by decide +kernel

private theorem R09p10_row_19 : pack 32 (R09p10_digit 19)=R09p10_rowCode 19 := by decide +kernel

private theorem R09p10_row_20 : pack 32 (R09p10_digit 20)=R09p10_rowCode 20 := by decide +kernel

private theorem R09p10_row_21 : pack 32 (R09p10_digit 21)=R09p10_rowCode 21 := by decide +kernel

theorem R09p10_row_binding : ∀ i : Fin 22,pack 32 (R09p10_digit i)=R09p10_rowCode i := by
  intro i
  fin_cases i
  · exact R09p10_row_00
  · exact R09p10_row_01
  · exact R09p10_row_02
  · exact R09p10_row_03
  · exact R09p10_row_04
  · exact R09p10_row_05
  · exact R09p10_row_06
  · exact R09p10_row_07
  · exact R09p10_row_08
  · exact R09p10_row_09
  · exact R09p10_row_10
  · exact R09p10_row_11
  · exact R09p10_row_12
  · exact R09p10_row_13
  · exact R09p10_row_14
  · exact R09p10_row_15
  · exact R09p10_row_16
  · exact R09p10_row_17
  · exact R09p10_row_18
  · exact R09p10_row_19
  · exact R09p10_row_20
  · exact R09p10_row_21

private theorem R09p10_column_00 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 0)=R09p10_columnCode 0 := by decide +kernel

private theorem R09p10_column_01 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 1)=R09p10_columnCode 1 := by decide +kernel

private theorem R09p10_column_02 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 2)=R09p10_columnCode 2 := by decide +kernel

private theorem R09p10_column_03 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 3)=R09p10_columnCode 3 := by decide +kernel

private theorem R09p10_column_04 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 4)=R09p10_columnCode 4 := by decide +kernel

private theorem R09p10_column_05 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 5)=R09p10_columnCode 5 := by decide +kernel

private theorem R09p10_column_06 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 6)=R09p10_columnCode 6 := by decide +kernel

private theorem R09p10_column_07 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 7)=R09p10_columnCode 7 := by decide +kernel

private theorem R09p10_column_08 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 8)=R09p10_columnCode 8 := by decide +kernel

private theorem R09p10_column_09 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 9)=R09p10_columnCode 9 := by decide +kernel

private theorem R09p10_column_10 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 10)=R09p10_columnCode 10 := by decide +kernel

private theorem R09p10_column_11 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 11)=R09p10_columnCode 11 := by decide +kernel

private theorem R09p10_column_12 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 12)=R09p10_columnCode 12 := by decide +kernel

private theorem R09p10_column_13 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 13)=R09p10_columnCode 13 := by decide +kernel

private theorem R09p10_column_14 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 14)=R09p10_columnCode 14 := by decide +kernel

private theorem R09p10_column_15 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 15)=R09p10_columnCode 15 := by decide +kernel

private theorem R09p10_column_16 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 16)=R09p10_columnCode 16 := by decide +kernel

private theorem R09p10_column_17 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 17)=R09p10_columnCode 17 := by decide +kernel

private theorem R09p10_column_18 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 18)=R09p10_columnCode 18 := by decide +kernel

private theorem R09p10_column_19 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 19)=R09p10_columnCode 19 := by decide +kernel

private theorem R09p10_column_20 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 20)=R09p10_columnCode 20 := by decide +kernel

private theorem R09p10_column_21 : reversePack 32 (fun j : Fin 22 => R09p10_digit j 21)=R09p10_columnCode 21 := by decide +kernel

theorem R09p10_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R09p10_digit j i)=R09p10_columnCode i := by
  intro i
  fin_cases i
  · exact R09p10_column_00
  · exact R09p10_column_01
  · exact R09p10_column_02
  · exact R09p10_column_03
  · exact R09p10_column_04
  · exact R09p10_column_05
  · exact R09p10_column_06
  · exact R09p10_column_07
  · exact R09p10_column_08
  · exact R09p10_column_09
  · exact R09p10_column_10
  · exact R09p10_column_11
  · exact R09p10_column_12
  · exact R09p10_column_13
  · exact R09p10_column_14
  · exact R09p10_column_15
  · exact R09p10_column_16
  · exact R09p10_column_17
  · exact R09p10_column_18
  · exact R09p10_column_19
  · exact R09p10_column_20
  · exact R09p10_column_21

def R09p10_data : PackedData 22 2 32 where
  raw := R09p10_digit
  digit_lt := R09p10_bound
  rowCode := R09p10_rowCode
  columnCode := R09p10_columnCode
  row_binding := R09p10_row_binding
  column_binding := R09p10_column_binding

def R09p11_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 906226
  | 1 => 2441586
  | 2 => 4035064
  | 3 => 569844
  | 4 => 406323
  | 5 => 1960784
  | 6 => 405936
  | 7 => 3367280
  | 8 => 1813376
  | 9 => 1831840
  | 10 => 1629699
  | 11 => 3484371
  | 12 => 414499
  | 13 => 2667139
  | 14 => 3051936
  | 15 => 4072307
  | 16 => 475632
  | 17 => 2077315
  | 18 => 147952
  | 19 => 1601536
  | 20 => 1048576
  | 21 => 561795
  | _ => 0

def R09p11_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40564857930746583943334207684608
  | 1 => 40564857930746583943334207684641
  | 2 => 32768
  | 3 => 1024
  | 4 => 1239186744072886693722620961
  | 5 => 1239187925781435303060341793
  | 6 => 1239186744072886692647830561
  | 7 => 40566097043112194684878973862913
  | 8 => 1239187925781436402605524001
  | 9 => 40564857930746583979618124955649
  | 10 => 1125899906842624
  | 11 => 37155796470988800
  | 12 => 40604471975405339876279656154113
  | 13 => 39652804699221253151314182144
  | 14 => 40853230223391246324124876833
  | 15 => 40564857894147054787076747723777
  | 16 => 39894552083347878061278241
  | 17 => 1277873552009104536162533376
  | 18 => 39933512759716740072473633
  | 19 => 40604472013183118818830681408513
  | 20 => 1307303404890558292399430304768
  | 21 => 38996453000653370819616
  | _ => 0

def R09p11_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267690533777846612805906629632
  | 1 => 1267690532596102035398442647553
  | 2 => 1277873587749670045135963169
  | 3 => 39654014805596459666486854656
  | 4 => 41832509702121663978089881829376
  | 5 => 38723443207067777663796256
  | 6 => 39895769532427911480508416
  | 7 => 39932367872635001252085793
  | 8 => 1218639157369964069920
  | 9 => 1210144457681317963760672
  | 10 => 41832469807532760360812544001056
  | 11 => 41832508532118475449703428292641
  | 12 => 41832471016495436308891139342336
  | 13 => 41832469808713314827898181387265
  | 14 => 1210143304758679452025857
  | 15 => 41832509739900595805862671451169
  | 16 => 39933548464254619151794176
  | 17 => 41832469808713314827898216023072
  | 18 => 39933548464254619118206976
  | 19 => 36318243456032
  | 20 => 32
  | 21 => 41832469808713314826798669759488
  | _ => 0

def R09p11_digit (i j : Fin 22) : ℕ := packedDigit 1 (R09p11_lowColumnCode j) i.val

private theorem R09p11_bound_00 : ∀ j : Fin 22,R09p11_digit 0 j<2 := by decide +kernel

private theorem R09p11_bound_01 : ∀ j : Fin 22,R09p11_digit 1 j<2 := by decide +kernel

private theorem R09p11_bound_02 : ∀ j : Fin 22,R09p11_digit 2 j<2 := by decide +kernel

private theorem R09p11_bound_03 : ∀ j : Fin 22,R09p11_digit 3 j<2 := by decide +kernel

private theorem R09p11_bound_04 : ∀ j : Fin 22,R09p11_digit 4 j<2 := by decide +kernel

private theorem R09p11_bound_05 : ∀ j : Fin 22,R09p11_digit 5 j<2 := by decide +kernel

private theorem R09p11_bound_06 : ∀ j : Fin 22,R09p11_digit 6 j<2 := by decide +kernel

private theorem R09p11_bound_07 : ∀ j : Fin 22,R09p11_digit 7 j<2 := by decide +kernel

private theorem R09p11_bound_08 : ∀ j : Fin 22,R09p11_digit 8 j<2 := by decide +kernel

private theorem R09p11_bound_09 : ∀ j : Fin 22,R09p11_digit 9 j<2 := by decide +kernel

private theorem R09p11_bound_10 : ∀ j : Fin 22,R09p11_digit 10 j<2 := by decide +kernel

private theorem R09p11_bound_11 : ∀ j : Fin 22,R09p11_digit 11 j<2 := by decide +kernel

private theorem R09p11_bound_12 : ∀ j : Fin 22,R09p11_digit 12 j<2 := by decide +kernel

private theorem R09p11_bound_13 : ∀ j : Fin 22,R09p11_digit 13 j<2 := by decide +kernel

private theorem R09p11_bound_14 : ∀ j : Fin 22,R09p11_digit 14 j<2 := by decide +kernel

private theorem R09p11_bound_15 : ∀ j : Fin 22,R09p11_digit 15 j<2 := by decide +kernel

private theorem R09p11_bound_16 : ∀ j : Fin 22,R09p11_digit 16 j<2 := by decide +kernel

private theorem R09p11_bound_17 : ∀ j : Fin 22,R09p11_digit 17 j<2 := by decide +kernel

private theorem R09p11_bound_18 : ∀ j : Fin 22,R09p11_digit 18 j<2 := by decide +kernel

private theorem R09p11_bound_19 : ∀ j : Fin 22,R09p11_digit 19 j<2 := by decide +kernel

private theorem R09p11_bound_20 : ∀ j : Fin 22,R09p11_digit 20 j<2 := by decide +kernel

private theorem R09p11_bound_21 : ∀ j : Fin 22,R09p11_digit 21 j<2 := by decide +kernel

theorem R09p11_bound : ∀ i j : Fin 22,R09p11_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R09p11_bound_00 j
  · exact R09p11_bound_01 j
  · exact R09p11_bound_02 j
  · exact R09p11_bound_03 j
  · exact R09p11_bound_04 j
  · exact R09p11_bound_05 j
  · exact R09p11_bound_06 j
  · exact R09p11_bound_07 j
  · exact R09p11_bound_08 j
  · exact R09p11_bound_09 j
  · exact R09p11_bound_10 j
  · exact R09p11_bound_11 j
  · exact R09p11_bound_12 j
  · exact R09p11_bound_13 j
  · exact R09p11_bound_14 j
  · exact R09p11_bound_15 j
  · exact R09p11_bound_16 j
  · exact R09p11_bound_17 j
  · exact R09p11_bound_18 j
  · exact R09p11_bound_19 j
  · exact R09p11_bound_20 j
  · exact R09p11_bound_21 j

private theorem R09p11_row_00 : pack 32 (R09p11_digit 0)=R09p11_rowCode 0 := by decide +kernel

private theorem R09p11_row_01 : pack 32 (R09p11_digit 1)=R09p11_rowCode 1 := by decide +kernel

private theorem R09p11_row_02 : pack 32 (R09p11_digit 2)=R09p11_rowCode 2 := by decide +kernel

private theorem R09p11_row_03 : pack 32 (R09p11_digit 3)=R09p11_rowCode 3 := by decide +kernel

private theorem R09p11_row_04 : pack 32 (R09p11_digit 4)=R09p11_rowCode 4 := by decide +kernel

private theorem R09p11_row_05 : pack 32 (R09p11_digit 5)=R09p11_rowCode 5 := by decide +kernel

private theorem R09p11_row_06 : pack 32 (R09p11_digit 6)=R09p11_rowCode 6 := by decide +kernel

private theorem R09p11_row_07 : pack 32 (R09p11_digit 7)=R09p11_rowCode 7 := by decide +kernel

private theorem R09p11_row_08 : pack 32 (R09p11_digit 8)=R09p11_rowCode 8 := by decide +kernel

private theorem R09p11_row_09 : pack 32 (R09p11_digit 9)=R09p11_rowCode 9 := by decide +kernel

private theorem R09p11_row_10 : pack 32 (R09p11_digit 10)=R09p11_rowCode 10 := by decide +kernel

private theorem R09p11_row_11 : pack 32 (R09p11_digit 11)=R09p11_rowCode 11 := by decide +kernel

private theorem R09p11_row_12 : pack 32 (R09p11_digit 12)=R09p11_rowCode 12 := by decide +kernel

private theorem R09p11_row_13 : pack 32 (R09p11_digit 13)=R09p11_rowCode 13 := by decide +kernel

private theorem R09p11_row_14 : pack 32 (R09p11_digit 14)=R09p11_rowCode 14 := by decide +kernel

private theorem R09p11_row_15 : pack 32 (R09p11_digit 15)=R09p11_rowCode 15 := by decide +kernel

private theorem R09p11_row_16 : pack 32 (R09p11_digit 16)=R09p11_rowCode 16 := by decide +kernel

private theorem R09p11_row_17 : pack 32 (R09p11_digit 17)=R09p11_rowCode 17 := by decide +kernel

private theorem R09p11_row_18 : pack 32 (R09p11_digit 18)=R09p11_rowCode 18 := by decide +kernel

private theorem R09p11_row_19 : pack 32 (R09p11_digit 19)=R09p11_rowCode 19 := by decide +kernel

private theorem R09p11_row_20 : pack 32 (R09p11_digit 20)=R09p11_rowCode 20 := by decide +kernel

private theorem R09p11_row_21 : pack 32 (R09p11_digit 21)=R09p11_rowCode 21 := by decide +kernel

theorem R09p11_row_binding : ∀ i : Fin 22,pack 32 (R09p11_digit i)=R09p11_rowCode i := by
  intro i
  fin_cases i
  · exact R09p11_row_00
  · exact R09p11_row_01
  · exact R09p11_row_02
  · exact R09p11_row_03
  · exact R09p11_row_04
  · exact R09p11_row_05
  · exact R09p11_row_06
  · exact R09p11_row_07
  · exact R09p11_row_08
  · exact R09p11_row_09
  · exact R09p11_row_10
  · exact R09p11_row_11
  · exact R09p11_row_12
  · exact R09p11_row_13
  · exact R09p11_row_14
  · exact R09p11_row_15
  · exact R09p11_row_16
  · exact R09p11_row_17
  · exact R09p11_row_18
  · exact R09p11_row_19
  · exact R09p11_row_20
  · exact R09p11_row_21

private theorem R09p11_column_00 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 0)=R09p11_columnCode 0 := by decide +kernel

private theorem R09p11_column_01 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 1)=R09p11_columnCode 1 := by decide +kernel

private theorem R09p11_column_02 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 2)=R09p11_columnCode 2 := by decide +kernel

private theorem R09p11_column_03 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 3)=R09p11_columnCode 3 := by decide +kernel

private theorem R09p11_column_04 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 4)=R09p11_columnCode 4 := by decide +kernel

private theorem R09p11_column_05 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 5)=R09p11_columnCode 5 := by decide +kernel

private theorem R09p11_column_06 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 6)=R09p11_columnCode 6 := by decide +kernel

private theorem R09p11_column_07 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 7)=R09p11_columnCode 7 := by decide +kernel

private theorem R09p11_column_08 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 8)=R09p11_columnCode 8 := by decide +kernel

private theorem R09p11_column_09 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 9)=R09p11_columnCode 9 := by decide +kernel

private theorem R09p11_column_10 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 10)=R09p11_columnCode 10 := by decide +kernel

private theorem R09p11_column_11 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 11)=R09p11_columnCode 11 := by decide +kernel

private theorem R09p11_column_12 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 12)=R09p11_columnCode 12 := by decide +kernel

private theorem R09p11_column_13 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 13)=R09p11_columnCode 13 := by decide +kernel

private theorem R09p11_column_14 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 14)=R09p11_columnCode 14 := by decide +kernel

private theorem R09p11_column_15 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 15)=R09p11_columnCode 15 := by decide +kernel

private theorem R09p11_column_16 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 16)=R09p11_columnCode 16 := by decide +kernel

private theorem R09p11_column_17 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 17)=R09p11_columnCode 17 := by decide +kernel

private theorem R09p11_column_18 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 18)=R09p11_columnCode 18 := by decide +kernel

private theorem R09p11_column_19 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 19)=R09p11_columnCode 19 := by decide +kernel

private theorem R09p11_column_20 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 20)=R09p11_columnCode 20 := by decide +kernel

private theorem R09p11_column_21 : reversePack 32 (fun j : Fin 22 => R09p11_digit j 21)=R09p11_columnCode 21 := by decide +kernel

theorem R09p11_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R09p11_digit j i)=R09p11_columnCode i := by
  intro i
  fin_cases i
  · exact R09p11_column_00
  · exact R09p11_column_01
  · exact R09p11_column_02
  · exact R09p11_column_03
  · exact R09p11_column_04
  · exact R09p11_column_05
  · exact R09p11_column_06
  · exact R09p11_column_07
  · exact R09p11_column_08
  · exact R09p11_column_09
  · exact R09p11_column_10
  · exact R09p11_column_11
  · exact R09p11_column_12
  · exact R09p11_column_13
  · exact R09p11_column_14
  · exact R09p11_column_15
  · exact R09p11_column_16
  · exact R09p11_column_17
  · exact R09p11_column_18
  · exact R09p11_column_19
  · exact R09p11_column_20
  · exact R09p11_column_21

def R09p11_data : PackedData 22 2 32 where
  raw := R09p11_digit
  digit_lt := R09p11_bound
  rowCode := R09p11_rowCode
  columnCode := R09p11_columnCode
  row_binding := R09p11_row_binding
  column_binding := R09p11_column_binding

def R10p01_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2097280
  | 1 => 16897
  | 2 => 2097283
  | 3 => 3047424
  | 4 => 3571848
  | 5 => 3178500
  | 6 => 294912
  | 7 => 2152512
  | 8 => 2260992
  | 9 => 1086336
  | 10 => 2381968
  | 11 => 1315488
  | 12 => 2130432
  | 13 => 2393088
  | 14 => 2361344
  | 15 => 2134016
  | 16 => 2097152
  | 17 => 1146880
  | 18 => 180224
  | 19 => 2523136
  | 20 => 1220608
  | 21 => 1048576
  | _ => 0

def R10p01_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1056
  | 1 => 1024
  | 2 => 33554432
  | 3 => 1048576
  | 4 => 1125899906842624
  | 5 => 36028797018963968
  | 6 => 34359738368
  | 7 => 37189881298945025
  | 8 => 35184372088832
  | 9 => 1188985485997899808
  | 10 => 36893488147419103232
  | 11 => 1180592746651677884416
  | 12 => 37778969052872819343360
  | 13 => 1267650600228229401496703205376
  | 14 => 1237940039286506209165705248
  | 15 => 1308541344967852927630504394752
  | 16 => 38685626227668133590597632
  | 17 => 1308502621524646951667887013888
  | 18 => 39614082474654432359603011584
  | 19 => 32768
  | 20 => 41832508493157833981506222030848
  | 21 => 39615329180522803786358490113
  | _ => 0

def R10p01_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1180591620717411303425
  | 1 => 40564819207304493769433469157376
  | 2 => 41832469808712161870108617080833
  | 3 => 1074824193
  | 4 => 1237941219877000993385250849
  | 5 => 39614081257132168797845717025
  | 6 => 1073774592
  | 7 => 37778933024076874121217
  | 8 => 1074790401
  | 9 => 1218638065554883084320
  | 10 => 38686806820449969640603649
  | 11 => 1210107564192035564978208
  | 12 => 1152921505680588801
  | 13 => 36028798092738561
  | 14 => 1125899906875393
  | 15 => 35185445830657
  | 16 => 1
  | 17 => 1107296288
  | 18 => 35434528768
  | 19 => 1074823169
  | 20 => 1100586418208
  | 21 => 32
  | _ => 0

def R10p01_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10p01_lowColumnCode j) i.val

private theorem R10p01_bound_00 : ∀ j : Fin 22,R10p01_digit 0 j<2 := by decide +kernel

private theorem R10p01_bound_01 : ∀ j : Fin 22,R10p01_digit 1 j<2 := by decide +kernel

private theorem R10p01_bound_02 : ∀ j : Fin 22,R10p01_digit 2 j<2 := by decide +kernel

private theorem R10p01_bound_03 : ∀ j : Fin 22,R10p01_digit 3 j<2 := by decide +kernel

private theorem R10p01_bound_04 : ∀ j : Fin 22,R10p01_digit 4 j<2 := by decide +kernel

private theorem R10p01_bound_05 : ∀ j : Fin 22,R10p01_digit 5 j<2 := by decide +kernel

private theorem R10p01_bound_06 : ∀ j : Fin 22,R10p01_digit 6 j<2 := by decide +kernel

private theorem R10p01_bound_07 : ∀ j : Fin 22,R10p01_digit 7 j<2 := by decide +kernel

private theorem R10p01_bound_08 : ∀ j : Fin 22,R10p01_digit 8 j<2 := by decide +kernel

private theorem R10p01_bound_09 : ∀ j : Fin 22,R10p01_digit 9 j<2 := by decide +kernel

private theorem R10p01_bound_10 : ∀ j : Fin 22,R10p01_digit 10 j<2 := by decide +kernel

private theorem R10p01_bound_11 : ∀ j : Fin 22,R10p01_digit 11 j<2 := by decide +kernel

private theorem R10p01_bound_12 : ∀ j : Fin 22,R10p01_digit 12 j<2 := by decide +kernel

private theorem R10p01_bound_13 : ∀ j : Fin 22,R10p01_digit 13 j<2 := by decide +kernel

private theorem R10p01_bound_14 : ∀ j : Fin 22,R10p01_digit 14 j<2 := by decide +kernel

private theorem R10p01_bound_15 : ∀ j : Fin 22,R10p01_digit 15 j<2 := by decide +kernel

private theorem R10p01_bound_16 : ∀ j : Fin 22,R10p01_digit 16 j<2 := by decide +kernel

private theorem R10p01_bound_17 : ∀ j : Fin 22,R10p01_digit 17 j<2 := by decide +kernel

private theorem R10p01_bound_18 : ∀ j : Fin 22,R10p01_digit 18 j<2 := by decide +kernel

private theorem R10p01_bound_19 : ∀ j : Fin 22,R10p01_digit 19 j<2 := by decide +kernel

private theorem R10p01_bound_20 : ∀ j : Fin 22,R10p01_digit 20 j<2 := by decide +kernel

private theorem R10p01_bound_21 : ∀ j : Fin 22,R10p01_digit 21 j<2 := by decide +kernel

theorem R10p01_bound : ∀ i j : Fin 22,R10p01_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10p01_bound_00 j
  · exact R10p01_bound_01 j
  · exact R10p01_bound_02 j
  · exact R10p01_bound_03 j
  · exact R10p01_bound_04 j
  · exact R10p01_bound_05 j
  · exact R10p01_bound_06 j
  · exact R10p01_bound_07 j
  · exact R10p01_bound_08 j
  · exact R10p01_bound_09 j
  · exact R10p01_bound_10 j
  · exact R10p01_bound_11 j
  · exact R10p01_bound_12 j
  · exact R10p01_bound_13 j
  · exact R10p01_bound_14 j
  · exact R10p01_bound_15 j
  · exact R10p01_bound_16 j
  · exact R10p01_bound_17 j
  · exact R10p01_bound_18 j
  · exact R10p01_bound_19 j
  · exact R10p01_bound_20 j
  · exact R10p01_bound_21 j

private theorem R10p01_row_00 : pack 32 (R10p01_digit 0)=R10p01_rowCode 0 := by decide +kernel

private theorem R10p01_row_01 : pack 32 (R10p01_digit 1)=R10p01_rowCode 1 := by decide +kernel

private theorem R10p01_row_02 : pack 32 (R10p01_digit 2)=R10p01_rowCode 2 := by decide +kernel

private theorem R10p01_row_03 : pack 32 (R10p01_digit 3)=R10p01_rowCode 3 := by decide +kernel

private theorem R10p01_row_04 : pack 32 (R10p01_digit 4)=R10p01_rowCode 4 := by decide +kernel

private theorem R10p01_row_05 : pack 32 (R10p01_digit 5)=R10p01_rowCode 5 := by decide +kernel

private theorem R10p01_row_06 : pack 32 (R10p01_digit 6)=R10p01_rowCode 6 := by decide +kernel

private theorem R10p01_row_07 : pack 32 (R10p01_digit 7)=R10p01_rowCode 7 := by decide +kernel

private theorem R10p01_row_08 : pack 32 (R10p01_digit 8)=R10p01_rowCode 8 := by decide +kernel

private theorem R10p01_row_09 : pack 32 (R10p01_digit 9)=R10p01_rowCode 9 := by decide +kernel

private theorem R10p01_row_10 : pack 32 (R10p01_digit 10)=R10p01_rowCode 10 := by decide +kernel

private theorem R10p01_row_11 : pack 32 (R10p01_digit 11)=R10p01_rowCode 11 := by decide +kernel

private theorem R10p01_row_12 : pack 32 (R10p01_digit 12)=R10p01_rowCode 12 := by decide +kernel

private theorem R10p01_row_13 : pack 32 (R10p01_digit 13)=R10p01_rowCode 13 := by decide +kernel

private theorem R10p01_row_14 : pack 32 (R10p01_digit 14)=R10p01_rowCode 14 := by decide +kernel

private theorem R10p01_row_15 : pack 32 (R10p01_digit 15)=R10p01_rowCode 15 := by decide +kernel

private theorem R10p01_row_16 : pack 32 (R10p01_digit 16)=R10p01_rowCode 16 := by decide +kernel

private theorem R10p01_row_17 : pack 32 (R10p01_digit 17)=R10p01_rowCode 17 := by decide +kernel

private theorem R10p01_row_18 : pack 32 (R10p01_digit 18)=R10p01_rowCode 18 := by decide +kernel

private theorem R10p01_row_19 : pack 32 (R10p01_digit 19)=R10p01_rowCode 19 := by decide +kernel

private theorem R10p01_row_20 : pack 32 (R10p01_digit 20)=R10p01_rowCode 20 := by decide +kernel

private theorem R10p01_row_21 : pack 32 (R10p01_digit 21)=R10p01_rowCode 21 := by decide +kernel

theorem R10p01_row_binding : ∀ i : Fin 22,pack 32 (R10p01_digit i)=R10p01_rowCode i := by
  intro i
  fin_cases i
  · exact R10p01_row_00
  · exact R10p01_row_01
  · exact R10p01_row_02
  · exact R10p01_row_03
  · exact R10p01_row_04
  · exact R10p01_row_05
  · exact R10p01_row_06
  · exact R10p01_row_07
  · exact R10p01_row_08
  · exact R10p01_row_09
  · exact R10p01_row_10
  · exact R10p01_row_11
  · exact R10p01_row_12
  · exact R10p01_row_13
  · exact R10p01_row_14
  · exact R10p01_row_15
  · exact R10p01_row_16
  · exact R10p01_row_17
  · exact R10p01_row_18
  · exact R10p01_row_19
  · exact R10p01_row_20
  · exact R10p01_row_21

private theorem R10p01_column_00 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 0)=R10p01_columnCode 0 := by decide +kernel

private theorem R10p01_column_01 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 1)=R10p01_columnCode 1 := by decide +kernel

private theorem R10p01_column_02 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 2)=R10p01_columnCode 2 := by decide +kernel

private theorem R10p01_column_03 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 3)=R10p01_columnCode 3 := by decide +kernel

private theorem R10p01_column_04 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 4)=R10p01_columnCode 4 := by decide +kernel

private theorem R10p01_column_05 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 5)=R10p01_columnCode 5 := by decide +kernel

private theorem R10p01_column_06 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 6)=R10p01_columnCode 6 := by decide +kernel

private theorem R10p01_column_07 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 7)=R10p01_columnCode 7 := by decide +kernel

private theorem R10p01_column_08 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 8)=R10p01_columnCode 8 := by decide +kernel

private theorem R10p01_column_09 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 9)=R10p01_columnCode 9 := by decide +kernel

private theorem R10p01_column_10 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 10)=R10p01_columnCode 10 := by decide +kernel

private theorem R10p01_column_11 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 11)=R10p01_columnCode 11 := by decide +kernel

private theorem R10p01_column_12 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 12)=R10p01_columnCode 12 := by decide +kernel

private theorem R10p01_column_13 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 13)=R10p01_columnCode 13 := by decide +kernel

private theorem R10p01_column_14 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 14)=R10p01_columnCode 14 := by decide +kernel

private theorem R10p01_column_15 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 15)=R10p01_columnCode 15 := by decide +kernel

private theorem R10p01_column_16 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 16)=R10p01_columnCode 16 := by decide +kernel

private theorem R10p01_column_17 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 17)=R10p01_columnCode 17 := by decide +kernel

private theorem R10p01_column_18 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 18)=R10p01_columnCode 18 := by decide +kernel

private theorem R10p01_column_19 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 19)=R10p01_columnCode 19 := by decide +kernel

private theorem R10p01_column_20 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 20)=R10p01_columnCode 20 := by decide +kernel

private theorem R10p01_column_21 : reversePack 32 (fun j : Fin 22 => R10p01_digit j 21)=R10p01_columnCode 21 := by decide +kernel

theorem R10p01_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10p01_digit j i)=R10p01_columnCode i := by
  intro i
  fin_cases i
  · exact R10p01_column_00
  · exact R10p01_column_01
  · exact R10p01_column_02
  · exact R10p01_column_03
  · exact R10p01_column_04
  · exact R10p01_column_05
  · exact R10p01_column_06
  · exact R10p01_column_07
  · exact R10p01_column_08
  · exact R10p01_column_09
  · exact R10p01_column_10
  · exact R10p01_column_11
  · exact R10p01_column_12
  · exact R10p01_column_13
  · exact R10p01_column_14
  · exact R10p01_column_15
  · exact R10p01_column_16
  · exact R10p01_column_17
  · exact R10p01_column_18
  · exact R10p01_column_19
  · exact R10p01_column_20
  · exact R10p01_column_21

def R10p01_data : PackedData 22 2 32 where
  raw := R10p01_digit
  digit_lt := R10p01_bound
  rowCode := R10p01_rowCode
  columnCode := R10p01_columnCode
  row_binding := R10p01_row_binding
  column_binding := R10p01_column_binding

def R10p02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2414977
  | 1 => 301824
  | 2 => 3940352
  | 3 => 3317891
  | 4 => 2588896
  | 5 => 3205568
  | 6 => 1409128
  | 7 => 2152512
  | 8 => 2288068
  | 9 => 1086336
  | 10 => 2381968
  | 11 => 1315488
  | 12 => 2130432
  | 13 => 2121728
  | 14 => 2361344
  | 15 => 3522560
  | 16 => 2417664
  | 17 => 1146880
  | 18 => 180224
  | 19 => 3395584
  | 20 => 1220608
  | 21 => 1048576
  | _ => 0

def R10p02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 32769
  | 1 => 32768
  | 2 => 1099511627776
  | 3 => 1073741824
  | 4 => 1125899906842624
  | 5 => 36028798093754368
  | 6 => 1134979710976
  | 7 => 37190980844158977
  | 8 => 36283917271073
  | 9 => 1188985485997899808
  | 10 => 1208925819614629174706176
  | 11 => 1180592747751223066657
  | 12 => 39614081257169358712429608993
  | 13 => 1267651809190942505372842230784
  | 14 => 40853268038063641839238381569
  | 15 => 1308542553856779054112259997729
  | 16 => 39652804662291699888599072768
  | 17 => 1308502621524646951667887013888
  | 18 => 1247885380253001748317217
  | 19 => 1024
  | 20 => 41872122612193898013261228442624
  | 21 => 39615329180522803786358490113
  | _ => 0

def R10p02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40564819208520827117879045423105
  | 1 => 38047570737378656256
  | 2 => 1099511661601
  | 3 => 41832469808712161871209203499041
  | 4 => 1247885343098304856096769
  | 5 => 38996418098856844066849
  | 6 => 1239186744036857862342869024
  | 7 => 37778933024076874121217
  | 8 => 39614120253550267653617090561
  | 9 => 1218638065554883084320
  | 10 => 38686806820449969640603649
  | 11 => 1210107564192035564978208
  | 12 => 1152921505680588801
  | 13 => 1133871366145
  | 14 => 1125899906875393
  | 15 => 35467067425
  | 16 => 36029931964104705
  | 17 => 1107296288
  | 18 => 35434528768
  | 19 => 35219840172065
  | 20 => 1100586418208
  | 21 => 32
  | _ => 0

def R10p02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10p02_lowColumnCode j) i.val

private theorem R10p02_bound_00 : ∀ j : Fin 22,R10p02_digit 0 j<2 := by decide +kernel

private theorem R10p02_bound_01 : ∀ j : Fin 22,R10p02_digit 1 j<2 := by decide +kernel

private theorem R10p02_bound_02 : ∀ j : Fin 22,R10p02_digit 2 j<2 := by decide +kernel

private theorem R10p02_bound_03 : ∀ j : Fin 22,R10p02_digit 3 j<2 := by decide +kernel

private theorem R10p02_bound_04 : ∀ j : Fin 22,R10p02_digit 4 j<2 := by decide +kernel

private theorem R10p02_bound_05 : ∀ j : Fin 22,R10p02_digit 5 j<2 := by decide +kernel

private theorem R10p02_bound_06 : ∀ j : Fin 22,R10p02_digit 6 j<2 := by decide +kernel

private theorem R10p02_bound_07 : ∀ j : Fin 22,R10p02_digit 7 j<2 := by decide +kernel

private theorem R10p02_bound_08 : ∀ j : Fin 22,R10p02_digit 8 j<2 := by decide +kernel

private theorem R10p02_bound_09 : ∀ j : Fin 22,R10p02_digit 9 j<2 := by decide +kernel

private theorem R10p02_bound_10 : ∀ j : Fin 22,R10p02_digit 10 j<2 := by decide +kernel

private theorem R10p02_bound_11 : ∀ j : Fin 22,R10p02_digit 11 j<2 := by decide +kernel

private theorem R10p02_bound_12 : ∀ j : Fin 22,R10p02_digit 12 j<2 := by decide +kernel

private theorem R10p02_bound_13 : ∀ j : Fin 22,R10p02_digit 13 j<2 := by decide +kernel

private theorem R10p02_bound_14 : ∀ j : Fin 22,R10p02_digit 14 j<2 := by decide +kernel

private theorem R10p02_bound_15 : ∀ j : Fin 22,R10p02_digit 15 j<2 := by decide +kernel

private theorem R10p02_bound_16 : ∀ j : Fin 22,R10p02_digit 16 j<2 := by decide +kernel

private theorem R10p02_bound_17 : ∀ j : Fin 22,R10p02_digit 17 j<2 := by decide +kernel

private theorem R10p02_bound_18 : ∀ j : Fin 22,R10p02_digit 18 j<2 := by decide +kernel

private theorem R10p02_bound_19 : ∀ j : Fin 22,R10p02_digit 19 j<2 := by decide +kernel

private theorem R10p02_bound_20 : ∀ j : Fin 22,R10p02_digit 20 j<2 := by decide +kernel

private theorem R10p02_bound_21 : ∀ j : Fin 22,R10p02_digit 21 j<2 := by decide +kernel

theorem R10p02_bound : ∀ i j : Fin 22,R10p02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10p02_bound_00 j
  · exact R10p02_bound_01 j
  · exact R10p02_bound_02 j
  · exact R10p02_bound_03 j
  · exact R10p02_bound_04 j
  · exact R10p02_bound_05 j
  · exact R10p02_bound_06 j
  · exact R10p02_bound_07 j
  · exact R10p02_bound_08 j
  · exact R10p02_bound_09 j
  · exact R10p02_bound_10 j
  · exact R10p02_bound_11 j
  · exact R10p02_bound_12 j
  · exact R10p02_bound_13 j
  · exact R10p02_bound_14 j
  · exact R10p02_bound_15 j
  · exact R10p02_bound_16 j
  · exact R10p02_bound_17 j
  · exact R10p02_bound_18 j
  · exact R10p02_bound_19 j
  · exact R10p02_bound_20 j
  · exact R10p02_bound_21 j

private theorem R10p02_row_00 : pack 32 (R10p02_digit 0)=R10p02_rowCode 0 := by decide +kernel

private theorem R10p02_row_01 : pack 32 (R10p02_digit 1)=R10p02_rowCode 1 := by decide +kernel

private theorem R10p02_row_02 : pack 32 (R10p02_digit 2)=R10p02_rowCode 2 := by decide +kernel

private theorem R10p02_row_03 : pack 32 (R10p02_digit 3)=R10p02_rowCode 3 := by decide +kernel

private theorem R10p02_row_04 : pack 32 (R10p02_digit 4)=R10p02_rowCode 4 := by decide +kernel

private theorem R10p02_row_05 : pack 32 (R10p02_digit 5)=R10p02_rowCode 5 := by decide +kernel

private theorem R10p02_row_06 : pack 32 (R10p02_digit 6)=R10p02_rowCode 6 := by decide +kernel

private theorem R10p02_row_07 : pack 32 (R10p02_digit 7)=R10p02_rowCode 7 := by decide +kernel

private theorem R10p02_row_08 : pack 32 (R10p02_digit 8)=R10p02_rowCode 8 := by decide +kernel

private theorem R10p02_row_09 : pack 32 (R10p02_digit 9)=R10p02_rowCode 9 := by decide +kernel

private theorem R10p02_row_10 : pack 32 (R10p02_digit 10)=R10p02_rowCode 10 := by decide +kernel

private theorem R10p02_row_11 : pack 32 (R10p02_digit 11)=R10p02_rowCode 11 := by decide +kernel

private theorem R10p02_row_12 : pack 32 (R10p02_digit 12)=R10p02_rowCode 12 := by decide +kernel

private theorem R10p02_row_13 : pack 32 (R10p02_digit 13)=R10p02_rowCode 13 := by decide +kernel

private theorem R10p02_row_14 : pack 32 (R10p02_digit 14)=R10p02_rowCode 14 := by decide +kernel

private theorem R10p02_row_15 : pack 32 (R10p02_digit 15)=R10p02_rowCode 15 := by decide +kernel

private theorem R10p02_row_16 : pack 32 (R10p02_digit 16)=R10p02_rowCode 16 := by decide +kernel

private theorem R10p02_row_17 : pack 32 (R10p02_digit 17)=R10p02_rowCode 17 := by decide +kernel

private theorem R10p02_row_18 : pack 32 (R10p02_digit 18)=R10p02_rowCode 18 := by decide +kernel

private theorem R10p02_row_19 : pack 32 (R10p02_digit 19)=R10p02_rowCode 19 := by decide +kernel

private theorem R10p02_row_20 : pack 32 (R10p02_digit 20)=R10p02_rowCode 20 := by decide +kernel

private theorem R10p02_row_21 : pack 32 (R10p02_digit 21)=R10p02_rowCode 21 := by decide +kernel

theorem R10p02_row_binding : ∀ i : Fin 22,pack 32 (R10p02_digit i)=R10p02_rowCode i := by
  intro i
  fin_cases i
  · exact R10p02_row_00
  · exact R10p02_row_01
  · exact R10p02_row_02
  · exact R10p02_row_03
  · exact R10p02_row_04
  · exact R10p02_row_05
  · exact R10p02_row_06
  · exact R10p02_row_07
  · exact R10p02_row_08
  · exact R10p02_row_09
  · exact R10p02_row_10
  · exact R10p02_row_11
  · exact R10p02_row_12
  · exact R10p02_row_13
  · exact R10p02_row_14
  · exact R10p02_row_15
  · exact R10p02_row_16
  · exact R10p02_row_17
  · exact R10p02_row_18
  · exact R10p02_row_19
  · exact R10p02_row_20
  · exact R10p02_row_21

private theorem R10p02_column_00 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 0)=R10p02_columnCode 0 := by decide +kernel

private theorem R10p02_column_01 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 1)=R10p02_columnCode 1 := by decide +kernel

private theorem R10p02_column_02 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 2)=R10p02_columnCode 2 := by decide +kernel

private theorem R10p02_column_03 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 3)=R10p02_columnCode 3 := by decide +kernel

private theorem R10p02_column_04 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 4)=R10p02_columnCode 4 := by decide +kernel

private theorem R10p02_column_05 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 5)=R10p02_columnCode 5 := by decide +kernel

private theorem R10p02_column_06 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 6)=R10p02_columnCode 6 := by decide +kernel

private theorem R10p02_column_07 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 7)=R10p02_columnCode 7 := by decide +kernel

private theorem R10p02_column_08 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 8)=R10p02_columnCode 8 := by decide +kernel

private theorem R10p02_column_09 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 9)=R10p02_columnCode 9 := by decide +kernel

private theorem R10p02_column_10 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 10)=R10p02_columnCode 10 := by decide +kernel

private theorem R10p02_column_11 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 11)=R10p02_columnCode 11 := by decide +kernel

private theorem R10p02_column_12 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 12)=R10p02_columnCode 12 := by decide +kernel

private theorem R10p02_column_13 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 13)=R10p02_columnCode 13 := by decide +kernel

private theorem R10p02_column_14 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 14)=R10p02_columnCode 14 := by decide +kernel

private theorem R10p02_column_15 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 15)=R10p02_columnCode 15 := by decide +kernel

private theorem R10p02_column_16 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 16)=R10p02_columnCode 16 := by decide +kernel

private theorem R10p02_column_17 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 17)=R10p02_columnCode 17 := by decide +kernel

private theorem R10p02_column_18 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 18)=R10p02_columnCode 18 := by decide +kernel

private theorem R10p02_column_19 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 19)=R10p02_columnCode 19 := by decide +kernel

private theorem R10p02_column_20 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 20)=R10p02_columnCode 20 := by decide +kernel

private theorem R10p02_column_21 : reversePack 32 (fun j : Fin 22 => R10p02_digit j 21)=R10p02_columnCode 21 := by decide +kernel

theorem R10p02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10p02_digit j i)=R10p02_columnCode i := by
  intro i
  fin_cases i
  · exact R10p02_column_00
  · exact R10p02_column_01
  · exact R10p02_column_02
  · exact R10p02_column_03
  · exact R10p02_column_04
  · exact R10p02_column_05
  · exact R10p02_column_06
  · exact R10p02_column_07
  · exact R10p02_column_08
  · exact R10p02_column_09
  · exact R10p02_column_10
  · exact R10p02_column_11
  · exact R10p02_column_12
  · exact R10p02_column_13
  · exact R10p02_column_14
  · exact R10p02_column_15
  · exact R10p02_column_16
  · exact R10p02_column_17
  · exact R10p02_column_18
  · exact R10p02_column_19
  · exact R10p02_column_20
  · exact R10p02_column_21

def R10p02_data : PackedData 22 2 32 where
  raw := R10p02_digit
  digit_lt := R10p02_bound
  rowCode := R10p02_rowCode
  columnCode := R10p02_columnCode
  row_binding := R10p02_row_binding
  column_binding := R10p02_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches10

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches11
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R10p03_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3549344
  | 1 => 408320
  | 2 => 1207264
  | 3 => 2509312
  | 4 => 352865
  | 5 => 3344384
  | 6 => 3268608
  | 7 => 2805984
  | 8 => 2385920
  | 9 => 3434627
  | 10 => 2277376
  | 11 => 2533376
  | 12 => 3547584
  | 13 => 3620968
  | 14 => 3641796
  | 15 => 1465216
  | 16 => 1220608
  | 17 => 3491984
  | 18 => 3152544
  | 19 => 3239936
  | 20 => 2191360
  | 21 => 472064
  | _ => 0

def R10p03_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 35184373137408
  | 1 => 35184372088832
  | 2 => 1180591620717411303424
  | 3 => 36893488147419103232
  | 4 => 38685626227668133590597632
  | 5 => 1237940076178868456679015425
  | 6 => 1218638030403798041600
  | 7 => 1276664626189488806401410049
  | 8 => 38960676405179179861024
  | 9 => 1237977818217243232061916192
  | 10 => 40564819207303340847894502572032
  | 11 => 1276663444480976446587700257
  | 12 => 41873321867787511282171809628192
  | 13 => 41872085097715711019403736777761
  | 14 => 1307303404927415751750871712768
  | 15 => 1210106448390078945296384
  | 16 => 41872122575632415195187507101696
  | 17 => 40564820455226767510581595374625
  | 18 => 40564857931927174474435595894817
  | 19 => 34359738368
  | 20 => 40891954846034760346514752513
  | 21 => 1308541308369549840087678746625
  | _ => 0

def R10p03_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1210106412362346005561377
  | 1 => 38047571835817590784
  | 2 => 1247923390634989552926752
  | 3 => 1154047438874509313
  | 4 => 40564820454009245248119350788096
  | 5 => 1125899941445665
  | 6 => 1134978662433
  | 7 => 1247885343133523554337793
  | 8 => 1127033778241537
  | 9 => 41832469808712162997142395322401
  | 10 => 35434528769
  | 11 => 1127000493293569
  | 12 => 38996416972921504825377
  | 13 => 1239186744036857895629914145
  | 14 => 39614120253549175804244557857
  | 15 => 1218639191488077004832
  | 16 => 1100586418208
  | 17 => 38686806820414785302069281
  | 18 => 1210107565317935471788065
  | 19 => 36318277009441
  | 20 => 36318277009409
  | 21 => 36065080937316352
  | _ => 0

def R10p03_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10p03_lowColumnCode j) i.val

private theorem R10p03_bound_00 : ∀ j : Fin 22,R10p03_digit 0 j<2 := by decide +kernel

private theorem R10p03_bound_01 : ∀ j : Fin 22,R10p03_digit 1 j<2 := by decide +kernel

private theorem R10p03_bound_02 : ∀ j : Fin 22,R10p03_digit 2 j<2 := by decide +kernel

private theorem R10p03_bound_03 : ∀ j : Fin 22,R10p03_digit 3 j<2 := by decide +kernel

private theorem R10p03_bound_04 : ∀ j : Fin 22,R10p03_digit 4 j<2 := by decide +kernel

private theorem R10p03_bound_05 : ∀ j : Fin 22,R10p03_digit 5 j<2 := by decide +kernel

private theorem R10p03_bound_06 : ∀ j : Fin 22,R10p03_digit 6 j<2 := by decide +kernel

private theorem R10p03_bound_07 : ∀ j : Fin 22,R10p03_digit 7 j<2 := by decide +kernel

private theorem R10p03_bound_08 : ∀ j : Fin 22,R10p03_digit 8 j<2 := by decide +kernel

private theorem R10p03_bound_09 : ∀ j : Fin 22,R10p03_digit 9 j<2 := by decide +kernel

private theorem R10p03_bound_10 : ∀ j : Fin 22,R10p03_digit 10 j<2 := by decide +kernel

private theorem R10p03_bound_11 : ∀ j : Fin 22,R10p03_digit 11 j<2 := by decide +kernel

private theorem R10p03_bound_12 : ∀ j : Fin 22,R10p03_digit 12 j<2 := by decide +kernel

private theorem R10p03_bound_13 : ∀ j : Fin 22,R10p03_digit 13 j<2 := by decide +kernel

private theorem R10p03_bound_14 : ∀ j : Fin 22,R10p03_digit 14 j<2 := by decide +kernel

private theorem R10p03_bound_15 : ∀ j : Fin 22,R10p03_digit 15 j<2 := by decide +kernel

private theorem R10p03_bound_16 : ∀ j : Fin 22,R10p03_digit 16 j<2 := by decide +kernel

private theorem R10p03_bound_17 : ∀ j : Fin 22,R10p03_digit 17 j<2 := by decide +kernel

private theorem R10p03_bound_18 : ∀ j : Fin 22,R10p03_digit 18 j<2 := by decide +kernel

private theorem R10p03_bound_19 : ∀ j : Fin 22,R10p03_digit 19 j<2 := by decide +kernel

private theorem R10p03_bound_20 : ∀ j : Fin 22,R10p03_digit 20 j<2 := by decide +kernel

private theorem R10p03_bound_21 : ∀ j : Fin 22,R10p03_digit 21 j<2 := by decide +kernel

theorem R10p03_bound : ∀ i j : Fin 22,R10p03_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10p03_bound_00 j
  · exact R10p03_bound_01 j
  · exact R10p03_bound_02 j
  · exact R10p03_bound_03 j
  · exact R10p03_bound_04 j
  · exact R10p03_bound_05 j
  · exact R10p03_bound_06 j
  · exact R10p03_bound_07 j
  · exact R10p03_bound_08 j
  · exact R10p03_bound_09 j
  · exact R10p03_bound_10 j
  · exact R10p03_bound_11 j
  · exact R10p03_bound_12 j
  · exact R10p03_bound_13 j
  · exact R10p03_bound_14 j
  · exact R10p03_bound_15 j
  · exact R10p03_bound_16 j
  · exact R10p03_bound_17 j
  · exact R10p03_bound_18 j
  · exact R10p03_bound_19 j
  · exact R10p03_bound_20 j
  · exact R10p03_bound_21 j

private theorem R10p03_row_00 : pack 32 (R10p03_digit 0)=R10p03_rowCode 0 := by decide +kernel

private theorem R10p03_row_01 : pack 32 (R10p03_digit 1)=R10p03_rowCode 1 := by decide +kernel

private theorem R10p03_row_02 : pack 32 (R10p03_digit 2)=R10p03_rowCode 2 := by decide +kernel

private theorem R10p03_row_03 : pack 32 (R10p03_digit 3)=R10p03_rowCode 3 := by decide +kernel

private theorem R10p03_row_04 : pack 32 (R10p03_digit 4)=R10p03_rowCode 4 := by decide +kernel

private theorem R10p03_row_05 : pack 32 (R10p03_digit 5)=R10p03_rowCode 5 := by decide +kernel

private theorem R10p03_row_06 : pack 32 (R10p03_digit 6)=R10p03_rowCode 6 := by decide +kernel

private theorem R10p03_row_07 : pack 32 (R10p03_digit 7)=R10p03_rowCode 7 := by decide +kernel

private theorem R10p03_row_08 : pack 32 (R10p03_digit 8)=R10p03_rowCode 8 := by decide +kernel

private theorem R10p03_row_09 : pack 32 (R10p03_digit 9)=R10p03_rowCode 9 := by decide +kernel

private theorem R10p03_row_10 : pack 32 (R10p03_digit 10)=R10p03_rowCode 10 := by decide +kernel

private theorem R10p03_row_11 : pack 32 (R10p03_digit 11)=R10p03_rowCode 11 := by decide +kernel

private theorem R10p03_row_12 : pack 32 (R10p03_digit 12)=R10p03_rowCode 12 := by decide +kernel

private theorem R10p03_row_13 : pack 32 (R10p03_digit 13)=R10p03_rowCode 13 := by decide +kernel

private theorem R10p03_row_14 : pack 32 (R10p03_digit 14)=R10p03_rowCode 14 := by decide +kernel

private theorem R10p03_row_15 : pack 32 (R10p03_digit 15)=R10p03_rowCode 15 := by decide +kernel

private theorem R10p03_row_16 : pack 32 (R10p03_digit 16)=R10p03_rowCode 16 := by decide +kernel

private theorem R10p03_row_17 : pack 32 (R10p03_digit 17)=R10p03_rowCode 17 := by decide +kernel

private theorem R10p03_row_18 : pack 32 (R10p03_digit 18)=R10p03_rowCode 18 := by decide +kernel

private theorem R10p03_row_19 : pack 32 (R10p03_digit 19)=R10p03_rowCode 19 := by decide +kernel

private theorem R10p03_row_20 : pack 32 (R10p03_digit 20)=R10p03_rowCode 20 := by decide +kernel

private theorem R10p03_row_21 : pack 32 (R10p03_digit 21)=R10p03_rowCode 21 := by decide +kernel

theorem R10p03_row_binding : ∀ i : Fin 22,pack 32 (R10p03_digit i)=R10p03_rowCode i := by
  intro i
  fin_cases i
  · exact R10p03_row_00
  · exact R10p03_row_01
  · exact R10p03_row_02
  · exact R10p03_row_03
  · exact R10p03_row_04
  · exact R10p03_row_05
  · exact R10p03_row_06
  · exact R10p03_row_07
  · exact R10p03_row_08
  · exact R10p03_row_09
  · exact R10p03_row_10
  · exact R10p03_row_11
  · exact R10p03_row_12
  · exact R10p03_row_13
  · exact R10p03_row_14
  · exact R10p03_row_15
  · exact R10p03_row_16
  · exact R10p03_row_17
  · exact R10p03_row_18
  · exact R10p03_row_19
  · exact R10p03_row_20
  · exact R10p03_row_21

private theorem R10p03_column_00 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 0)=R10p03_columnCode 0 := by decide +kernel

private theorem R10p03_column_01 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 1)=R10p03_columnCode 1 := by decide +kernel

private theorem R10p03_column_02 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 2)=R10p03_columnCode 2 := by decide +kernel

private theorem R10p03_column_03 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 3)=R10p03_columnCode 3 := by decide +kernel

private theorem R10p03_column_04 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 4)=R10p03_columnCode 4 := by decide +kernel

private theorem R10p03_column_05 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 5)=R10p03_columnCode 5 := by decide +kernel

private theorem R10p03_column_06 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 6)=R10p03_columnCode 6 := by decide +kernel

private theorem R10p03_column_07 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 7)=R10p03_columnCode 7 := by decide +kernel

private theorem R10p03_column_08 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 8)=R10p03_columnCode 8 := by decide +kernel

private theorem R10p03_column_09 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 9)=R10p03_columnCode 9 := by decide +kernel

private theorem R10p03_column_10 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 10)=R10p03_columnCode 10 := by decide +kernel

private theorem R10p03_column_11 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 11)=R10p03_columnCode 11 := by decide +kernel

private theorem R10p03_column_12 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 12)=R10p03_columnCode 12 := by decide +kernel

private theorem R10p03_column_13 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 13)=R10p03_columnCode 13 := by decide +kernel

private theorem R10p03_column_14 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 14)=R10p03_columnCode 14 := by decide +kernel

private theorem R10p03_column_15 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 15)=R10p03_columnCode 15 := by decide +kernel

private theorem R10p03_column_16 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 16)=R10p03_columnCode 16 := by decide +kernel

private theorem R10p03_column_17 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 17)=R10p03_columnCode 17 := by decide +kernel

private theorem R10p03_column_18 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 18)=R10p03_columnCode 18 := by decide +kernel

private theorem R10p03_column_19 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 19)=R10p03_columnCode 19 := by decide +kernel

private theorem R10p03_column_20 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 20)=R10p03_columnCode 20 := by decide +kernel

private theorem R10p03_column_21 : reversePack 32 (fun j : Fin 22 => R10p03_digit j 21)=R10p03_columnCode 21 := by decide +kernel

theorem R10p03_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10p03_digit j i)=R10p03_columnCode i := by
  intro i
  fin_cases i
  · exact R10p03_column_00
  · exact R10p03_column_01
  · exact R10p03_column_02
  · exact R10p03_column_03
  · exact R10p03_column_04
  · exact R10p03_column_05
  · exact R10p03_column_06
  · exact R10p03_column_07
  · exact R10p03_column_08
  · exact R10p03_column_09
  · exact R10p03_column_10
  · exact R10p03_column_11
  · exact R10p03_column_12
  · exact R10p03_column_13
  · exact R10p03_column_14
  · exact R10p03_column_15
  · exact R10p03_column_16
  · exact R10p03_column_17
  · exact R10p03_column_18
  · exact R10p03_column_19
  · exact R10p03_column_20
  · exact R10p03_column_21

def R10p03_data : PackedData 22 2 32 where
  raw := R10p03_digit
  digit_lt := R10p03_bound
  rowCode := R10p03_rowCode
  columnCode := R10p03_columnCode
  row_binding := R10p03_row_binding
  column_binding := R10p03_column_binding

def R10p04_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 194119
  | 1 => 3335655
  | 2 => 473600
  | 3 => 3349472
  | 4 => 3766996
  | 5 => 2799011
  | 6 => 915637
  | 7 => 2805984
  | 8 => 4052387
  | 9 => 3434627
  | 10 => 2277376
  | 11 => 2533376
  | 12 => 3547584
  | 13 => 327328
  | 14 => 3641796
  | 15 => 3416624
  | 16 => 2170568
  | 17 => 3491984
  | 18 => 3152544
  | 19 => 1247664
  | 20 => 2191360
  | 21 => 472064
  | _ => 0

def R10p04_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 36284991012897
  | 1 => 36283917271073
  | 2 => 1180591620718486093857
  | 3 => 1208925819614629174706176
  | 4 => 39652804662291699888599072768
  | 5 => 40852059112242901311230607392
  | 6 => 1210107564156885553676321
  | 7 => 40891917067102898523225489440
  | 8 => 39614082438876712118335340576
  | 9 => 1239186780930346008655725569
  | 10 => 40564820416266053951770641563681
  | 11 => 40891915885394383964321383424
  | 12 => 41833708957714160354295089759233
  | 13 => 41832469845348584585982892835873
  | 14 => 1267689285891351719996937994273
  | 15 => 1217522264696734875681
  | 16 => 41872123784521341322768740811776
  | 17 => 40604433289742254713644611830817
  | 18 => 40564857931927174474436668556288
  | 19 => 1134979710976
  | 20 => 40890745883321658668326354976
  | 21 => 1268928473780275660728751390752
  | _ => 0

def R10p04_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41872083926568823267766083518464
  | 1 => 41872085136710975034571109695521
  | 2 => 1154083688432041984
  | 3 => 1247923390669040087203873
  | 4 => 39652805844037404327726285857
  | 5 => 41832471017674911037967188362241
  | 6 => 40604473184293113082390708782080
  | 7 => 1247885343133523554337793
  | 8 => 41832471017674911036902069011489
  | 9 => 41832469808712162997142395322401
  | 10 => 35434528769
  | 11 => 1127000493293569
  | 12 => 38996416972921504825377
  | 13 => 1210107601347867435892736
  | 14 => 39614120253549175804244557857
  | 15 => 39894553200205366883811361
  | 16 => 1237978999998975335410434049
  | 17 => 38686806820414785302069281
  | 18 => 1210107565317935471788065
  | 19 => 39895769533517527537156128
  | 20 => 36318277009409
  | 21 => 36065080937316352
  | _ => 0

def R10p04_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10p04_lowColumnCode j) i.val

private theorem R10p04_bound_00 : ∀ j : Fin 22,R10p04_digit 0 j<2 := by decide +kernel

private theorem R10p04_bound_01 : ∀ j : Fin 22,R10p04_digit 1 j<2 := by decide +kernel

private theorem R10p04_bound_02 : ∀ j : Fin 22,R10p04_digit 2 j<2 := by decide +kernel

private theorem R10p04_bound_03 : ∀ j : Fin 22,R10p04_digit 3 j<2 := by decide +kernel

private theorem R10p04_bound_04 : ∀ j : Fin 22,R10p04_digit 4 j<2 := by decide +kernel

private theorem R10p04_bound_05 : ∀ j : Fin 22,R10p04_digit 5 j<2 := by decide +kernel

private theorem R10p04_bound_06 : ∀ j : Fin 22,R10p04_digit 6 j<2 := by decide +kernel

private theorem R10p04_bound_07 : ∀ j : Fin 22,R10p04_digit 7 j<2 := by decide +kernel

private theorem R10p04_bound_08 : ∀ j : Fin 22,R10p04_digit 8 j<2 := by decide +kernel

private theorem R10p04_bound_09 : ∀ j : Fin 22,R10p04_digit 9 j<2 := by decide +kernel

private theorem R10p04_bound_10 : ∀ j : Fin 22,R10p04_digit 10 j<2 := by decide +kernel

private theorem R10p04_bound_11 : ∀ j : Fin 22,R10p04_digit 11 j<2 := by decide +kernel

private theorem R10p04_bound_12 : ∀ j : Fin 22,R10p04_digit 12 j<2 := by decide +kernel

private theorem R10p04_bound_13 : ∀ j : Fin 22,R10p04_digit 13 j<2 := by decide +kernel

private theorem R10p04_bound_14 : ∀ j : Fin 22,R10p04_digit 14 j<2 := by decide +kernel

private theorem R10p04_bound_15 : ∀ j : Fin 22,R10p04_digit 15 j<2 := by decide +kernel

private theorem R10p04_bound_16 : ∀ j : Fin 22,R10p04_digit 16 j<2 := by decide +kernel

private theorem R10p04_bound_17 : ∀ j : Fin 22,R10p04_digit 17 j<2 := by decide +kernel

private theorem R10p04_bound_18 : ∀ j : Fin 22,R10p04_digit 18 j<2 := by decide +kernel

private theorem R10p04_bound_19 : ∀ j : Fin 22,R10p04_digit 19 j<2 := by decide +kernel

private theorem R10p04_bound_20 : ∀ j : Fin 22,R10p04_digit 20 j<2 := by decide +kernel

private theorem R10p04_bound_21 : ∀ j : Fin 22,R10p04_digit 21 j<2 := by decide +kernel

theorem R10p04_bound : ∀ i j : Fin 22,R10p04_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10p04_bound_00 j
  · exact R10p04_bound_01 j
  · exact R10p04_bound_02 j
  · exact R10p04_bound_03 j
  · exact R10p04_bound_04 j
  · exact R10p04_bound_05 j
  · exact R10p04_bound_06 j
  · exact R10p04_bound_07 j
  · exact R10p04_bound_08 j
  · exact R10p04_bound_09 j
  · exact R10p04_bound_10 j
  · exact R10p04_bound_11 j
  · exact R10p04_bound_12 j
  · exact R10p04_bound_13 j
  · exact R10p04_bound_14 j
  · exact R10p04_bound_15 j
  · exact R10p04_bound_16 j
  · exact R10p04_bound_17 j
  · exact R10p04_bound_18 j
  · exact R10p04_bound_19 j
  · exact R10p04_bound_20 j
  · exact R10p04_bound_21 j

private theorem R10p04_row_00 : pack 32 (R10p04_digit 0)=R10p04_rowCode 0 := by decide +kernel

private theorem R10p04_row_01 : pack 32 (R10p04_digit 1)=R10p04_rowCode 1 := by decide +kernel

private theorem R10p04_row_02 : pack 32 (R10p04_digit 2)=R10p04_rowCode 2 := by decide +kernel

private theorem R10p04_row_03 : pack 32 (R10p04_digit 3)=R10p04_rowCode 3 := by decide +kernel

private theorem R10p04_row_04 : pack 32 (R10p04_digit 4)=R10p04_rowCode 4 := by decide +kernel

private theorem R10p04_row_05 : pack 32 (R10p04_digit 5)=R10p04_rowCode 5 := by decide +kernel

private theorem R10p04_row_06 : pack 32 (R10p04_digit 6)=R10p04_rowCode 6 := by decide +kernel

private theorem R10p04_row_07 : pack 32 (R10p04_digit 7)=R10p04_rowCode 7 := by decide +kernel

private theorem R10p04_row_08 : pack 32 (R10p04_digit 8)=R10p04_rowCode 8 := by decide +kernel

private theorem R10p04_row_09 : pack 32 (R10p04_digit 9)=R10p04_rowCode 9 := by decide +kernel

private theorem R10p04_row_10 : pack 32 (R10p04_digit 10)=R10p04_rowCode 10 := by decide +kernel

private theorem R10p04_row_11 : pack 32 (R10p04_digit 11)=R10p04_rowCode 11 := by decide +kernel

private theorem R10p04_row_12 : pack 32 (R10p04_digit 12)=R10p04_rowCode 12 := by decide +kernel

private theorem R10p04_row_13 : pack 32 (R10p04_digit 13)=R10p04_rowCode 13 := by decide +kernel

private theorem R10p04_row_14 : pack 32 (R10p04_digit 14)=R10p04_rowCode 14 := by decide +kernel

private theorem R10p04_row_15 : pack 32 (R10p04_digit 15)=R10p04_rowCode 15 := by decide +kernel

private theorem R10p04_row_16 : pack 32 (R10p04_digit 16)=R10p04_rowCode 16 := by decide +kernel

private theorem R10p04_row_17 : pack 32 (R10p04_digit 17)=R10p04_rowCode 17 := by decide +kernel

private theorem R10p04_row_18 : pack 32 (R10p04_digit 18)=R10p04_rowCode 18 := by decide +kernel

private theorem R10p04_row_19 : pack 32 (R10p04_digit 19)=R10p04_rowCode 19 := by decide +kernel

private theorem R10p04_row_20 : pack 32 (R10p04_digit 20)=R10p04_rowCode 20 := by decide +kernel

private theorem R10p04_row_21 : pack 32 (R10p04_digit 21)=R10p04_rowCode 21 := by decide +kernel

theorem R10p04_row_binding : ∀ i : Fin 22,pack 32 (R10p04_digit i)=R10p04_rowCode i := by
  intro i
  fin_cases i
  · exact R10p04_row_00
  · exact R10p04_row_01
  · exact R10p04_row_02
  · exact R10p04_row_03
  · exact R10p04_row_04
  · exact R10p04_row_05
  · exact R10p04_row_06
  · exact R10p04_row_07
  · exact R10p04_row_08
  · exact R10p04_row_09
  · exact R10p04_row_10
  · exact R10p04_row_11
  · exact R10p04_row_12
  · exact R10p04_row_13
  · exact R10p04_row_14
  · exact R10p04_row_15
  · exact R10p04_row_16
  · exact R10p04_row_17
  · exact R10p04_row_18
  · exact R10p04_row_19
  · exact R10p04_row_20
  · exact R10p04_row_21

private theorem R10p04_column_00 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 0)=R10p04_columnCode 0 := by decide +kernel

private theorem R10p04_column_01 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 1)=R10p04_columnCode 1 := by decide +kernel

private theorem R10p04_column_02 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 2)=R10p04_columnCode 2 := by decide +kernel

private theorem R10p04_column_03 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 3)=R10p04_columnCode 3 := by decide +kernel

private theorem R10p04_column_04 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 4)=R10p04_columnCode 4 := by decide +kernel

private theorem R10p04_column_05 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 5)=R10p04_columnCode 5 := by decide +kernel

private theorem R10p04_column_06 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 6)=R10p04_columnCode 6 := by decide +kernel

private theorem R10p04_column_07 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 7)=R10p04_columnCode 7 := by decide +kernel

private theorem R10p04_column_08 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 8)=R10p04_columnCode 8 := by decide +kernel

private theorem R10p04_column_09 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 9)=R10p04_columnCode 9 := by decide +kernel

private theorem R10p04_column_10 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 10)=R10p04_columnCode 10 := by decide +kernel

private theorem R10p04_column_11 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 11)=R10p04_columnCode 11 := by decide +kernel

private theorem R10p04_column_12 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 12)=R10p04_columnCode 12 := by decide +kernel

private theorem R10p04_column_13 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 13)=R10p04_columnCode 13 := by decide +kernel

private theorem R10p04_column_14 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 14)=R10p04_columnCode 14 := by decide +kernel

private theorem R10p04_column_15 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 15)=R10p04_columnCode 15 := by decide +kernel

private theorem R10p04_column_16 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 16)=R10p04_columnCode 16 := by decide +kernel

private theorem R10p04_column_17 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 17)=R10p04_columnCode 17 := by decide +kernel

private theorem R10p04_column_18 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 18)=R10p04_columnCode 18 := by decide +kernel

private theorem R10p04_column_19 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 19)=R10p04_columnCode 19 := by decide +kernel

private theorem R10p04_column_20 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 20)=R10p04_columnCode 20 := by decide +kernel

private theorem R10p04_column_21 : reversePack 32 (fun j : Fin 22 => R10p04_digit j 21)=R10p04_columnCode 21 := by decide +kernel

theorem R10p04_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10p04_digit j i)=R10p04_columnCode i := by
  intro i
  fin_cases i
  · exact R10p04_column_00
  · exact R10p04_column_01
  · exact R10p04_column_02
  · exact R10p04_column_03
  · exact R10p04_column_04
  · exact R10p04_column_05
  · exact R10p04_column_06
  · exact R10p04_column_07
  · exact R10p04_column_08
  · exact R10p04_column_09
  · exact R10p04_column_10
  · exact R10p04_column_11
  · exact R10p04_column_12
  · exact R10p04_column_13
  · exact R10p04_column_14
  · exact R10p04_column_15
  · exact R10p04_column_16
  · exact R10p04_column_17
  · exact R10p04_column_18
  · exact R10p04_column_19
  · exact R10p04_column_20
  · exact R10p04_column_21

def R10p04_data : PackedData 22 2 32 where
  raw := R10p04_digit
  digit_lt := R10p04_bound
  rowCode := R10p04_rowCode
  columnCode := R10p04_columnCode
  row_binding := R10p04_row_binding
  column_binding := R10p04_column_binding

def R10p05_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1455976
  | 1 => 1309487
  | 2 => 629739
  | 3 => 2658253
  | 4 => 1716703
  | 5 => 3560173
  | 6 => 3944709
  | 7 => 2353295
  | 8 => 2714331
  | 9 => 3414958
  | 10 => 2627805
  | 11 => 3691295
  | 12 => 3545182
  | 13 => 1683181
  | 14 => 2937291
  | 15 => 3219854
  | 16 => 3307952
  | 17 => 4190157
  | 18 => 3070995
  | 19 => 3282808
  | 20 => 472064
  | 21 => 2170568
  | _ => 0

def R10p05_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1276626883035313105225679904
  | 1 => 1237978999997850569342452768
  | 2 => 38723443243130659544268832
  | 3 => 40604472013184307769166668006433
  | 4 => 40853230223427241001891135488
  | 5 => 39615290219845306757771428897
  | 6 => 40604471975405339842193755505665
  | 7 => 40564859140851806264697444926464
  | 8 => 39654014768738999216576168993
  | 9 => 40604471974223630238053220516897
  | 10 => 41873360514491108954743886610433
  | 11 => 40566097041932721082802343281696
  | 12 => 41873323038935589145196475974689
  | 13 => 1267690532596102036498995478561
  | 14 => 1277835771960313685999616032
  | 15 => 1276626882998157307679900704
  | 16 => 41832508530973623269763248555040
  | 17 => 1308542516077847154870140796961
  | 18 => 1268927227075487027312690462721
  | 19 => 1276626883035313070832387072
  | 20 => 39654013626193788151224336417
  | 21 => 40605711162112519275924395425792
  | _ => 0

def R10p05_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1239186782119332594165252128
  | 1 => 41873323037791854984963336175648
  | 2 => 41833708995494246298707264799744
  | 3 => 40605671267597365444990772184065
  | 4 => 41873360553450632474702344356896
  | 5 => 40605672476486254451993261146145
  | 6 => 40604433288597366541122577400865
  | 7 => 41873321830008580546215174733825
  | 8 => 41833746472157760830012687123457
  | 9 => 1308503831669105756651265228833
  | 10 => 40605709953185510709858616214529
  | 11 => 41873360514492261911467225252897
  | 12 => 1308541344929807642743406624801
  | 13 => 40605672476486291572572072969248
  | 14 => 41833707786567272636707902620673
  | 15 => 1308502622742132060532749893665
  | 16 => 39895769533553845747056673
  | 17 => 40605671267597365446124678186017
  | 18 => 41832508493157835107441528833025
  | 19 => 1277872408346999628244189217
  | 20 => 36065080937316352
  | 21 => 1237978999998975335410434049
  | _ => 0

def R10p05_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10p05_lowColumnCode j) i.val

private theorem R10p05_bound_00 : ∀ j : Fin 22,R10p05_digit 0 j<2 := by decide +kernel

private theorem R10p05_bound_01 : ∀ j : Fin 22,R10p05_digit 1 j<2 := by decide +kernel

private theorem R10p05_bound_02 : ∀ j : Fin 22,R10p05_digit 2 j<2 := by decide +kernel

private theorem R10p05_bound_03 : ∀ j : Fin 22,R10p05_digit 3 j<2 := by decide +kernel

private theorem R10p05_bound_04 : ∀ j : Fin 22,R10p05_digit 4 j<2 := by decide +kernel

private theorem R10p05_bound_05 : ∀ j : Fin 22,R10p05_digit 5 j<2 := by decide +kernel

private theorem R10p05_bound_06 : ∀ j : Fin 22,R10p05_digit 6 j<2 := by decide +kernel

private theorem R10p05_bound_07 : ∀ j : Fin 22,R10p05_digit 7 j<2 := by decide +kernel

private theorem R10p05_bound_08 : ∀ j : Fin 22,R10p05_digit 8 j<2 := by decide +kernel

private theorem R10p05_bound_09 : ∀ j : Fin 22,R10p05_digit 9 j<2 := by decide +kernel

private theorem R10p05_bound_10 : ∀ j : Fin 22,R10p05_digit 10 j<2 := by decide +kernel

private theorem R10p05_bound_11 : ∀ j : Fin 22,R10p05_digit 11 j<2 := by decide +kernel

private theorem R10p05_bound_12 : ∀ j : Fin 22,R10p05_digit 12 j<2 := by decide +kernel

private theorem R10p05_bound_13 : ∀ j : Fin 22,R10p05_digit 13 j<2 := by decide +kernel

private theorem R10p05_bound_14 : ∀ j : Fin 22,R10p05_digit 14 j<2 := by decide +kernel

private theorem R10p05_bound_15 : ∀ j : Fin 22,R10p05_digit 15 j<2 := by decide +kernel

private theorem R10p05_bound_16 : ∀ j : Fin 22,R10p05_digit 16 j<2 := by decide +kernel

private theorem R10p05_bound_17 : ∀ j : Fin 22,R10p05_digit 17 j<2 := by decide +kernel

private theorem R10p05_bound_18 : ∀ j : Fin 22,R10p05_digit 18 j<2 := by decide +kernel

private theorem R10p05_bound_19 : ∀ j : Fin 22,R10p05_digit 19 j<2 := by decide +kernel

private theorem R10p05_bound_20 : ∀ j : Fin 22,R10p05_digit 20 j<2 := by decide +kernel

private theorem R10p05_bound_21 : ∀ j : Fin 22,R10p05_digit 21 j<2 := by decide +kernel

theorem R10p05_bound : ∀ i j : Fin 22,R10p05_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10p05_bound_00 j
  · exact R10p05_bound_01 j
  · exact R10p05_bound_02 j
  · exact R10p05_bound_03 j
  · exact R10p05_bound_04 j
  · exact R10p05_bound_05 j
  · exact R10p05_bound_06 j
  · exact R10p05_bound_07 j
  · exact R10p05_bound_08 j
  · exact R10p05_bound_09 j
  · exact R10p05_bound_10 j
  · exact R10p05_bound_11 j
  · exact R10p05_bound_12 j
  · exact R10p05_bound_13 j
  · exact R10p05_bound_14 j
  · exact R10p05_bound_15 j
  · exact R10p05_bound_16 j
  · exact R10p05_bound_17 j
  · exact R10p05_bound_18 j
  · exact R10p05_bound_19 j
  · exact R10p05_bound_20 j
  · exact R10p05_bound_21 j

private theorem R10p05_row_00 : pack 32 (R10p05_digit 0)=R10p05_rowCode 0 := by decide +kernel

private theorem R10p05_row_01 : pack 32 (R10p05_digit 1)=R10p05_rowCode 1 := by decide +kernel

private theorem R10p05_row_02 : pack 32 (R10p05_digit 2)=R10p05_rowCode 2 := by decide +kernel

private theorem R10p05_row_03 : pack 32 (R10p05_digit 3)=R10p05_rowCode 3 := by decide +kernel

private theorem R10p05_row_04 : pack 32 (R10p05_digit 4)=R10p05_rowCode 4 := by decide +kernel

private theorem R10p05_row_05 : pack 32 (R10p05_digit 5)=R10p05_rowCode 5 := by decide +kernel

private theorem R10p05_row_06 : pack 32 (R10p05_digit 6)=R10p05_rowCode 6 := by decide +kernel

private theorem R10p05_row_07 : pack 32 (R10p05_digit 7)=R10p05_rowCode 7 := by decide +kernel

private theorem R10p05_row_08 : pack 32 (R10p05_digit 8)=R10p05_rowCode 8 := by decide +kernel

private theorem R10p05_row_09 : pack 32 (R10p05_digit 9)=R10p05_rowCode 9 := by decide +kernel

private theorem R10p05_row_10 : pack 32 (R10p05_digit 10)=R10p05_rowCode 10 := by decide +kernel

private theorem R10p05_row_11 : pack 32 (R10p05_digit 11)=R10p05_rowCode 11 := by decide +kernel

private theorem R10p05_row_12 : pack 32 (R10p05_digit 12)=R10p05_rowCode 12 := by decide +kernel

private theorem R10p05_row_13 : pack 32 (R10p05_digit 13)=R10p05_rowCode 13 := by decide +kernel

private theorem R10p05_row_14 : pack 32 (R10p05_digit 14)=R10p05_rowCode 14 := by decide +kernel

private theorem R10p05_row_15 : pack 32 (R10p05_digit 15)=R10p05_rowCode 15 := by decide +kernel

private theorem R10p05_row_16 : pack 32 (R10p05_digit 16)=R10p05_rowCode 16 := by decide +kernel

private theorem R10p05_row_17 : pack 32 (R10p05_digit 17)=R10p05_rowCode 17 := by decide +kernel

private theorem R10p05_row_18 : pack 32 (R10p05_digit 18)=R10p05_rowCode 18 := by decide +kernel

private theorem R10p05_row_19 : pack 32 (R10p05_digit 19)=R10p05_rowCode 19 := by decide +kernel

private theorem R10p05_row_20 : pack 32 (R10p05_digit 20)=R10p05_rowCode 20 := by decide +kernel

private theorem R10p05_row_21 : pack 32 (R10p05_digit 21)=R10p05_rowCode 21 := by decide +kernel

theorem R10p05_row_binding : ∀ i : Fin 22,pack 32 (R10p05_digit i)=R10p05_rowCode i := by
  intro i
  fin_cases i
  · exact R10p05_row_00
  · exact R10p05_row_01
  · exact R10p05_row_02
  · exact R10p05_row_03
  · exact R10p05_row_04
  · exact R10p05_row_05
  · exact R10p05_row_06
  · exact R10p05_row_07
  · exact R10p05_row_08
  · exact R10p05_row_09
  · exact R10p05_row_10
  · exact R10p05_row_11
  · exact R10p05_row_12
  · exact R10p05_row_13
  · exact R10p05_row_14
  · exact R10p05_row_15
  · exact R10p05_row_16
  · exact R10p05_row_17
  · exact R10p05_row_18
  · exact R10p05_row_19
  · exact R10p05_row_20
  · exact R10p05_row_21

private theorem R10p05_column_00 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 0)=R10p05_columnCode 0 := by decide +kernel

private theorem R10p05_column_01 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 1)=R10p05_columnCode 1 := by decide +kernel

private theorem R10p05_column_02 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 2)=R10p05_columnCode 2 := by decide +kernel

private theorem R10p05_column_03 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 3)=R10p05_columnCode 3 := by decide +kernel

private theorem R10p05_column_04 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 4)=R10p05_columnCode 4 := by decide +kernel

private theorem R10p05_column_05 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 5)=R10p05_columnCode 5 := by decide +kernel

private theorem R10p05_column_06 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 6)=R10p05_columnCode 6 := by decide +kernel

private theorem R10p05_column_07 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 7)=R10p05_columnCode 7 := by decide +kernel

private theorem R10p05_column_08 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 8)=R10p05_columnCode 8 := by decide +kernel

private theorem R10p05_column_09 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 9)=R10p05_columnCode 9 := by decide +kernel

private theorem R10p05_column_10 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 10)=R10p05_columnCode 10 := by decide +kernel

private theorem R10p05_column_11 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 11)=R10p05_columnCode 11 := by decide +kernel

private theorem R10p05_column_12 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 12)=R10p05_columnCode 12 := by decide +kernel

private theorem R10p05_column_13 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 13)=R10p05_columnCode 13 := by decide +kernel

private theorem R10p05_column_14 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 14)=R10p05_columnCode 14 := by decide +kernel

private theorem R10p05_column_15 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 15)=R10p05_columnCode 15 := by decide +kernel

private theorem R10p05_column_16 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 16)=R10p05_columnCode 16 := by decide +kernel

private theorem R10p05_column_17 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 17)=R10p05_columnCode 17 := by decide +kernel

private theorem R10p05_column_18 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 18)=R10p05_columnCode 18 := by decide +kernel

private theorem R10p05_column_19 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 19)=R10p05_columnCode 19 := by decide +kernel

private theorem R10p05_column_20 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 20)=R10p05_columnCode 20 := by decide +kernel

private theorem R10p05_column_21 : reversePack 32 (fun j : Fin 22 => R10p05_digit j 21)=R10p05_columnCode 21 := by decide +kernel

theorem R10p05_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10p05_digit j i)=R10p05_columnCode i := by
  intro i
  fin_cases i
  · exact R10p05_column_00
  · exact R10p05_column_01
  · exact R10p05_column_02
  · exact R10p05_column_03
  · exact R10p05_column_04
  · exact R10p05_column_05
  · exact R10p05_column_06
  · exact R10p05_column_07
  · exact R10p05_column_08
  · exact R10p05_column_09
  · exact R10p05_column_10
  · exact R10p05_column_11
  · exact R10p05_column_12
  · exact R10p05_column_13
  · exact R10p05_column_14
  · exact R10p05_column_15
  · exact R10p05_column_16
  · exact R10p05_column_17
  · exact R10p05_column_18
  · exact R10p05_column_19
  · exact R10p05_column_20
  · exact R10p05_column_21

def R10p05_data : PackedData 22 2 32 where
  raw := R10p05_digit
  digit_lt := R10p05_bound
  rowCode := R10p05_rowCode
  columnCode := R10p05_columnCode
  row_binding := R10p05_row_binding
  column_binding := R10p05_column_binding

def R10p06_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2764674
  | 1 => 3138501
  | 2 => 3128269
  | 3 => 962539
  | 4 => 2912478
  | 5 => 3058540
  | 6 => 684036
  | 7 => 2353295
  | 8 => 3248986
  | 9 => 3414958
  | 10 => 2627805
  | 11 => 3691295
  | 12 => 3545182
  | 13 => 3837803
  | 14 => 2937291
  | 15 => 2303142
  | 16 => 1136694
  | 17 => 4190157
  | 18 => 3070995
  | 19 => 2101840
  | 20 => 472064
  | 21 => 2170568
  | _ => 0

def R10p06_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1276626883035312004605707296
  | 1 => 1239187962710953345936293889
  | 2 => 39932332169257141299840032
  | 3 => 40564857894148243737412734321664
  | 4 => 40853230223427241001891135488
  | 5 => 1246741645000918161195008
  | 6 => 40604471975405339842193755505696
  | 7 => 40564857931889093160821305934881
  | 8 => 38686843748842079357273121
  | 9 => 40604471974223630238053220516897
  | 10 => 41833746471012908648904276344833
  | 11 => 40566097041932721081702865208321
  | 12 => 41873323038935589146295954048000
  | 13 => 1267689323633388932622923629601
  | 14 => 1277835771960312587529224224
  | 15 => 1276626882998158407225082912
  | 16 => 41832509739862549396245004157984
  | 17 => 1268927263710720722549847655457
  | 18 => 1268927227075487027311617803296
  | 19 => 1276626883035311971354313761
  | 20 => 39894590129757495693934592
  | 21 => 40605709953223593149441567097889
  | _ => 0

def R10p06_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267650601446904587662578942977
  | 1 => 40604433327558042911152853255169
  | 2 => 40605671267597329452477671572481
  | 3 => 41833708995494282293419390829568
  | 4 => 1308541346110398138694781404161
  | 5 => 40853268039216563310526759937
  | 6 => 39614081257132205115016479744
  | 7 => 41873321830008580546215174733825
  | 8 => 1268927263710720757699859972129
  | 9 => 1308503831669105756651265228833
  | 10 => 40605709953185510709858616214529
  | 11 => 41873360514492261911467225252897
  | 12 => 1308541344929807642743406624801
  | 13 => 41833708994313690671602467865633
  | 14 => 41833707786567272636707902620673
  | 15 => 1307265891591808835536626384897
  | 16 => 1307304576037410014174912708640
  | 17 => 40605671267597365446124678186017
  | 18 => 41832508493157835107441528833025
  | 19 => 38723406312487779731243009
  | 20 => 36065080937316352
  | 21 => 1237978999998975335410434049
  | _ => 0

def R10p06_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10p06_lowColumnCode j) i.val

private theorem R10p06_bound_00 : ∀ j : Fin 22,R10p06_digit 0 j<2 := by decide +kernel

private theorem R10p06_bound_01 : ∀ j : Fin 22,R10p06_digit 1 j<2 := by decide +kernel

private theorem R10p06_bound_02 : ∀ j : Fin 22,R10p06_digit 2 j<2 := by decide +kernel

private theorem R10p06_bound_03 : ∀ j : Fin 22,R10p06_digit 3 j<2 := by decide +kernel

private theorem R10p06_bound_04 : ∀ j : Fin 22,R10p06_digit 4 j<2 := by decide +kernel

private theorem R10p06_bound_05 : ∀ j : Fin 22,R10p06_digit 5 j<2 := by decide +kernel

private theorem R10p06_bound_06 : ∀ j : Fin 22,R10p06_digit 6 j<2 := by decide +kernel

private theorem R10p06_bound_07 : ∀ j : Fin 22,R10p06_digit 7 j<2 := by decide +kernel

private theorem R10p06_bound_08 : ∀ j : Fin 22,R10p06_digit 8 j<2 := by decide +kernel

private theorem R10p06_bound_09 : ∀ j : Fin 22,R10p06_digit 9 j<2 := by decide +kernel

private theorem R10p06_bound_10 : ∀ j : Fin 22,R10p06_digit 10 j<2 := by decide +kernel

private theorem R10p06_bound_11 : ∀ j : Fin 22,R10p06_digit 11 j<2 := by decide +kernel

private theorem R10p06_bound_12 : ∀ j : Fin 22,R10p06_digit 12 j<2 := by decide +kernel

private theorem R10p06_bound_13 : ∀ j : Fin 22,R10p06_digit 13 j<2 := by decide +kernel

private theorem R10p06_bound_14 : ∀ j : Fin 22,R10p06_digit 14 j<2 := by decide +kernel

private theorem R10p06_bound_15 : ∀ j : Fin 22,R10p06_digit 15 j<2 := by decide +kernel

private theorem R10p06_bound_16 : ∀ j : Fin 22,R10p06_digit 16 j<2 := by decide +kernel

private theorem R10p06_bound_17 : ∀ j : Fin 22,R10p06_digit 17 j<2 := by decide +kernel

private theorem R10p06_bound_18 : ∀ j : Fin 22,R10p06_digit 18 j<2 := by decide +kernel

private theorem R10p06_bound_19 : ∀ j : Fin 22,R10p06_digit 19 j<2 := by decide +kernel

private theorem R10p06_bound_20 : ∀ j : Fin 22,R10p06_digit 20 j<2 := by decide +kernel

private theorem R10p06_bound_21 : ∀ j : Fin 22,R10p06_digit 21 j<2 := by decide +kernel

theorem R10p06_bound : ∀ i j : Fin 22,R10p06_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10p06_bound_00 j
  · exact R10p06_bound_01 j
  · exact R10p06_bound_02 j
  · exact R10p06_bound_03 j
  · exact R10p06_bound_04 j
  · exact R10p06_bound_05 j
  · exact R10p06_bound_06 j
  · exact R10p06_bound_07 j
  · exact R10p06_bound_08 j
  · exact R10p06_bound_09 j
  · exact R10p06_bound_10 j
  · exact R10p06_bound_11 j
  · exact R10p06_bound_12 j
  · exact R10p06_bound_13 j
  · exact R10p06_bound_14 j
  · exact R10p06_bound_15 j
  · exact R10p06_bound_16 j
  · exact R10p06_bound_17 j
  · exact R10p06_bound_18 j
  · exact R10p06_bound_19 j
  · exact R10p06_bound_20 j
  · exact R10p06_bound_21 j

private theorem R10p06_row_00 : pack 32 (R10p06_digit 0)=R10p06_rowCode 0 := by decide +kernel

private theorem R10p06_row_01 : pack 32 (R10p06_digit 1)=R10p06_rowCode 1 := by decide +kernel

private theorem R10p06_row_02 : pack 32 (R10p06_digit 2)=R10p06_rowCode 2 := by decide +kernel

private theorem R10p06_row_03 : pack 32 (R10p06_digit 3)=R10p06_rowCode 3 := by decide +kernel

private theorem R10p06_row_04 : pack 32 (R10p06_digit 4)=R10p06_rowCode 4 := by decide +kernel

private theorem R10p06_row_05 : pack 32 (R10p06_digit 5)=R10p06_rowCode 5 := by decide +kernel

private theorem R10p06_row_06 : pack 32 (R10p06_digit 6)=R10p06_rowCode 6 := by decide +kernel

private theorem R10p06_row_07 : pack 32 (R10p06_digit 7)=R10p06_rowCode 7 := by decide +kernel

private theorem R10p06_row_08 : pack 32 (R10p06_digit 8)=R10p06_rowCode 8 := by decide +kernel

private theorem R10p06_row_09 : pack 32 (R10p06_digit 9)=R10p06_rowCode 9 := by decide +kernel

private theorem R10p06_row_10 : pack 32 (R10p06_digit 10)=R10p06_rowCode 10 := by decide +kernel

private theorem R10p06_row_11 : pack 32 (R10p06_digit 11)=R10p06_rowCode 11 := by decide +kernel

private theorem R10p06_row_12 : pack 32 (R10p06_digit 12)=R10p06_rowCode 12 := by decide +kernel

private theorem R10p06_row_13 : pack 32 (R10p06_digit 13)=R10p06_rowCode 13 := by decide +kernel

private theorem R10p06_row_14 : pack 32 (R10p06_digit 14)=R10p06_rowCode 14 := by decide +kernel

private theorem R10p06_row_15 : pack 32 (R10p06_digit 15)=R10p06_rowCode 15 := by decide +kernel

private theorem R10p06_row_16 : pack 32 (R10p06_digit 16)=R10p06_rowCode 16 := by decide +kernel

private theorem R10p06_row_17 : pack 32 (R10p06_digit 17)=R10p06_rowCode 17 := by decide +kernel

private theorem R10p06_row_18 : pack 32 (R10p06_digit 18)=R10p06_rowCode 18 := by decide +kernel

private theorem R10p06_row_19 : pack 32 (R10p06_digit 19)=R10p06_rowCode 19 := by decide +kernel

private theorem R10p06_row_20 : pack 32 (R10p06_digit 20)=R10p06_rowCode 20 := by decide +kernel

private theorem R10p06_row_21 : pack 32 (R10p06_digit 21)=R10p06_rowCode 21 := by decide +kernel

theorem R10p06_row_binding : ∀ i : Fin 22,pack 32 (R10p06_digit i)=R10p06_rowCode i := by
  intro i
  fin_cases i
  · exact R10p06_row_00
  · exact R10p06_row_01
  · exact R10p06_row_02
  · exact R10p06_row_03
  · exact R10p06_row_04
  · exact R10p06_row_05
  · exact R10p06_row_06
  · exact R10p06_row_07
  · exact R10p06_row_08
  · exact R10p06_row_09
  · exact R10p06_row_10
  · exact R10p06_row_11
  · exact R10p06_row_12
  · exact R10p06_row_13
  · exact R10p06_row_14
  · exact R10p06_row_15
  · exact R10p06_row_16
  · exact R10p06_row_17
  · exact R10p06_row_18
  · exact R10p06_row_19
  · exact R10p06_row_20
  · exact R10p06_row_21

private theorem R10p06_column_00 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 0)=R10p06_columnCode 0 := by decide +kernel

private theorem R10p06_column_01 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 1)=R10p06_columnCode 1 := by decide +kernel

private theorem R10p06_column_02 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 2)=R10p06_columnCode 2 := by decide +kernel

private theorem R10p06_column_03 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 3)=R10p06_columnCode 3 := by decide +kernel

private theorem R10p06_column_04 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 4)=R10p06_columnCode 4 := by decide +kernel

private theorem R10p06_column_05 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 5)=R10p06_columnCode 5 := by decide +kernel

private theorem R10p06_column_06 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 6)=R10p06_columnCode 6 := by decide +kernel

private theorem R10p06_column_07 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 7)=R10p06_columnCode 7 := by decide +kernel

private theorem R10p06_column_08 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 8)=R10p06_columnCode 8 := by decide +kernel

private theorem R10p06_column_09 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 9)=R10p06_columnCode 9 := by decide +kernel

private theorem R10p06_column_10 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 10)=R10p06_columnCode 10 := by decide +kernel

private theorem R10p06_column_11 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 11)=R10p06_columnCode 11 := by decide +kernel

private theorem R10p06_column_12 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 12)=R10p06_columnCode 12 := by decide +kernel

private theorem R10p06_column_13 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 13)=R10p06_columnCode 13 := by decide +kernel

private theorem R10p06_column_14 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 14)=R10p06_columnCode 14 := by decide +kernel

private theorem R10p06_column_15 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 15)=R10p06_columnCode 15 := by decide +kernel

private theorem R10p06_column_16 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 16)=R10p06_columnCode 16 := by decide +kernel

private theorem R10p06_column_17 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 17)=R10p06_columnCode 17 := by decide +kernel

private theorem R10p06_column_18 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 18)=R10p06_columnCode 18 := by decide +kernel

private theorem R10p06_column_19 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 19)=R10p06_columnCode 19 := by decide +kernel

private theorem R10p06_column_20 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 20)=R10p06_columnCode 20 := by decide +kernel

private theorem R10p06_column_21 : reversePack 32 (fun j : Fin 22 => R10p06_digit j 21)=R10p06_columnCode 21 := by decide +kernel

theorem R10p06_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10p06_digit j i)=R10p06_columnCode i := by
  intro i
  fin_cases i
  · exact R10p06_column_00
  · exact R10p06_column_01
  · exact R10p06_column_02
  · exact R10p06_column_03
  · exact R10p06_column_04
  · exact R10p06_column_05
  · exact R10p06_column_06
  · exact R10p06_column_07
  · exact R10p06_column_08
  · exact R10p06_column_09
  · exact R10p06_column_10
  · exact R10p06_column_11
  · exact R10p06_column_12
  · exact R10p06_column_13
  · exact R10p06_column_14
  · exact R10p06_column_15
  · exact R10p06_column_16
  · exact R10p06_column_17
  · exact R10p06_column_18
  · exact R10p06_column_19
  · exact R10p06_column_20
  · exact R10p06_column_21

def R10p06_data : PackedData 22 2 32 where
  raw := R10p06_digit
  digit_lt := R10p06_bound
  rowCode := R10p06_rowCode
  columnCode := R10p06_columnCode
  row_binding := R10p06_row_binding
  column_binding := R10p06_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches11

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches12
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def R10p07_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1419045
  | 1 => 1678755
  | 2 => 1429217
  | 3 => 1191434
  | 4 => 1455166
  | 5 => 1060346
  | 6 => 1218486
  | 7 => 1837548
  | 8 => 192226
  | 9 => 332034
  | 10 => 105254
  | 11 => 2158954
  | 12 => 2660943
  | 13 => 1992379
  | 14 => 929145
  | 15 => 564936
  | 16 => 1070254
  | 17 => 1316543
  | 18 => 639045
  | 19 => 1469494
  | 20 => 1136694
  | 21 => 2565712
  | _ => 0

def R10p07_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1276626884151078777926976545
  | 1 => 1307304576075492453690184335392
  | 2 => 1308542516077848280771087826945
  | 3 => 39933549653204920777605120
  | 4 => 41872122575632415195187507101696
  | 5 => 1307304577254931117752976409633
  | 6 => 40566057186303338663279505441792
  | 7 => 39932367872635002324780064
  | 8 => 1180628810634176233505
  | 9 => 40564857930746547915637773075457
  | 10 => 40604473222108937272376651973665
  | 11 => 1307264720446039102506466837536
  | 12 => 1267690532560398658603609751584
  | 13 => 40604433289777994155452670181377
  | 14 => 1308503830487396083241498706944
  | 15 => 1237977819407320534178858017
  | 16 => 41833707747570856790750383834145
  | 17 => 40604433289777958126656691404800
  | 18 => 40604471975404185828908428428289
  | 19 => 1237979036855273635857825824
  | 20 => 1307304576074302341239127704609
  | 21 => 40564819207304529798196128382976
  | _ => 0

def R10p07_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40604434497524375070870113124384
  | 1 => 41832471017674912162767616082976
  | 2 => 40564820455189874022435250012192
  | 3 => 1268888540268704859072647659552
  | 4 => 1308542516076730298412043370528
  | 5 => 1268928473816016192152797184032
  | 6 => 1307304577256082947408143581216
  | 7 => 40853269218655261422744798240
  | 8 => 1267651848114762577136929734656
  | 9 => 1267650600265122924828527984640
  | 10 => 1307265890449228755660062064640
  | 11 => 1268889787009159783824675045377
  | 12 => 41873321866608073744009998107649
  | 13 => 41833747643304683484581779768352
  | 14 => 40566097079710536017833186329600
  | 15 => 1237978999998975336450622464
  | 16 => 1308503831631094249930711105568
  | 17 => 41873361724561815687429051416608
  | 18 => 40604433326339404879683903292416
  | 19 => 1307304576037446008887038738464
  | 20 => 1307304576037410014174912708640
  | 21 => 38723406348482491924381697
  | _ => 0

def R10p07_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10p07_lowColumnCode j) i.val

private theorem R10p07_bound_00 : ∀ j : Fin 22,R10p07_digit 0 j<2 := by decide +kernel

private theorem R10p07_bound_01 : ∀ j : Fin 22,R10p07_digit 1 j<2 := by decide +kernel

private theorem R10p07_bound_02 : ∀ j : Fin 22,R10p07_digit 2 j<2 := by decide +kernel

private theorem R10p07_bound_03 : ∀ j : Fin 22,R10p07_digit 3 j<2 := by decide +kernel

private theorem R10p07_bound_04 : ∀ j : Fin 22,R10p07_digit 4 j<2 := by decide +kernel

private theorem R10p07_bound_05 : ∀ j : Fin 22,R10p07_digit 5 j<2 := by decide +kernel

private theorem R10p07_bound_06 : ∀ j : Fin 22,R10p07_digit 6 j<2 := by decide +kernel

private theorem R10p07_bound_07 : ∀ j : Fin 22,R10p07_digit 7 j<2 := by decide +kernel

private theorem R10p07_bound_08 : ∀ j : Fin 22,R10p07_digit 8 j<2 := by decide +kernel

private theorem R10p07_bound_09 : ∀ j : Fin 22,R10p07_digit 9 j<2 := by decide +kernel

private theorem R10p07_bound_10 : ∀ j : Fin 22,R10p07_digit 10 j<2 := by decide +kernel

private theorem R10p07_bound_11 : ∀ j : Fin 22,R10p07_digit 11 j<2 := by decide +kernel

private theorem R10p07_bound_12 : ∀ j : Fin 22,R10p07_digit 12 j<2 := by decide +kernel

private theorem R10p07_bound_13 : ∀ j : Fin 22,R10p07_digit 13 j<2 := by decide +kernel

private theorem R10p07_bound_14 : ∀ j : Fin 22,R10p07_digit 14 j<2 := by decide +kernel

private theorem R10p07_bound_15 : ∀ j : Fin 22,R10p07_digit 15 j<2 := by decide +kernel

private theorem R10p07_bound_16 : ∀ j : Fin 22,R10p07_digit 16 j<2 := by decide +kernel

private theorem R10p07_bound_17 : ∀ j : Fin 22,R10p07_digit 17 j<2 := by decide +kernel

private theorem R10p07_bound_18 : ∀ j : Fin 22,R10p07_digit 18 j<2 := by decide +kernel

private theorem R10p07_bound_19 : ∀ j : Fin 22,R10p07_digit 19 j<2 := by decide +kernel

private theorem R10p07_bound_20 : ∀ j : Fin 22,R10p07_digit 20 j<2 := by decide +kernel

private theorem R10p07_bound_21 : ∀ j : Fin 22,R10p07_digit 21 j<2 := by decide +kernel

theorem R10p07_bound : ∀ i j : Fin 22,R10p07_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10p07_bound_00 j
  · exact R10p07_bound_01 j
  · exact R10p07_bound_02 j
  · exact R10p07_bound_03 j
  · exact R10p07_bound_04 j
  · exact R10p07_bound_05 j
  · exact R10p07_bound_06 j
  · exact R10p07_bound_07 j
  · exact R10p07_bound_08 j
  · exact R10p07_bound_09 j
  · exact R10p07_bound_10 j
  · exact R10p07_bound_11 j
  · exact R10p07_bound_12 j
  · exact R10p07_bound_13 j
  · exact R10p07_bound_14 j
  · exact R10p07_bound_15 j
  · exact R10p07_bound_16 j
  · exact R10p07_bound_17 j
  · exact R10p07_bound_18 j
  · exact R10p07_bound_19 j
  · exact R10p07_bound_20 j
  · exact R10p07_bound_21 j

private theorem R10p07_row_00 : pack 32 (R10p07_digit 0)=R10p07_rowCode 0 := by decide +kernel

private theorem R10p07_row_01 : pack 32 (R10p07_digit 1)=R10p07_rowCode 1 := by decide +kernel

private theorem R10p07_row_02 : pack 32 (R10p07_digit 2)=R10p07_rowCode 2 := by decide +kernel

private theorem R10p07_row_03 : pack 32 (R10p07_digit 3)=R10p07_rowCode 3 := by decide +kernel

private theorem R10p07_row_04 : pack 32 (R10p07_digit 4)=R10p07_rowCode 4 := by decide +kernel

private theorem R10p07_row_05 : pack 32 (R10p07_digit 5)=R10p07_rowCode 5 := by decide +kernel

private theorem R10p07_row_06 : pack 32 (R10p07_digit 6)=R10p07_rowCode 6 := by decide +kernel

private theorem R10p07_row_07 : pack 32 (R10p07_digit 7)=R10p07_rowCode 7 := by decide +kernel

private theorem R10p07_row_08 : pack 32 (R10p07_digit 8)=R10p07_rowCode 8 := by decide +kernel

private theorem R10p07_row_09 : pack 32 (R10p07_digit 9)=R10p07_rowCode 9 := by decide +kernel

private theorem R10p07_row_10 : pack 32 (R10p07_digit 10)=R10p07_rowCode 10 := by decide +kernel

private theorem R10p07_row_11 : pack 32 (R10p07_digit 11)=R10p07_rowCode 11 := by decide +kernel

private theorem R10p07_row_12 : pack 32 (R10p07_digit 12)=R10p07_rowCode 12 := by decide +kernel

private theorem R10p07_row_13 : pack 32 (R10p07_digit 13)=R10p07_rowCode 13 := by decide +kernel

private theorem R10p07_row_14 : pack 32 (R10p07_digit 14)=R10p07_rowCode 14 := by decide +kernel

private theorem R10p07_row_15 : pack 32 (R10p07_digit 15)=R10p07_rowCode 15 := by decide +kernel

private theorem R10p07_row_16 : pack 32 (R10p07_digit 16)=R10p07_rowCode 16 := by decide +kernel

private theorem R10p07_row_17 : pack 32 (R10p07_digit 17)=R10p07_rowCode 17 := by decide +kernel

private theorem R10p07_row_18 : pack 32 (R10p07_digit 18)=R10p07_rowCode 18 := by decide +kernel

private theorem R10p07_row_19 : pack 32 (R10p07_digit 19)=R10p07_rowCode 19 := by decide +kernel

private theorem R10p07_row_20 : pack 32 (R10p07_digit 20)=R10p07_rowCode 20 := by decide +kernel

private theorem R10p07_row_21 : pack 32 (R10p07_digit 21)=R10p07_rowCode 21 := by decide +kernel

theorem R10p07_row_binding : ∀ i : Fin 22,pack 32 (R10p07_digit i)=R10p07_rowCode i := by
  intro i
  fin_cases i
  · exact R10p07_row_00
  · exact R10p07_row_01
  · exact R10p07_row_02
  · exact R10p07_row_03
  · exact R10p07_row_04
  · exact R10p07_row_05
  · exact R10p07_row_06
  · exact R10p07_row_07
  · exact R10p07_row_08
  · exact R10p07_row_09
  · exact R10p07_row_10
  · exact R10p07_row_11
  · exact R10p07_row_12
  · exact R10p07_row_13
  · exact R10p07_row_14
  · exact R10p07_row_15
  · exact R10p07_row_16
  · exact R10p07_row_17
  · exact R10p07_row_18
  · exact R10p07_row_19
  · exact R10p07_row_20
  · exact R10p07_row_21

private theorem R10p07_column_00 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 0)=R10p07_columnCode 0 := by decide +kernel

private theorem R10p07_column_01 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 1)=R10p07_columnCode 1 := by decide +kernel

private theorem R10p07_column_02 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 2)=R10p07_columnCode 2 := by decide +kernel

private theorem R10p07_column_03 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 3)=R10p07_columnCode 3 := by decide +kernel

private theorem R10p07_column_04 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 4)=R10p07_columnCode 4 := by decide +kernel

private theorem R10p07_column_05 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 5)=R10p07_columnCode 5 := by decide +kernel

private theorem R10p07_column_06 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 6)=R10p07_columnCode 6 := by decide +kernel

private theorem R10p07_column_07 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 7)=R10p07_columnCode 7 := by decide +kernel

private theorem R10p07_column_08 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 8)=R10p07_columnCode 8 := by decide +kernel

private theorem R10p07_column_09 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 9)=R10p07_columnCode 9 := by decide +kernel

private theorem R10p07_column_10 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 10)=R10p07_columnCode 10 := by decide +kernel

private theorem R10p07_column_11 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 11)=R10p07_columnCode 11 := by decide +kernel

private theorem R10p07_column_12 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 12)=R10p07_columnCode 12 := by decide +kernel

private theorem R10p07_column_13 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 13)=R10p07_columnCode 13 := by decide +kernel

private theorem R10p07_column_14 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 14)=R10p07_columnCode 14 := by decide +kernel

private theorem R10p07_column_15 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 15)=R10p07_columnCode 15 := by decide +kernel

private theorem R10p07_column_16 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 16)=R10p07_columnCode 16 := by decide +kernel

private theorem R10p07_column_17 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 17)=R10p07_columnCode 17 := by decide +kernel

private theorem R10p07_column_18 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 18)=R10p07_columnCode 18 := by decide +kernel

private theorem R10p07_column_19 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 19)=R10p07_columnCode 19 := by decide +kernel

private theorem R10p07_column_20 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 20)=R10p07_columnCode 20 := by decide +kernel

private theorem R10p07_column_21 : reversePack 32 (fun j : Fin 22 => R10p07_digit j 21)=R10p07_columnCode 21 := by decide +kernel

theorem R10p07_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10p07_digit j i)=R10p07_columnCode i := by
  intro i
  fin_cases i
  · exact R10p07_column_00
  · exact R10p07_column_01
  · exact R10p07_column_02
  · exact R10p07_column_03
  · exact R10p07_column_04
  · exact R10p07_column_05
  · exact R10p07_column_06
  · exact R10p07_column_07
  · exact R10p07_column_08
  · exact R10p07_column_09
  · exact R10p07_column_10
  · exact R10p07_column_11
  · exact R10p07_column_12
  · exact R10p07_column_13
  · exact R10p07_column_14
  · exact R10p07_column_15
  · exact R10p07_column_16
  · exact R10p07_column_17
  · exact R10p07_column_18
  · exact R10p07_column_19
  · exact R10p07_column_20
  · exact R10p07_column_21

def R10p07_data : PackedData 22 2 32 where
  raw := R10p07_digit
  digit_lt := R10p07_bound
  rowCode := R10p07_rowCode
  columnCode := R10p07_columnCode
  row_binding := R10p07_row_binding
  column_binding := R10p07_column_binding

def R10e02_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 529494
  | 1 => 1375767
  | 2 => 2166951
  | 3 => 3465429
  | 4 => 2330002
  | 5 => 3116564
  | 6 => 3501474
  | 7 => 3520646
  | 8 => 3118840
  | 9 => 2784741
  | 10 => 729115
  | 11 => 1871378
  | 12 => 3007314
  | 13 => 665528
  | 14 => 2449284
  | 15 => 959407
  | 16 => 2370936
  | 17 => 2441821
  | 18 => 1209691
  | 19 => 3663300
  | 20 => 852034
  | 21 => 3468051
  | _ => 0

def R10e02_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40566095870747786920344432968736
  | 1 => 41833707785350977568860233794593
  | 2 => 39652805842883355823701001249
  | 3 => 1277872407159141141663711232
  | 4 => 40566097041932757076380665020449
  | 5 => 1246741645002018712978432
  | 6 => 1308542516077847191119630204929
  | 7 => 39614120253549176938082370560
  | 8 => 40605672476523147940107394220032
  | 9 => 40564857931927174439251256279072
  | 10 => 40853231439758337647687237665
  | 11 => 40564820417409788147257947717664
  | 12 => 1237941219877037310553883681
  | 13 => 40605672475342557445324248481824
  | 14 => 40605709915407730642507228282912
  | 15 => 40604433326340593831083968069664
  | 16 => 1307303368293334907683970483200
  | 17 => 40852059112244062360077074432
  | 18 => 41872123822301462136061920575520
  | 19 => 1267650638045244865086733942785
  | 20 => 40605671228599794425798626148384
  | 21 => 40604473184294264877995409835008
  | _ => 0

def R10e02_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1307303404890557165365618541568
  | 1 => 41872122574416120198842418233376
  | 2 => 41872085098895113688718969405441
  | 3 => 40604472013146224169634383298593
  | 4 => 1267689287071979333193158361089
  | 5 => 39652766884549913133003604993
  | 6 => 1267651810371571280821539078177
  | 7 => 1307264682665954353195784372257
  | 8 => 1277873552045132199343719425
  | 9 => 40604434536482746794157611680769
  | 10 => 41833746433197083298899241731072
  | 11 => 1267689285855647145832900232224
  | 12 => 1267689323671435343374460158977
  | 13 => 1277835810006723303633323008
  | 14 => 39614082475807389081900449793
  | 15 => 41873323038972445444562075288576
  | 16 => 1277872407195169938682707969
  | 17 => 40605709952006070849595926151169
  | 18 => 41833746471012944714019539779616
  | 19 => 39614120253585170550762799137
  | 20 => 1267650638007161264453898503168
  | 21 => 41832508493195845454211674308641
  | _ => 0

def R10e02_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10e02_lowColumnCode j) i.val

private theorem R10e02_bound_00 : ∀ j : Fin 22,R10e02_digit 0 j<2 := by decide +kernel

private theorem R10e02_bound_01 : ∀ j : Fin 22,R10e02_digit 1 j<2 := by decide +kernel

private theorem R10e02_bound_02 : ∀ j : Fin 22,R10e02_digit 2 j<2 := by decide +kernel

private theorem R10e02_bound_03 : ∀ j : Fin 22,R10e02_digit 3 j<2 := by decide +kernel

private theorem R10e02_bound_04 : ∀ j : Fin 22,R10e02_digit 4 j<2 := by decide +kernel

private theorem R10e02_bound_05 : ∀ j : Fin 22,R10e02_digit 5 j<2 := by decide +kernel

private theorem R10e02_bound_06 : ∀ j : Fin 22,R10e02_digit 6 j<2 := by decide +kernel

private theorem R10e02_bound_07 : ∀ j : Fin 22,R10e02_digit 7 j<2 := by decide +kernel

private theorem R10e02_bound_08 : ∀ j : Fin 22,R10e02_digit 8 j<2 := by decide +kernel

private theorem R10e02_bound_09 : ∀ j : Fin 22,R10e02_digit 9 j<2 := by decide +kernel

private theorem R10e02_bound_10 : ∀ j : Fin 22,R10e02_digit 10 j<2 := by decide +kernel

private theorem R10e02_bound_11 : ∀ j : Fin 22,R10e02_digit 11 j<2 := by decide +kernel

private theorem R10e02_bound_12 : ∀ j : Fin 22,R10e02_digit 12 j<2 := by decide +kernel

private theorem R10e02_bound_13 : ∀ j : Fin 22,R10e02_digit 13 j<2 := by decide +kernel

private theorem R10e02_bound_14 : ∀ j : Fin 22,R10e02_digit 14 j<2 := by decide +kernel

private theorem R10e02_bound_15 : ∀ j : Fin 22,R10e02_digit 15 j<2 := by decide +kernel

private theorem R10e02_bound_16 : ∀ j : Fin 22,R10e02_digit 16 j<2 := by decide +kernel

private theorem R10e02_bound_17 : ∀ j : Fin 22,R10e02_digit 17 j<2 := by decide +kernel

private theorem R10e02_bound_18 : ∀ j : Fin 22,R10e02_digit 18 j<2 := by decide +kernel

private theorem R10e02_bound_19 : ∀ j : Fin 22,R10e02_digit 19 j<2 := by decide +kernel

private theorem R10e02_bound_20 : ∀ j : Fin 22,R10e02_digit 20 j<2 := by decide +kernel

private theorem R10e02_bound_21 : ∀ j : Fin 22,R10e02_digit 21 j<2 := by decide +kernel

theorem R10e02_bound : ∀ i j : Fin 22,R10e02_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10e02_bound_00 j
  · exact R10e02_bound_01 j
  · exact R10e02_bound_02 j
  · exact R10e02_bound_03 j
  · exact R10e02_bound_04 j
  · exact R10e02_bound_05 j
  · exact R10e02_bound_06 j
  · exact R10e02_bound_07 j
  · exact R10e02_bound_08 j
  · exact R10e02_bound_09 j
  · exact R10e02_bound_10 j
  · exact R10e02_bound_11 j
  · exact R10e02_bound_12 j
  · exact R10e02_bound_13 j
  · exact R10e02_bound_14 j
  · exact R10e02_bound_15 j
  · exact R10e02_bound_16 j
  · exact R10e02_bound_17 j
  · exact R10e02_bound_18 j
  · exact R10e02_bound_19 j
  · exact R10e02_bound_20 j
  · exact R10e02_bound_21 j

private theorem R10e02_row_00 : pack 32 (R10e02_digit 0)=R10e02_rowCode 0 := by decide +kernel

private theorem R10e02_row_01 : pack 32 (R10e02_digit 1)=R10e02_rowCode 1 := by decide +kernel

private theorem R10e02_row_02 : pack 32 (R10e02_digit 2)=R10e02_rowCode 2 := by decide +kernel

private theorem R10e02_row_03 : pack 32 (R10e02_digit 3)=R10e02_rowCode 3 := by decide +kernel

private theorem R10e02_row_04 : pack 32 (R10e02_digit 4)=R10e02_rowCode 4 := by decide +kernel

private theorem R10e02_row_05 : pack 32 (R10e02_digit 5)=R10e02_rowCode 5 := by decide +kernel

private theorem R10e02_row_06 : pack 32 (R10e02_digit 6)=R10e02_rowCode 6 := by decide +kernel

private theorem R10e02_row_07 : pack 32 (R10e02_digit 7)=R10e02_rowCode 7 := by decide +kernel

private theorem R10e02_row_08 : pack 32 (R10e02_digit 8)=R10e02_rowCode 8 := by decide +kernel

private theorem R10e02_row_09 : pack 32 (R10e02_digit 9)=R10e02_rowCode 9 := by decide +kernel

private theorem R10e02_row_10 : pack 32 (R10e02_digit 10)=R10e02_rowCode 10 := by decide +kernel

private theorem R10e02_row_11 : pack 32 (R10e02_digit 11)=R10e02_rowCode 11 := by decide +kernel

private theorem R10e02_row_12 : pack 32 (R10e02_digit 12)=R10e02_rowCode 12 := by decide +kernel

private theorem R10e02_row_13 : pack 32 (R10e02_digit 13)=R10e02_rowCode 13 := by decide +kernel

private theorem R10e02_row_14 : pack 32 (R10e02_digit 14)=R10e02_rowCode 14 := by decide +kernel

private theorem R10e02_row_15 : pack 32 (R10e02_digit 15)=R10e02_rowCode 15 := by decide +kernel

private theorem R10e02_row_16 : pack 32 (R10e02_digit 16)=R10e02_rowCode 16 := by decide +kernel

private theorem R10e02_row_17 : pack 32 (R10e02_digit 17)=R10e02_rowCode 17 := by decide +kernel

private theorem R10e02_row_18 : pack 32 (R10e02_digit 18)=R10e02_rowCode 18 := by decide +kernel

private theorem R10e02_row_19 : pack 32 (R10e02_digit 19)=R10e02_rowCode 19 := by decide +kernel

private theorem R10e02_row_20 : pack 32 (R10e02_digit 20)=R10e02_rowCode 20 := by decide +kernel

private theorem R10e02_row_21 : pack 32 (R10e02_digit 21)=R10e02_rowCode 21 := by decide +kernel

theorem R10e02_row_binding : ∀ i : Fin 22,pack 32 (R10e02_digit i)=R10e02_rowCode i := by
  intro i
  fin_cases i
  · exact R10e02_row_00
  · exact R10e02_row_01
  · exact R10e02_row_02
  · exact R10e02_row_03
  · exact R10e02_row_04
  · exact R10e02_row_05
  · exact R10e02_row_06
  · exact R10e02_row_07
  · exact R10e02_row_08
  · exact R10e02_row_09
  · exact R10e02_row_10
  · exact R10e02_row_11
  · exact R10e02_row_12
  · exact R10e02_row_13
  · exact R10e02_row_14
  · exact R10e02_row_15
  · exact R10e02_row_16
  · exact R10e02_row_17
  · exact R10e02_row_18
  · exact R10e02_row_19
  · exact R10e02_row_20
  · exact R10e02_row_21

private theorem R10e02_column_00 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 0)=R10e02_columnCode 0 := by decide +kernel

private theorem R10e02_column_01 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 1)=R10e02_columnCode 1 := by decide +kernel

private theorem R10e02_column_02 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 2)=R10e02_columnCode 2 := by decide +kernel

private theorem R10e02_column_03 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 3)=R10e02_columnCode 3 := by decide +kernel

private theorem R10e02_column_04 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 4)=R10e02_columnCode 4 := by decide +kernel

private theorem R10e02_column_05 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 5)=R10e02_columnCode 5 := by decide +kernel

private theorem R10e02_column_06 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 6)=R10e02_columnCode 6 := by decide +kernel

private theorem R10e02_column_07 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 7)=R10e02_columnCode 7 := by decide +kernel

private theorem R10e02_column_08 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 8)=R10e02_columnCode 8 := by decide +kernel

private theorem R10e02_column_09 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 9)=R10e02_columnCode 9 := by decide +kernel

private theorem R10e02_column_10 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 10)=R10e02_columnCode 10 := by decide +kernel

private theorem R10e02_column_11 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 11)=R10e02_columnCode 11 := by decide +kernel

private theorem R10e02_column_12 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 12)=R10e02_columnCode 12 := by decide +kernel

private theorem R10e02_column_13 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 13)=R10e02_columnCode 13 := by decide +kernel

private theorem R10e02_column_14 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 14)=R10e02_columnCode 14 := by decide +kernel

private theorem R10e02_column_15 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 15)=R10e02_columnCode 15 := by decide +kernel

private theorem R10e02_column_16 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 16)=R10e02_columnCode 16 := by decide +kernel

private theorem R10e02_column_17 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 17)=R10e02_columnCode 17 := by decide +kernel

private theorem R10e02_column_18 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 18)=R10e02_columnCode 18 := by decide +kernel

private theorem R10e02_column_19 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 19)=R10e02_columnCode 19 := by decide +kernel

private theorem R10e02_column_20 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 20)=R10e02_columnCode 20 := by decide +kernel

private theorem R10e02_column_21 : reversePack 32 (fun j : Fin 22 => R10e02_digit j 21)=R10e02_columnCode 21 := by decide +kernel

theorem R10e02_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10e02_digit j i)=R10e02_columnCode i := by
  intro i
  fin_cases i
  · exact R10e02_column_00
  · exact R10e02_column_01
  · exact R10e02_column_02
  · exact R10e02_column_03
  · exact R10e02_column_04
  · exact R10e02_column_05
  · exact R10e02_column_06
  · exact R10e02_column_07
  · exact R10e02_column_08
  · exact R10e02_column_09
  · exact R10e02_column_10
  · exact R10e02_column_11
  · exact R10e02_column_12
  · exact R10e02_column_13
  · exact R10e02_column_14
  · exact R10e02_column_15
  · exact R10e02_column_16
  · exact R10e02_column_17
  · exact R10e02_column_18
  · exact R10e02_column_19
  · exact R10e02_column_20
  · exact R10e02_column_21

def R10e02_data : PackedData 22 2 32 where
  raw := R10e02_digit
  digit_lt := R10e02_bound
  rowCode := R10e02_rowCode
  columnCode := R10e02_columnCode
  row_binding := R10e02_row_binding
  column_binding := R10e02_column_binding

def R10e04_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 3287053
  | 1 => 3205440
  | 2 => 1763661
  | 3 => 6622
  | 4 => 119915
  | 5 => 2226655
  | 6 => 1456954
  | 7 => 3804179
  | 8 => 2768861
  | 9 => 1749204
  | 10 => 3615327
  | 11 => 2921243
  | 12 => 1275997
  | 13 => 1773810
  | 14 => 844499
  | 15 => 1216873
  | 16 => 1642480
  | 17 => 431429
  | 18 => 3179830
  | 19 => 940508
  | 20 => 2109010
  | 21 => 2901829
  | _ => 0

def R10e04_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40564857931890282077038104806401
  | 1 => 1268888541485037045368826658816
  | 2 => 40605709914227140148788195263489
  | 3 => 39614119037254109056086344705
  | 4 => 1308503831669141786583262855168
  | 5 => 1239186780930346009729433600
  | 6 => 41872123822338320756461167215648
  | 7 => 39615291400436928574694391808
  | 8 => 40605711160930773572583738606624
  | 9 => 41832471017638018640535302963200
  | 10 => 41833747642122902913562742620160
  | 11 => 1307265890412335233462142272545
  | 12 => 39652804700374174621561290752
  | 13 => 1267650601409975105903619212321
  | 14 => 40604433289742217558913327301664
  | 15 => 1276664625072596064488391712
  | 16 => 1208963867150181142102016
  | 17 => 39652804700339271758774273025
  | 18 => 40604471975367329460240275996672
  | 19 => 40604434498703813805300542080000
  | 20 => 1239186782084428632973902881
  | 21 => 41833707747570892785496935628833
  | _ => 0

def R10e04_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40605671228599759523965593190433
  | 1 => 37815826478139432763425
  | 2 => 40605671266415584875105607484448
  | 3 => 1308541346147292751608235950080
  | 4 => 41833708994275643171269299404800
  | 5 => 41873360553450633600637717184513
  | 6 => 1268928434857609636370185224224
  | 7 => 41832508493157835072221723231265
  | 8 => 40605709953223593149407173805057
  | 9 => 39652805842883356889894093856
  | 10 => 41873360552234301378057689137185
  | 11 => 41833746433235129742637167313921
  | 12 => 40605709952004919090275110879264
  | 13 => 1267690533739800203118448215072
  | 14 => 41832508532118474323838921376768
  | 15 => 40566058394084271229088604094496
  | 16 => 39933549654330786323629088
  | 17 => 40604433326376334431778321235968
  | 18 => 1307304576074338370001752293409
  | 19 => 40890745919063350145893565440
  | 20 => 1267689323634579009888499793921
  | 21 => 40604433326377487318131840943105
  | _ => 0

def R10e04_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10e04_lowColumnCode j) i.val

private theorem R10e04_bound_00 : ∀ j : Fin 22,R10e04_digit 0 j<2 := by decide +kernel

private theorem R10e04_bound_01 : ∀ j : Fin 22,R10e04_digit 1 j<2 := by decide +kernel

private theorem R10e04_bound_02 : ∀ j : Fin 22,R10e04_digit 2 j<2 := by decide +kernel

private theorem R10e04_bound_03 : ∀ j : Fin 22,R10e04_digit 3 j<2 := by decide +kernel

private theorem R10e04_bound_04 : ∀ j : Fin 22,R10e04_digit 4 j<2 := by decide +kernel

private theorem R10e04_bound_05 : ∀ j : Fin 22,R10e04_digit 5 j<2 := by decide +kernel

private theorem R10e04_bound_06 : ∀ j : Fin 22,R10e04_digit 6 j<2 := by decide +kernel

private theorem R10e04_bound_07 : ∀ j : Fin 22,R10e04_digit 7 j<2 := by decide +kernel

private theorem R10e04_bound_08 : ∀ j : Fin 22,R10e04_digit 8 j<2 := by decide +kernel

private theorem R10e04_bound_09 : ∀ j : Fin 22,R10e04_digit 9 j<2 := by decide +kernel

private theorem R10e04_bound_10 : ∀ j : Fin 22,R10e04_digit 10 j<2 := by decide +kernel

private theorem R10e04_bound_11 : ∀ j : Fin 22,R10e04_digit 11 j<2 := by decide +kernel

private theorem R10e04_bound_12 : ∀ j : Fin 22,R10e04_digit 12 j<2 := by decide +kernel

private theorem R10e04_bound_13 : ∀ j : Fin 22,R10e04_digit 13 j<2 := by decide +kernel

private theorem R10e04_bound_14 : ∀ j : Fin 22,R10e04_digit 14 j<2 := by decide +kernel

private theorem R10e04_bound_15 : ∀ j : Fin 22,R10e04_digit 15 j<2 := by decide +kernel

private theorem R10e04_bound_16 : ∀ j : Fin 22,R10e04_digit 16 j<2 := by decide +kernel

private theorem R10e04_bound_17 : ∀ j : Fin 22,R10e04_digit 17 j<2 := by decide +kernel

private theorem R10e04_bound_18 : ∀ j : Fin 22,R10e04_digit 18 j<2 := by decide +kernel

private theorem R10e04_bound_19 : ∀ j : Fin 22,R10e04_digit 19 j<2 := by decide +kernel

private theorem R10e04_bound_20 : ∀ j : Fin 22,R10e04_digit 20 j<2 := by decide +kernel

private theorem R10e04_bound_21 : ∀ j : Fin 22,R10e04_digit 21 j<2 := by decide +kernel

theorem R10e04_bound : ∀ i j : Fin 22,R10e04_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10e04_bound_00 j
  · exact R10e04_bound_01 j
  · exact R10e04_bound_02 j
  · exact R10e04_bound_03 j
  · exact R10e04_bound_04 j
  · exact R10e04_bound_05 j
  · exact R10e04_bound_06 j
  · exact R10e04_bound_07 j
  · exact R10e04_bound_08 j
  · exact R10e04_bound_09 j
  · exact R10e04_bound_10 j
  · exact R10e04_bound_11 j
  · exact R10e04_bound_12 j
  · exact R10e04_bound_13 j
  · exact R10e04_bound_14 j
  · exact R10e04_bound_15 j
  · exact R10e04_bound_16 j
  · exact R10e04_bound_17 j
  · exact R10e04_bound_18 j
  · exact R10e04_bound_19 j
  · exact R10e04_bound_20 j
  · exact R10e04_bound_21 j

private theorem R10e04_row_00 : pack 32 (R10e04_digit 0)=R10e04_rowCode 0 := by decide +kernel

private theorem R10e04_row_01 : pack 32 (R10e04_digit 1)=R10e04_rowCode 1 := by decide +kernel

private theorem R10e04_row_02 : pack 32 (R10e04_digit 2)=R10e04_rowCode 2 := by decide +kernel

private theorem R10e04_row_03 : pack 32 (R10e04_digit 3)=R10e04_rowCode 3 := by decide +kernel

private theorem R10e04_row_04 : pack 32 (R10e04_digit 4)=R10e04_rowCode 4 := by decide +kernel

private theorem R10e04_row_05 : pack 32 (R10e04_digit 5)=R10e04_rowCode 5 := by decide +kernel

private theorem R10e04_row_06 : pack 32 (R10e04_digit 6)=R10e04_rowCode 6 := by decide +kernel

private theorem R10e04_row_07 : pack 32 (R10e04_digit 7)=R10e04_rowCode 7 := by decide +kernel

private theorem R10e04_row_08 : pack 32 (R10e04_digit 8)=R10e04_rowCode 8 := by decide +kernel

private theorem R10e04_row_09 : pack 32 (R10e04_digit 9)=R10e04_rowCode 9 := by decide +kernel

private theorem R10e04_row_10 : pack 32 (R10e04_digit 10)=R10e04_rowCode 10 := by decide +kernel

private theorem R10e04_row_11 : pack 32 (R10e04_digit 11)=R10e04_rowCode 11 := by decide +kernel

private theorem R10e04_row_12 : pack 32 (R10e04_digit 12)=R10e04_rowCode 12 := by decide +kernel

private theorem R10e04_row_13 : pack 32 (R10e04_digit 13)=R10e04_rowCode 13 := by decide +kernel

private theorem R10e04_row_14 : pack 32 (R10e04_digit 14)=R10e04_rowCode 14 := by decide +kernel

private theorem R10e04_row_15 : pack 32 (R10e04_digit 15)=R10e04_rowCode 15 := by decide +kernel

private theorem R10e04_row_16 : pack 32 (R10e04_digit 16)=R10e04_rowCode 16 := by decide +kernel

private theorem R10e04_row_17 : pack 32 (R10e04_digit 17)=R10e04_rowCode 17 := by decide +kernel

private theorem R10e04_row_18 : pack 32 (R10e04_digit 18)=R10e04_rowCode 18 := by decide +kernel

private theorem R10e04_row_19 : pack 32 (R10e04_digit 19)=R10e04_rowCode 19 := by decide +kernel

private theorem R10e04_row_20 : pack 32 (R10e04_digit 20)=R10e04_rowCode 20 := by decide +kernel

private theorem R10e04_row_21 : pack 32 (R10e04_digit 21)=R10e04_rowCode 21 := by decide +kernel

theorem R10e04_row_binding : ∀ i : Fin 22,pack 32 (R10e04_digit i)=R10e04_rowCode i := by
  intro i
  fin_cases i
  · exact R10e04_row_00
  · exact R10e04_row_01
  · exact R10e04_row_02
  · exact R10e04_row_03
  · exact R10e04_row_04
  · exact R10e04_row_05
  · exact R10e04_row_06
  · exact R10e04_row_07
  · exact R10e04_row_08
  · exact R10e04_row_09
  · exact R10e04_row_10
  · exact R10e04_row_11
  · exact R10e04_row_12
  · exact R10e04_row_13
  · exact R10e04_row_14
  · exact R10e04_row_15
  · exact R10e04_row_16
  · exact R10e04_row_17
  · exact R10e04_row_18
  · exact R10e04_row_19
  · exact R10e04_row_20
  · exact R10e04_row_21

private theorem R10e04_column_00 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 0)=R10e04_columnCode 0 := by decide +kernel

private theorem R10e04_column_01 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 1)=R10e04_columnCode 1 := by decide +kernel

private theorem R10e04_column_02 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 2)=R10e04_columnCode 2 := by decide +kernel

private theorem R10e04_column_03 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 3)=R10e04_columnCode 3 := by decide +kernel

private theorem R10e04_column_04 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 4)=R10e04_columnCode 4 := by decide +kernel

private theorem R10e04_column_05 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 5)=R10e04_columnCode 5 := by decide +kernel

private theorem R10e04_column_06 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 6)=R10e04_columnCode 6 := by decide +kernel

private theorem R10e04_column_07 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 7)=R10e04_columnCode 7 := by decide +kernel

private theorem R10e04_column_08 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 8)=R10e04_columnCode 8 := by decide +kernel

private theorem R10e04_column_09 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 9)=R10e04_columnCode 9 := by decide +kernel

private theorem R10e04_column_10 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 10)=R10e04_columnCode 10 := by decide +kernel

private theorem R10e04_column_11 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 11)=R10e04_columnCode 11 := by decide +kernel

private theorem R10e04_column_12 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 12)=R10e04_columnCode 12 := by decide +kernel

private theorem R10e04_column_13 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 13)=R10e04_columnCode 13 := by decide +kernel

private theorem R10e04_column_14 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 14)=R10e04_columnCode 14 := by decide +kernel

private theorem R10e04_column_15 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 15)=R10e04_columnCode 15 := by decide +kernel

private theorem R10e04_column_16 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 16)=R10e04_columnCode 16 := by decide +kernel

private theorem R10e04_column_17 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 17)=R10e04_columnCode 17 := by decide +kernel

private theorem R10e04_column_18 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 18)=R10e04_columnCode 18 := by decide +kernel

private theorem R10e04_column_19 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 19)=R10e04_columnCode 19 := by decide +kernel

private theorem R10e04_column_20 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 20)=R10e04_columnCode 20 := by decide +kernel

private theorem R10e04_column_21 : reversePack 32 (fun j : Fin 22 => R10e04_digit j 21)=R10e04_columnCode 21 := by decide +kernel

theorem R10e04_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10e04_digit j i)=R10e04_columnCode i := by
  intro i
  fin_cases i
  · exact R10e04_column_00
  · exact R10e04_column_01
  · exact R10e04_column_02
  · exact R10e04_column_03
  · exact R10e04_column_04
  · exact R10e04_column_05
  · exact R10e04_column_06
  · exact R10e04_column_07
  · exact R10e04_column_08
  · exact R10e04_column_09
  · exact R10e04_column_10
  · exact R10e04_column_11
  · exact R10e04_column_12
  · exact R10e04_column_13
  · exact R10e04_column_14
  · exact R10e04_column_15
  · exact R10e04_column_16
  · exact R10e04_column_17
  · exact R10e04_column_18
  · exact R10e04_column_19
  · exact R10e04_column_20
  · exact R10e04_column_21

def R10e04_data : PackedData 22 2 32 where
  raw := R10e04_digit
  digit_lt := R10e04_bound
  rowCode := R10e04_rowCode
  columnCode := R10e04_columnCode
  row_binding := R10e04_row_binding
  column_binding := R10e04_column_binding

def R10e06_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1565826
  | 1 => 1983882
  | 2 => 2485540
  | 3 => 3976555
  | 4 => 1833784
  | 5 => 369861
  | 6 => 2657253
  | 7 => 230674
  | 8 => 2978278
  | 9 => 3442831
  | 10 => 647011
  | 11 => 3954538
  | 12 => 1670671
  | 13 => 934212
  | 14 => 1147934
  | 15 => 164655
  | 16 => 23368
  | 17 => 2926667
  | 18 => 2757419
  | 19 => 908858
  | 20 => 65888
  | 21 => 2524765
  | _ => 0

def R10e06_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 40566095870748939841850147110912
  | 1 => 40890745883358813399610851361
  | 2 => 40564819246300910777506092549120
  | 3 => 40605711162112518148889510969376
  | 4 => 40604433289741064637443046637568
  | 5 => 1308502659303615969323048272896
  | 6 => 41832509702120548176098934947840
  | 7 => 36284991012897
  | 8 => 1268889787009196903337229845536
  | 9 => 40605672475305699950755117531136
  | 10 => 40604433289742254713644611830817
  | 11 => 39653975810333534149497881600
  | 12 => 40853230223427241001891135488
  | 13 => 38685627380590737743709185
  | 14 => 39615290221035348874411115553
  | 15 => 40604472013146225329619185206273
  | 16 => 1307264682667107239549306143745
  | 17 => 40566057185158451579308343296033
  | 18 => 40604471974223630238053220516897
  | 19 => 40890706960728782654799904800
  | 20 => 1181780606203410284577
  | 21 => 40566095832968889961384968750080
  | _ => 0

def R10e06_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1267650601408857052146113216544
  | 1 => 1268888541485035919467812520992
  | 2 => 39615290219882427405270286337
  | 3 => 41833708994312537751197371630625
  | 4 => 1277834629380234908949021728
  | 5 => 40604433327520032530263485480960
  | 6 => 40604434536483863650548028802049
  | 7 => 1267689285891386586575840215040
  | 8 => 1307265929407598193062919046145
  | 9 => 41873321830008580545081268797473
  | 10 => 41832471054274405326546333074432
  | 11 => 1268889787010348733025715520545
  | 12 => 41873321828829177910982686540832
  | 13 => 39614119072957519935713608704
  | 14 => 1308541307150910647500091162656
  | 15 => 41873323037791853822745152323584
  | 16 => 1237977856264814002725453824
  | 17 => 41833707785349788619623758857217
  | 18 => 41833708956534721689131678696449
  | 19 => 1268928434820752175955739444224
  | 20 => 1246741644965733789073408
  | 21 => 40605709952006106878359626612737
  | _ => 0

def R10e06_digit (i j : Fin 22) : ℕ := packedDigit 1 (R10e06_lowColumnCode j) i.val

private theorem R10e06_bound_00 : ∀ j : Fin 22,R10e06_digit 0 j<2 := by decide +kernel

private theorem R10e06_bound_01 : ∀ j : Fin 22,R10e06_digit 1 j<2 := by decide +kernel

private theorem R10e06_bound_02 : ∀ j : Fin 22,R10e06_digit 2 j<2 := by decide +kernel

private theorem R10e06_bound_03 : ∀ j : Fin 22,R10e06_digit 3 j<2 := by decide +kernel

private theorem R10e06_bound_04 : ∀ j : Fin 22,R10e06_digit 4 j<2 := by decide +kernel

private theorem R10e06_bound_05 : ∀ j : Fin 22,R10e06_digit 5 j<2 := by decide +kernel

private theorem R10e06_bound_06 : ∀ j : Fin 22,R10e06_digit 6 j<2 := by decide +kernel

private theorem R10e06_bound_07 : ∀ j : Fin 22,R10e06_digit 7 j<2 := by decide +kernel

private theorem R10e06_bound_08 : ∀ j : Fin 22,R10e06_digit 8 j<2 := by decide +kernel

private theorem R10e06_bound_09 : ∀ j : Fin 22,R10e06_digit 9 j<2 := by decide +kernel

private theorem R10e06_bound_10 : ∀ j : Fin 22,R10e06_digit 10 j<2 := by decide +kernel

private theorem R10e06_bound_11 : ∀ j : Fin 22,R10e06_digit 11 j<2 := by decide +kernel

private theorem R10e06_bound_12 : ∀ j : Fin 22,R10e06_digit 12 j<2 := by decide +kernel

private theorem R10e06_bound_13 : ∀ j : Fin 22,R10e06_digit 13 j<2 := by decide +kernel

private theorem R10e06_bound_14 : ∀ j : Fin 22,R10e06_digit 14 j<2 := by decide +kernel

private theorem R10e06_bound_15 : ∀ j : Fin 22,R10e06_digit 15 j<2 := by decide +kernel

private theorem R10e06_bound_16 : ∀ j : Fin 22,R10e06_digit 16 j<2 := by decide +kernel

private theorem R10e06_bound_17 : ∀ j : Fin 22,R10e06_digit 17 j<2 := by decide +kernel

private theorem R10e06_bound_18 : ∀ j : Fin 22,R10e06_digit 18 j<2 := by decide +kernel

private theorem R10e06_bound_19 : ∀ j : Fin 22,R10e06_digit 19 j<2 := by decide +kernel

private theorem R10e06_bound_20 : ∀ j : Fin 22,R10e06_digit 20 j<2 := by decide +kernel

private theorem R10e06_bound_21 : ∀ j : Fin 22,R10e06_digit 21 j<2 := by decide +kernel

theorem R10e06_bound : ∀ i j : Fin 22,R10e06_digit i j<2 := by
  intro i j
  fin_cases i
  · exact R10e06_bound_00 j
  · exact R10e06_bound_01 j
  · exact R10e06_bound_02 j
  · exact R10e06_bound_03 j
  · exact R10e06_bound_04 j
  · exact R10e06_bound_05 j
  · exact R10e06_bound_06 j
  · exact R10e06_bound_07 j
  · exact R10e06_bound_08 j
  · exact R10e06_bound_09 j
  · exact R10e06_bound_10 j
  · exact R10e06_bound_11 j
  · exact R10e06_bound_12 j
  · exact R10e06_bound_13 j
  · exact R10e06_bound_14 j
  · exact R10e06_bound_15 j
  · exact R10e06_bound_16 j
  · exact R10e06_bound_17 j
  · exact R10e06_bound_18 j
  · exact R10e06_bound_19 j
  · exact R10e06_bound_20 j
  · exact R10e06_bound_21 j

private theorem R10e06_row_00 : pack 32 (R10e06_digit 0)=R10e06_rowCode 0 := by decide +kernel

private theorem R10e06_row_01 : pack 32 (R10e06_digit 1)=R10e06_rowCode 1 := by decide +kernel

private theorem R10e06_row_02 : pack 32 (R10e06_digit 2)=R10e06_rowCode 2 := by decide +kernel

private theorem R10e06_row_03 : pack 32 (R10e06_digit 3)=R10e06_rowCode 3 := by decide +kernel

private theorem R10e06_row_04 : pack 32 (R10e06_digit 4)=R10e06_rowCode 4 := by decide +kernel

private theorem R10e06_row_05 : pack 32 (R10e06_digit 5)=R10e06_rowCode 5 := by decide +kernel

private theorem R10e06_row_06 : pack 32 (R10e06_digit 6)=R10e06_rowCode 6 := by decide +kernel

private theorem R10e06_row_07 : pack 32 (R10e06_digit 7)=R10e06_rowCode 7 := by decide +kernel

private theorem R10e06_row_08 : pack 32 (R10e06_digit 8)=R10e06_rowCode 8 := by decide +kernel

private theorem R10e06_row_09 : pack 32 (R10e06_digit 9)=R10e06_rowCode 9 := by decide +kernel

private theorem R10e06_row_10 : pack 32 (R10e06_digit 10)=R10e06_rowCode 10 := by decide +kernel

private theorem R10e06_row_11 : pack 32 (R10e06_digit 11)=R10e06_rowCode 11 := by decide +kernel

private theorem R10e06_row_12 : pack 32 (R10e06_digit 12)=R10e06_rowCode 12 := by decide +kernel

private theorem R10e06_row_13 : pack 32 (R10e06_digit 13)=R10e06_rowCode 13 := by decide +kernel

private theorem R10e06_row_14 : pack 32 (R10e06_digit 14)=R10e06_rowCode 14 := by decide +kernel

private theorem R10e06_row_15 : pack 32 (R10e06_digit 15)=R10e06_rowCode 15 := by decide +kernel

private theorem R10e06_row_16 : pack 32 (R10e06_digit 16)=R10e06_rowCode 16 := by decide +kernel

private theorem R10e06_row_17 : pack 32 (R10e06_digit 17)=R10e06_rowCode 17 := by decide +kernel

private theorem R10e06_row_18 : pack 32 (R10e06_digit 18)=R10e06_rowCode 18 := by decide +kernel

private theorem R10e06_row_19 : pack 32 (R10e06_digit 19)=R10e06_rowCode 19 := by decide +kernel

private theorem R10e06_row_20 : pack 32 (R10e06_digit 20)=R10e06_rowCode 20 := by decide +kernel

private theorem R10e06_row_21 : pack 32 (R10e06_digit 21)=R10e06_rowCode 21 := by decide +kernel

theorem R10e06_row_binding : ∀ i : Fin 22,pack 32 (R10e06_digit i)=R10e06_rowCode i := by
  intro i
  fin_cases i
  · exact R10e06_row_00
  · exact R10e06_row_01
  · exact R10e06_row_02
  · exact R10e06_row_03
  · exact R10e06_row_04
  · exact R10e06_row_05
  · exact R10e06_row_06
  · exact R10e06_row_07
  · exact R10e06_row_08
  · exact R10e06_row_09
  · exact R10e06_row_10
  · exact R10e06_row_11
  · exact R10e06_row_12
  · exact R10e06_row_13
  · exact R10e06_row_14
  · exact R10e06_row_15
  · exact R10e06_row_16
  · exact R10e06_row_17
  · exact R10e06_row_18
  · exact R10e06_row_19
  · exact R10e06_row_20
  · exact R10e06_row_21

private theorem R10e06_column_00 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 0)=R10e06_columnCode 0 := by decide +kernel

private theorem R10e06_column_01 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 1)=R10e06_columnCode 1 := by decide +kernel

private theorem R10e06_column_02 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 2)=R10e06_columnCode 2 := by decide +kernel

private theorem R10e06_column_03 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 3)=R10e06_columnCode 3 := by decide +kernel

private theorem R10e06_column_04 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 4)=R10e06_columnCode 4 := by decide +kernel

private theorem R10e06_column_05 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 5)=R10e06_columnCode 5 := by decide +kernel

private theorem R10e06_column_06 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 6)=R10e06_columnCode 6 := by decide +kernel

private theorem R10e06_column_07 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 7)=R10e06_columnCode 7 := by decide +kernel

private theorem R10e06_column_08 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 8)=R10e06_columnCode 8 := by decide +kernel

private theorem R10e06_column_09 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 9)=R10e06_columnCode 9 := by decide +kernel

private theorem R10e06_column_10 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 10)=R10e06_columnCode 10 := by decide +kernel

private theorem R10e06_column_11 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 11)=R10e06_columnCode 11 := by decide +kernel

private theorem R10e06_column_12 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 12)=R10e06_columnCode 12 := by decide +kernel

private theorem R10e06_column_13 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 13)=R10e06_columnCode 13 := by decide +kernel

private theorem R10e06_column_14 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 14)=R10e06_columnCode 14 := by decide +kernel

private theorem R10e06_column_15 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 15)=R10e06_columnCode 15 := by decide +kernel

private theorem R10e06_column_16 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 16)=R10e06_columnCode 16 := by decide +kernel

private theorem R10e06_column_17 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 17)=R10e06_columnCode 17 := by decide +kernel

private theorem R10e06_column_18 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 18)=R10e06_columnCode 18 := by decide +kernel

private theorem R10e06_column_19 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 19)=R10e06_columnCode 19 := by decide +kernel

private theorem R10e06_column_20 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 20)=R10e06_columnCode 20 := by decide +kernel

private theorem R10e06_column_21 : reversePack 32 (fun j : Fin 22 => R10e06_digit j 21)=R10e06_columnCode 21 := by decide +kernel

theorem R10e06_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => R10e06_digit j i)=R10e06_columnCode i := by
  intro i
  fin_cases i
  · exact R10e06_column_00
  · exact R10e06_column_01
  · exact R10e06_column_02
  · exact R10e06_column_03
  · exact R10e06_column_04
  · exact R10e06_column_05
  · exact R10e06_column_06
  · exact R10e06_column_07
  · exact R10e06_column_08
  · exact R10e06_column_09
  · exact R10e06_column_10
  · exact R10e06_column_11
  · exact R10e06_column_12
  · exact R10e06_column_13
  · exact R10e06_column_14
  · exact R10e06_column_15
  · exact R10e06_column_16
  · exact R10e06_column_17
  · exact R10e06_column_18
  · exact R10e06_column_19
  · exact R10e06_column_20
  · exact R10e06_column_21

def R10e06_data : PackedData 22 2 32 where
  raw := R10e06_digit
  digit_lt := R10e06_bound
  rowCode := R10e06_rowCode
  columnCode := R10e06_columnCode
  row_binding := R10e06_row_binding
  column_binding := R10e06_column_binding

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches12

end

end

section

/-! Fixed Co2 binary22 shared caches. Every digit and pack binding is kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches13
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def Wp03_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2367499
  | 1 => 3964104
  | 2 => 1358530
  | 3 => 3471792
  | 4 => 3471291
  | 5 => 2293001
  | 6 => 2270496
  | 7 => 497540
  | 8 => 2147088
  | 9 => 3037071
  | 10 => 3601574
  | 11 => 665263
  | 12 => 2659200
  | 13 => 1179936
  | 14 => 12960
  | 15 => 3576708
  | 16 => 1474560
  | 17 => 3424128
  | 18 => 1370896
  | 19 => 1104304
  | 20 => 2148112
  | 21 => 3416064
  | _ => 0

def Wp03_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 36063981425655809
  | 1 => 37189881298945025
  | 2 => 37778969052872819343360
  | 3 => 36063981425655841
  | 4 => 1308502621524646951667887013888
  | 5 => 39614082474654432359603011584
  | 6 => 1056
  | 7 => 39652805844073432025201148960
  | 8 => 1308541344967852927630504394752
  | 9 => 1268927264854454920199636255744
  | 10 => 1267689285854494259547059781664
  | 11 => 40890706922645217205295285280
  | 12 => 39652805844037403228215739424
  | 13 => 40566095834149482671718437782561
  | 14 => 1308502621524648112752199499808
  | 15 => 1308503868230552476694204154880
  | 16 => 34359738368
  | 17 => 1246741682155650520449024
  | 18 => 40566097079673606535007968461857
  | 19 => 1188985485997899808
  | 20 => 40605711160967632156733427713056
  | 21 => 41832508530937883864171463868449
  | _ => 0

def Wp03_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41833707747570855630765616562177
  | 1 => 1237978998846054964641432609
  | 2 => 1267650639188906968860747399200
  | 3 => 39895769533553846819782689
  | 4 => 41833747643341577007914643652641
  | 5 => 40566057147379556907333064851457
  | 6 => 1208962749132674199191553
  | 7 => 39614082475806263148708659200
  | 8 => 38685664274077821050028033
  | 9 => 41873321830046661892848066003969
  | 10 => 1307265891591808870756398432289
  | 11 => 41873323038935587985210601374720
  | 12 => 1218638065554883085313
  | 13 => 1208962713102776594858016
  | 14 => 1210107564193135076573184
  | 15 => 39614082475770234351656140833
  | 16 => 1074823200
  | 17 => 1218675221350246809633
  | 18 => 38685664275204820468531232
  | 19 => 39895769533552747308122144
  | 20 => 38685664310106618068992001
  | 21 => 1099511660577
  | _ => 0

def Wp03_digit (i j : Fin 22) : ℕ := packedDigit 1 (Wp03_lowColumnCode j) i.val

private theorem Wp03_bound_00 : ∀ j : Fin 22,Wp03_digit 0 j<2 := by decide +kernel

private theorem Wp03_bound_01 : ∀ j : Fin 22,Wp03_digit 1 j<2 := by decide +kernel

private theorem Wp03_bound_02 : ∀ j : Fin 22,Wp03_digit 2 j<2 := by decide +kernel

private theorem Wp03_bound_03 : ∀ j : Fin 22,Wp03_digit 3 j<2 := by decide +kernel

private theorem Wp03_bound_04 : ∀ j : Fin 22,Wp03_digit 4 j<2 := by decide +kernel

private theorem Wp03_bound_05 : ∀ j : Fin 22,Wp03_digit 5 j<2 := by decide +kernel

private theorem Wp03_bound_06 : ∀ j : Fin 22,Wp03_digit 6 j<2 := by decide +kernel

private theorem Wp03_bound_07 : ∀ j : Fin 22,Wp03_digit 7 j<2 := by decide +kernel

private theorem Wp03_bound_08 : ∀ j : Fin 22,Wp03_digit 8 j<2 := by decide +kernel

private theorem Wp03_bound_09 : ∀ j : Fin 22,Wp03_digit 9 j<2 := by decide +kernel

private theorem Wp03_bound_10 : ∀ j : Fin 22,Wp03_digit 10 j<2 := by decide +kernel

private theorem Wp03_bound_11 : ∀ j : Fin 22,Wp03_digit 11 j<2 := by decide +kernel

private theorem Wp03_bound_12 : ∀ j : Fin 22,Wp03_digit 12 j<2 := by decide +kernel

private theorem Wp03_bound_13 : ∀ j : Fin 22,Wp03_digit 13 j<2 := by decide +kernel

private theorem Wp03_bound_14 : ∀ j : Fin 22,Wp03_digit 14 j<2 := by decide +kernel

private theorem Wp03_bound_15 : ∀ j : Fin 22,Wp03_digit 15 j<2 := by decide +kernel

private theorem Wp03_bound_16 : ∀ j : Fin 22,Wp03_digit 16 j<2 := by decide +kernel

private theorem Wp03_bound_17 : ∀ j : Fin 22,Wp03_digit 17 j<2 := by decide +kernel

private theorem Wp03_bound_18 : ∀ j : Fin 22,Wp03_digit 18 j<2 := by decide +kernel

private theorem Wp03_bound_19 : ∀ j : Fin 22,Wp03_digit 19 j<2 := by decide +kernel

private theorem Wp03_bound_20 : ∀ j : Fin 22,Wp03_digit 20 j<2 := by decide +kernel

private theorem Wp03_bound_21 : ∀ j : Fin 22,Wp03_digit 21 j<2 := by decide +kernel

theorem Wp03_bound : ∀ i j : Fin 22,Wp03_digit i j<2 := by
  intro i j
  fin_cases i
  · exact Wp03_bound_00 j
  · exact Wp03_bound_01 j
  · exact Wp03_bound_02 j
  · exact Wp03_bound_03 j
  · exact Wp03_bound_04 j
  · exact Wp03_bound_05 j
  · exact Wp03_bound_06 j
  · exact Wp03_bound_07 j
  · exact Wp03_bound_08 j
  · exact Wp03_bound_09 j
  · exact Wp03_bound_10 j
  · exact Wp03_bound_11 j
  · exact Wp03_bound_12 j
  · exact Wp03_bound_13 j
  · exact Wp03_bound_14 j
  · exact Wp03_bound_15 j
  · exact Wp03_bound_16 j
  · exact Wp03_bound_17 j
  · exact Wp03_bound_18 j
  · exact Wp03_bound_19 j
  · exact Wp03_bound_20 j
  · exact Wp03_bound_21 j

private theorem Wp03_row_00 : pack 32 (Wp03_digit 0)=Wp03_rowCode 0 := by decide +kernel

private theorem Wp03_row_01 : pack 32 (Wp03_digit 1)=Wp03_rowCode 1 := by decide +kernel

private theorem Wp03_row_02 : pack 32 (Wp03_digit 2)=Wp03_rowCode 2 := by decide +kernel

private theorem Wp03_row_03 : pack 32 (Wp03_digit 3)=Wp03_rowCode 3 := by decide +kernel

private theorem Wp03_row_04 : pack 32 (Wp03_digit 4)=Wp03_rowCode 4 := by decide +kernel

private theorem Wp03_row_05 : pack 32 (Wp03_digit 5)=Wp03_rowCode 5 := by decide +kernel

private theorem Wp03_row_06 : pack 32 (Wp03_digit 6)=Wp03_rowCode 6 := by decide +kernel

private theorem Wp03_row_07 : pack 32 (Wp03_digit 7)=Wp03_rowCode 7 := by decide +kernel

private theorem Wp03_row_08 : pack 32 (Wp03_digit 8)=Wp03_rowCode 8 := by decide +kernel

private theorem Wp03_row_09 : pack 32 (Wp03_digit 9)=Wp03_rowCode 9 := by decide +kernel

private theorem Wp03_row_10 : pack 32 (Wp03_digit 10)=Wp03_rowCode 10 := by decide +kernel

private theorem Wp03_row_11 : pack 32 (Wp03_digit 11)=Wp03_rowCode 11 := by decide +kernel

private theorem Wp03_row_12 : pack 32 (Wp03_digit 12)=Wp03_rowCode 12 := by decide +kernel

private theorem Wp03_row_13 : pack 32 (Wp03_digit 13)=Wp03_rowCode 13 := by decide +kernel

private theorem Wp03_row_14 : pack 32 (Wp03_digit 14)=Wp03_rowCode 14 := by decide +kernel

private theorem Wp03_row_15 : pack 32 (Wp03_digit 15)=Wp03_rowCode 15 := by decide +kernel

private theorem Wp03_row_16 : pack 32 (Wp03_digit 16)=Wp03_rowCode 16 := by decide +kernel

private theorem Wp03_row_17 : pack 32 (Wp03_digit 17)=Wp03_rowCode 17 := by decide +kernel

private theorem Wp03_row_18 : pack 32 (Wp03_digit 18)=Wp03_rowCode 18 := by decide +kernel

private theorem Wp03_row_19 : pack 32 (Wp03_digit 19)=Wp03_rowCode 19 := by decide +kernel

private theorem Wp03_row_20 : pack 32 (Wp03_digit 20)=Wp03_rowCode 20 := by decide +kernel

private theorem Wp03_row_21 : pack 32 (Wp03_digit 21)=Wp03_rowCode 21 := by decide +kernel

theorem Wp03_row_binding : ∀ i : Fin 22,pack 32 (Wp03_digit i)=Wp03_rowCode i := by
  intro i
  fin_cases i
  · exact Wp03_row_00
  · exact Wp03_row_01
  · exact Wp03_row_02
  · exact Wp03_row_03
  · exact Wp03_row_04
  · exact Wp03_row_05
  · exact Wp03_row_06
  · exact Wp03_row_07
  · exact Wp03_row_08
  · exact Wp03_row_09
  · exact Wp03_row_10
  · exact Wp03_row_11
  · exact Wp03_row_12
  · exact Wp03_row_13
  · exact Wp03_row_14
  · exact Wp03_row_15
  · exact Wp03_row_16
  · exact Wp03_row_17
  · exact Wp03_row_18
  · exact Wp03_row_19
  · exact Wp03_row_20
  · exact Wp03_row_21

private theorem Wp03_column_00 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 0)=Wp03_columnCode 0 := by decide +kernel

private theorem Wp03_column_01 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 1)=Wp03_columnCode 1 := by decide +kernel

private theorem Wp03_column_02 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 2)=Wp03_columnCode 2 := by decide +kernel

private theorem Wp03_column_03 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 3)=Wp03_columnCode 3 := by decide +kernel

private theorem Wp03_column_04 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 4)=Wp03_columnCode 4 := by decide +kernel

private theorem Wp03_column_05 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 5)=Wp03_columnCode 5 := by decide +kernel

private theorem Wp03_column_06 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 6)=Wp03_columnCode 6 := by decide +kernel

private theorem Wp03_column_07 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 7)=Wp03_columnCode 7 := by decide +kernel

private theorem Wp03_column_08 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 8)=Wp03_columnCode 8 := by decide +kernel

private theorem Wp03_column_09 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 9)=Wp03_columnCode 9 := by decide +kernel

private theorem Wp03_column_10 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 10)=Wp03_columnCode 10 := by decide +kernel

private theorem Wp03_column_11 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 11)=Wp03_columnCode 11 := by decide +kernel

private theorem Wp03_column_12 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 12)=Wp03_columnCode 12 := by decide +kernel

private theorem Wp03_column_13 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 13)=Wp03_columnCode 13 := by decide +kernel

private theorem Wp03_column_14 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 14)=Wp03_columnCode 14 := by decide +kernel

private theorem Wp03_column_15 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 15)=Wp03_columnCode 15 := by decide +kernel

private theorem Wp03_column_16 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 16)=Wp03_columnCode 16 := by decide +kernel

private theorem Wp03_column_17 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 17)=Wp03_columnCode 17 := by decide +kernel

private theorem Wp03_column_18 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 18)=Wp03_columnCode 18 := by decide +kernel

private theorem Wp03_column_19 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 19)=Wp03_columnCode 19 := by decide +kernel

private theorem Wp03_column_20 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 20)=Wp03_columnCode 20 := by decide +kernel

private theorem Wp03_column_21 : reversePack 32 (fun j : Fin 22 => Wp03_digit j 21)=Wp03_columnCode 21 := by decide +kernel

theorem Wp03_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => Wp03_digit j i)=Wp03_columnCode i := by
  intro i
  fin_cases i
  · exact Wp03_column_00
  · exact Wp03_column_01
  · exact Wp03_column_02
  · exact Wp03_column_03
  · exact Wp03_column_04
  · exact Wp03_column_05
  · exact Wp03_column_06
  · exact Wp03_column_07
  · exact Wp03_column_08
  · exact Wp03_column_09
  · exact Wp03_column_10
  · exact Wp03_column_11
  · exact Wp03_column_12
  · exact Wp03_column_13
  · exact Wp03_column_14
  · exact Wp03_column_15
  · exact Wp03_column_16
  · exact Wp03_column_17
  · exact Wp03_column_18
  · exact Wp03_column_19
  · exact Wp03_column_20
  · exact Wp03_column_21

def Wp03_data : PackedData 22 2 32 where
  raw := Wp03_digit
  digit_lt := Wp03_bound
  rowCode := Wp03_rowCode
  columnCode := Wp03_columnCode
  row_binding := Wp03_row_binding
  column_binding := Wp03_column_binding

def Wp04_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2505191
  | 1 => 4089124
  | 2 => 1326752
  | 3 => 3440082
  | 4 => 2580923
  | 5 => 3504011
  | 6 => 3224352
  | 7 => 497540
  | 8 => 3623314
  | 9 => 3037071
  | 10 => 3601574
  | 11 => 665263
  | 12 => 2659200
  | 13 => 1477632
  | 14 => 12960
  | 15 => 3149088
  | 16 => 1183008
  | 17 => 3424128
  | 18 => 1370896
  | 19 => 1459988
  | 20 => 2148112
  | 21 => 3416064
  | _ => 0

def Wp04_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 36063981425655809
  | 1 => 37190980844158977
  | 2 => 39614081257169358712429608993
  | 3 => 36063981425655808
  | 4 => 1308502621524646951667887013888
  | 5 => 1247885380253001748317217
  | 6 => 32769
  | 7 => 38686808009401370812646401
  | 8 => 1308542553856779054112259997729
  | 9 => 1308541308332655224940841141248
  | 10 => 1307304613853271394076512519200
  | 11 => 1277872407158015241756902401
  | 12 => 38686807973371475354747905
  | 13 => 40566095834149482671718437782561
  | 14 => 1308502621524648112752199499808
  | 15 => 1268888540305562317357894860800
  | 16 => 1134979710976
  | 17 => 39615290219882462588536094753
  | 18 => 40605709914262880715465368306721
  | 19 => 1188985485997899808
  | 20 => 40605711160967632157834045588512
  | 21 => 41832508530937883864171463868449
  | _ => 0

def Wp04_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41872085136710940166822936215553
  | 1 => 39615290219881301504257197089
  | 2 => 1210107601347832002412576
  | 3 => 1267689324850911232467455213601
  | 4 => 41833747643340388022427606614017
  | 5 => 41833707748789529725150838161441
  | 6 => 1208963866060565117927457
  | 7 => 39614082475806263148708659200
  | 8 => 1267689287071943304429425426465
  | 9 => 41873321830046661892848066003969
  | 10 => 1307265891591808870756398432289
  | 11 => 41873323038935587985210601374720
  | 12 => 1218638065554883085313
  | 13 => 37154698000629792
  | 14 => 1210107564193135076573184
  | 15 => 1208962750257473519616033
  | 16 => 1208962750257473520664608
  | 17 => 1218675221350246809633
  | 18 => 38685664275204820468531232
  | 19 => 39652766921442275413768306720
  | 20 => 38685664310106618068992001
  | 21 => 1099511660577
  | _ => 0

def Wp04_digit (i j : Fin 22) : ℕ := packedDigit 1 (Wp04_lowColumnCode j) i.val

private theorem Wp04_bound_00 : ∀ j : Fin 22,Wp04_digit 0 j<2 := by decide +kernel

private theorem Wp04_bound_01 : ∀ j : Fin 22,Wp04_digit 1 j<2 := by decide +kernel

private theorem Wp04_bound_02 : ∀ j : Fin 22,Wp04_digit 2 j<2 := by decide +kernel

private theorem Wp04_bound_03 : ∀ j : Fin 22,Wp04_digit 3 j<2 := by decide +kernel

private theorem Wp04_bound_04 : ∀ j : Fin 22,Wp04_digit 4 j<2 := by decide +kernel

private theorem Wp04_bound_05 : ∀ j : Fin 22,Wp04_digit 5 j<2 := by decide +kernel

private theorem Wp04_bound_06 : ∀ j : Fin 22,Wp04_digit 6 j<2 := by decide +kernel

private theorem Wp04_bound_07 : ∀ j : Fin 22,Wp04_digit 7 j<2 := by decide +kernel

private theorem Wp04_bound_08 : ∀ j : Fin 22,Wp04_digit 8 j<2 := by decide +kernel

private theorem Wp04_bound_09 : ∀ j : Fin 22,Wp04_digit 9 j<2 := by decide +kernel

private theorem Wp04_bound_10 : ∀ j : Fin 22,Wp04_digit 10 j<2 := by decide +kernel

private theorem Wp04_bound_11 : ∀ j : Fin 22,Wp04_digit 11 j<2 := by decide +kernel

private theorem Wp04_bound_12 : ∀ j : Fin 22,Wp04_digit 12 j<2 := by decide +kernel

private theorem Wp04_bound_13 : ∀ j : Fin 22,Wp04_digit 13 j<2 := by decide +kernel

private theorem Wp04_bound_14 : ∀ j : Fin 22,Wp04_digit 14 j<2 := by decide +kernel

private theorem Wp04_bound_15 : ∀ j : Fin 22,Wp04_digit 15 j<2 := by decide +kernel

private theorem Wp04_bound_16 : ∀ j : Fin 22,Wp04_digit 16 j<2 := by decide +kernel

private theorem Wp04_bound_17 : ∀ j : Fin 22,Wp04_digit 17 j<2 := by decide +kernel

private theorem Wp04_bound_18 : ∀ j : Fin 22,Wp04_digit 18 j<2 := by decide +kernel

private theorem Wp04_bound_19 : ∀ j : Fin 22,Wp04_digit 19 j<2 := by decide +kernel

private theorem Wp04_bound_20 : ∀ j : Fin 22,Wp04_digit 20 j<2 := by decide +kernel

private theorem Wp04_bound_21 : ∀ j : Fin 22,Wp04_digit 21 j<2 := by decide +kernel

theorem Wp04_bound : ∀ i j : Fin 22,Wp04_digit i j<2 := by
  intro i j
  fin_cases i
  · exact Wp04_bound_00 j
  · exact Wp04_bound_01 j
  · exact Wp04_bound_02 j
  · exact Wp04_bound_03 j
  · exact Wp04_bound_04 j
  · exact Wp04_bound_05 j
  · exact Wp04_bound_06 j
  · exact Wp04_bound_07 j
  · exact Wp04_bound_08 j
  · exact Wp04_bound_09 j
  · exact Wp04_bound_10 j
  · exact Wp04_bound_11 j
  · exact Wp04_bound_12 j
  · exact Wp04_bound_13 j
  · exact Wp04_bound_14 j
  · exact Wp04_bound_15 j
  · exact Wp04_bound_16 j
  · exact Wp04_bound_17 j
  · exact Wp04_bound_18 j
  · exact Wp04_bound_19 j
  · exact Wp04_bound_20 j
  · exact Wp04_bound_21 j

private theorem Wp04_row_00 : pack 32 (Wp04_digit 0)=Wp04_rowCode 0 := by decide +kernel

private theorem Wp04_row_01 : pack 32 (Wp04_digit 1)=Wp04_rowCode 1 := by decide +kernel

private theorem Wp04_row_02 : pack 32 (Wp04_digit 2)=Wp04_rowCode 2 := by decide +kernel

private theorem Wp04_row_03 : pack 32 (Wp04_digit 3)=Wp04_rowCode 3 := by decide +kernel

private theorem Wp04_row_04 : pack 32 (Wp04_digit 4)=Wp04_rowCode 4 := by decide +kernel

private theorem Wp04_row_05 : pack 32 (Wp04_digit 5)=Wp04_rowCode 5 := by decide +kernel

private theorem Wp04_row_06 : pack 32 (Wp04_digit 6)=Wp04_rowCode 6 := by decide +kernel

private theorem Wp04_row_07 : pack 32 (Wp04_digit 7)=Wp04_rowCode 7 := by decide +kernel

private theorem Wp04_row_08 : pack 32 (Wp04_digit 8)=Wp04_rowCode 8 := by decide +kernel

private theorem Wp04_row_09 : pack 32 (Wp04_digit 9)=Wp04_rowCode 9 := by decide +kernel

private theorem Wp04_row_10 : pack 32 (Wp04_digit 10)=Wp04_rowCode 10 := by decide +kernel

private theorem Wp04_row_11 : pack 32 (Wp04_digit 11)=Wp04_rowCode 11 := by decide +kernel

private theorem Wp04_row_12 : pack 32 (Wp04_digit 12)=Wp04_rowCode 12 := by decide +kernel

private theorem Wp04_row_13 : pack 32 (Wp04_digit 13)=Wp04_rowCode 13 := by decide +kernel

private theorem Wp04_row_14 : pack 32 (Wp04_digit 14)=Wp04_rowCode 14 := by decide +kernel

private theorem Wp04_row_15 : pack 32 (Wp04_digit 15)=Wp04_rowCode 15 := by decide +kernel

private theorem Wp04_row_16 : pack 32 (Wp04_digit 16)=Wp04_rowCode 16 := by decide +kernel

private theorem Wp04_row_17 : pack 32 (Wp04_digit 17)=Wp04_rowCode 17 := by decide +kernel

private theorem Wp04_row_18 : pack 32 (Wp04_digit 18)=Wp04_rowCode 18 := by decide +kernel

private theorem Wp04_row_19 : pack 32 (Wp04_digit 19)=Wp04_rowCode 19 := by decide +kernel

private theorem Wp04_row_20 : pack 32 (Wp04_digit 20)=Wp04_rowCode 20 := by decide +kernel

private theorem Wp04_row_21 : pack 32 (Wp04_digit 21)=Wp04_rowCode 21 := by decide +kernel

theorem Wp04_row_binding : ∀ i : Fin 22,pack 32 (Wp04_digit i)=Wp04_rowCode i := by
  intro i
  fin_cases i
  · exact Wp04_row_00
  · exact Wp04_row_01
  · exact Wp04_row_02
  · exact Wp04_row_03
  · exact Wp04_row_04
  · exact Wp04_row_05
  · exact Wp04_row_06
  · exact Wp04_row_07
  · exact Wp04_row_08
  · exact Wp04_row_09
  · exact Wp04_row_10
  · exact Wp04_row_11
  · exact Wp04_row_12
  · exact Wp04_row_13
  · exact Wp04_row_14
  · exact Wp04_row_15
  · exact Wp04_row_16
  · exact Wp04_row_17
  · exact Wp04_row_18
  · exact Wp04_row_19
  · exact Wp04_row_20
  · exact Wp04_row_21

private theorem Wp04_column_00 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 0)=Wp04_columnCode 0 := by decide +kernel

private theorem Wp04_column_01 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 1)=Wp04_columnCode 1 := by decide +kernel

private theorem Wp04_column_02 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 2)=Wp04_columnCode 2 := by decide +kernel

private theorem Wp04_column_03 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 3)=Wp04_columnCode 3 := by decide +kernel

private theorem Wp04_column_04 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 4)=Wp04_columnCode 4 := by decide +kernel

private theorem Wp04_column_05 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 5)=Wp04_columnCode 5 := by decide +kernel

private theorem Wp04_column_06 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 6)=Wp04_columnCode 6 := by decide +kernel

private theorem Wp04_column_07 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 7)=Wp04_columnCode 7 := by decide +kernel

private theorem Wp04_column_08 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 8)=Wp04_columnCode 8 := by decide +kernel

private theorem Wp04_column_09 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 9)=Wp04_columnCode 9 := by decide +kernel

private theorem Wp04_column_10 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 10)=Wp04_columnCode 10 := by decide +kernel

private theorem Wp04_column_11 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 11)=Wp04_columnCode 11 := by decide +kernel

private theorem Wp04_column_12 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 12)=Wp04_columnCode 12 := by decide +kernel

private theorem Wp04_column_13 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 13)=Wp04_columnCode 13 := by decide +kernel

private theorem Wp04_column_14 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 14)=Wp04_columnCode 14 := by decide +kernel

private theorem Wp04_column_15 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 15)=Wp04_columnCode 15 := by decide +kernel

private theorem Wp04_column_16 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 16)=Wp04_columnCode 16 := by decide +kernel

private theorem Wp04_column_17 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 17)=Wp04_columnCode 17 := by decide +kernel

private theorem Wp04_column_18 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 18)=Wp04_columnCode 18 := by decide +kernel

private theorem Wp04_column_19 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 19)=Wp04_columnCode 19 := by decide +kernel

private theorem Wp04_column_20 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 20)=Wp04_columnCode 20 := by decide +kernel

private theorem Wp04_column_21 : reversePack 32 (fun j : Fin 22 => Wp04_digit j 21)=Wp04_columnCode 21 := by decide +kernel

theorem Wp04_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => Wp04_digit j i)=Wp04_columnCode i := by
  intro i
  fin_cases i
  · exact Wp04_column_00
  · exact Wp04_column_01
  · exact Wp04_column_02
  · exact Wp04_column_03
  · exact Wp04_column_04
  · exact Wp04_column_05
  · exact Wp04_column_06
  · exact Wp04_column_07
  · exact Wp04_column_08
  · exact Wp04_column_09
  · exact Wp04_column_10
  · exact Wp04_column_11
  · exact Wp04_column_12
  · exact Wp04_column_13
  · exact Wp04_column_14
  · exact Wp04_column_15
  · exact Wp04_column_16
  · exact Wp04_column_17
  · exact Wp04_column_18
  · exact Wp04_column_19
  · exact Wp04_column_20
  · exact Wp04_column_21

def Wp04_data : PackedData 22 2 32 where
  raw := Wp04_digit
  digit_lt := Wp04_bound
  rowCode := Wp04_rowCode
  columnCode := Wp04_columnCode
  row_binding := Wp04_row_binding
  column_binding := Wp04_column_binding

def Wp05_lowColumnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 2250299
  | 1 => 2785844
  | 2 => 1811611
  | 3 => 2804272
  | 4 => 2873960
  | 5 => 3298448
  | 6 => 2274176
  | 7 => 3276575
  | 8 => 16032
  | 9 => 3548258
  | 10 => 158480
  | 11 => 1365424
  | 12 => 3616315
  | 13 => 3364912
  | 14 => 3529526
  | 15 => 2887231
  | 16 => 2148112
  | 17 => 2283682
  | 18 => 660495
  | 19 => 172036
  | 20 => 3571716
  | 21 => 3172916
  | _ => 0

def Wp05_rowCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 1237977819370164771027420161
  | 1 => 1276664626189488806401410049
  | 2 => 41873321867787511282171809628192
  | 3 => 1237977819370164771028468737
  | 4 => 40564820455226767510581595374625
  | 5 => 40564857931927174474435595894817
  | 6 => 35184373137408
  | 7 => 38685626263698031228486656
  | 8 => 1210106448390078945296384
  | 9 => 40564820455189837994737710170145
  | 10 => 1239186745225844481138361345
  | 11 => 40564857931927139536388471422976
  | 12 => 1276626883034187205318803457
  | 13 => 40604433288561627100415105434624
  | 14 => 40564859103072910394253418463233
  | 15 => 1307304577218036502606105314336
  | 16 => 1218638030403798041600
  | 17 => 1308541307188922189439378162721
  | 18 => 1267650639188941870657274118144
  | 19 => 1237977818217243232061916192
  | 20 => 41832469808750244343776427377664
  | 21 => 41832509741081187460700410249249
  | _ => 0

def Wp05_columnCode (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 41833747642124091897949228892161
  | 1 => 39653975810332373065218917377
  | 2 => 41833746434377710948414745740320
  | 3 => 39894553201330202713523201
  | 4 => 1239186745190940485589402625
  | 5 => 38686806855352866753740833
  | 6 => 1218638066654395760641
  | 7 => 41873360514492299067264769982497
  | 8 => 1210107601347832002379776
  | 9 => 1267651846933016908979571294241
  | 10 => 38685664275204819395805184
  | 11 => 39895769568455644420276256
  | 12 => 41833747642124092989729949122593
  | 13 => 39894552048443881438576673
  | 14 => 1307304576075456423828012433441
  | 15 => 41873361723381225157427174867969
  | 16 => 38685664310106618068992001
  | 17 => 1267651810334641797963002675201
  | 18 => 41873321828828023862444268979200
  | 19 => 39614081257132169897358393344
  | 20 => 39614081257132168797846798369
  | 21 => 39653975810333500097922334753
  | _ => 0

def Wp05_digit (i j : Fin 22) : ℕ := packedDigit 1 (Wp05_lowColumnCode j) i.val

private theorem Wp05_bound_00 : ∀ j : Fin 22,Wp05_digit 0 j<2 := by decide +kernel

private theorem Wp05_bound_01 : ∀ j : Fin 22,Wp05_digit 1 j<2 := by decide +kernel

private theorem Wp05_bound_02 : ∀ j : Fin 22,Wp05_digit 2 j<2 := by decide +kernel

private theorem Wp05_bound_03 : ∀ j : Fin 22,Wp05_digit 3 j<2 := by decide +kernel

private theorem Wp05_bound_04 : ∀ j : Fin 22,Wp05_digit 4 j<2 := by decide +kernel

private theorem Wp05_bound_05 : ∀ j : Fin 22,Wp05_digit 5 j<2 := by decide +kernel

private theorem Wp05_bound_06 : ∀ j : Fin 22,Wp05_digit 6 j<2 := by decide +kernel

private theorem Wp05_bound_07 : ∀ j : Fin 22,Wp05_digit 7 j<2 := by decide +kernel

private theorem Wp05_bound_08 : ∀ j : Fin 22,Wp05_digit 8 j<2 := by decide +kernel

private theorem Wp05_bound_09 : ∀ j : Fin 22,Wp05_digit 9 j<2 := by decide +kernel

private theorem Wp05_bound_10 : ∀ j : Fin 22,Wp05_digit 10 j<2 := by decide +kernel

private theorem Wp05_bound_11 : ∀ j : Fin 22,Wp05_digit 11 j<2 := by decide +kernel

private theorem Wp05_bound_12 : ∀ j : Fin 22,Wp05_digit 12 j<2 := by decide +kernel

private theorem Wp05_bound_13 : ∀ j : Fin 22,Wp05_digit 13 j<2 := by decide +kernel

private theorem Wp05_bound_14 : ∀ j : Fin 22,Wp05_digit 14 j<2 := by decide +kernel

private theorem Wp05_bound_15 : ∀ j : Fin 22,Wp05_digit 15 j<2 := by decide +kernel

private theorem Wp05_bound_16 : ∀ j : Fin 22,Wp05_digit 16 j<2 := by decide +kernel

private theorem Wp05_bound_17 : ∀ j : Fin 22,Wp05_digit 17 j<2 := by decide +kernel

private theorem Wp05_bound_18 : ∀ j : Fin 22,Wp05_digit 18 j<2 := by decide +kernel

private theorem Wp05_bound_19 : ∀ j : Fin 22,Wp05_digit 19 j<2 := by decide +kernel

private theorem Wp05_bound_20 : ∀ j : Fin 22,Wp05_digit 20 j<2 := by decide +kernel

private theorem Wp05_bound_21 : ∀ j : Fin 22,Wp05_digit 21 j<2 := by decide +kernel

theorem Wp05_bound : ∀ i j : Fin 22,Wp05_digit i j<2 := by
  intro i j
  fin_cases i
  · exact Wp05_bound_00 j
  · exact Wp05_bound_01 j
  · exact Wp05_bound_02 j
  · exact Wp05_bound_03 j
  · exact Wp05_bound_04 j
  · exact Wp05_bound_05 j
  · exact Wp05_bound_06 j
  · exact Wp05_bound_07 j
  · exact Wp05_bound_08 j
  · exact Wp05_bound_09 j
  · exact Wp05_bound_10 j
  · exact Wp05_bound_11 j
  · exact Wp05_bound_12 j
  · exact Wp05_bound_13 j
  · exact Wp05_bound_14 j
  · exact Wp05_bound_15 j
  · exact Wp05_bound_16 j
  · exact Wp05_bound_17 j
  · exact Wp05_bound_18 j
  · exact Wp05_bound_19 j
  · exact Wp05_bound_20 j
  · exact Wp05_bound_21 j

private theorem Wp05_row_00 : pack 32 (Wp05_digit 0)=Wp05_rowCode 0 := by decide +kernel

private theorem Wp05_row_01 : pack 32 (Wp05_digit 1)=Wp05_rowCode 1 := by decide +kernel

private theorem Wp05_row_02 : pack 32 (Wp05_digit 2)=Wp05_rowCode 2 := by decide +kernel

private theorem Wp05_row_03 : pack 32 (Wp05_digit 3)=Wp05_rowCode 3 := by decide +kernel

private theorem Wp05_row_04 : pack 32 (Wp05_digit 4)=Wp05_rowCode 4 := by decide +kernel

private theorem Wp05_row_05 : pack 32 (Wp05_digit 5)=Wp05_rowCode 5 := by decide +kernel

private theorem Wp05_row_06 : pack 32 (Wp05_digit 6)=Wp05_rowCode 6 := by decide +kernel

private theorem Wp05_row_07 : pack 32 (Wp05_digit 7)=Wp05_rowCode 7 := by decide +kernel

private theorem Wp05_row_08 : pack 32 (Wp05_digit 8)=Wp05_rowCode 8 := by decide +kernel

private theorem Wp05_row_09 : pack 32 (Wp05_digit 9)=Wp05_rowCode 9 := by decide +kernel

private theorem Wp05_row_10 : pack 32 (Wp05_digit 10)=Wp05_rowCode 10 := by decide +kernel

private theorem Wp05_row_11 : pack 32 (Wp05_digit 11)=Wp05_rowCode 11 := by decide +kernel

private theorem Wp05_row_12 : pack 32 (Wp05_digit 12)=Wp05_rowCode 12 := by decide +kernel

private theorem Wp05_row_13 : pack 32 (Wp05_digit 13)=Wp05_rowCode 13 := by decide +kernel

private theorem Wp05_row_14 : pack 32 (Wp05_digit 14)=Wp05_rowCode 14 := by decide +kernel

private theorem Wp05_row_15 : pack 32 (Wp05_digit 15)=Wp05_rowCode 15 := by decide +kernel

private theorem Wp05_row_16 : pack 32 (Wp05_digit 16)=Wp05_rowCode 16 := by decide +kernel

private theorem Wp05_row_17 : pack 32 (Wp05_digit 17)=Wp05_rowCode 17 := by decide +kernel

private theorem Wp05_row_18 : pack 32 (Wp05_digit 18)=Wp05_rowCode 18 := by decide +kernel

private theorem Wp05_row_19 : pack 32 (Wp05_digit 19)=Wp05_rowCode 19 := by decide +kernel

private theorem Wp05_row_20 : pack 32 (Wp05_digit 20)=Wp05_rowCode 20 := by decide +kernel

private theorem Wp05_row_21 : pack 32 (Wp05_digit 21)=Wp05_rowCode 21 := by decide +kernel

theorem Wp05_row_binding : ∀ i : Fin 22,pack 32 (Wp05_digit i)=Wp05_rowCode i := by
  intro i
  fin_cases i
  · exact Wp05_row_00
  · exact Wp05_row_01
  · exact Wp05_row_02
  · exact Wp05_row_03
  · exact Wp05_row_04
  · exact Wp05_row_05
  · exact Wp05_row_06
  · exact Wp05_row_07
  · exact Wp05_row_08
  · exact Wp05_row_09
  · exact Wp05_row_10
  · exact Wp05_row_11
  · exact Wp05_row_12
  · exact Wp05_row_13
  · exact Wp05_row_14
  · exact Wp05_row_15
  · exact Wp05_row_16
  · exact Wp05_row_17
  · exact Wp05_row_18
  · exact Wp05_row_19
  · exact Wp05_row_20
  · exact Wp05_row_21

private theorem Wp05_column_00 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 0)=Wp05_columnCode 0 := by decide +kernel

private theorem Wp05_column_01 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 1)=Wp05_columnCode 1 := by decide +kernel

private theorem Wp05_column_02 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 2)=Wp05_columnCode 2 := by decide +kernel

private theorem Wp05_column_03 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 3)=Wp05_columnCode 3 := by decide +kernel

private theorem Wp05_column_04 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 4)=Wp05_columnCode 4 := by decide +kernel

private theorem Wp05_column_05 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 5)=Wp05_columnCode 5 := by decide +kernel

private theorem Wp05_column_06 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 6)=Wp05_columnCode 6 := by decide +kernel

private theorem Wp05_column_07 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 7)=Wp05_columnCode 7 := by decide +kernel

private theorem Wp05_column_08 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 8)=Wp05_columnCode 8 := by decide +kernel

private theorem Wp05_column_09 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 9)=Wp05_columnCode 9 := by decide +kernel

private theorem Wp05_column_10 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 10)=Wp05_columnCode 10 := by decide +kernel

private theorem Wp05_column_11 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 11)=Wp05_columnCode 11 := by decide +kernel

private theorem Wp05_column_12 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 12)=Wp05_columnCode 12 := by decide +kernel

private theorem Wp05_column_13 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 13)=Wp05_columnCode 13 := by decide +kernel

private theorem Wp05_column_14 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 14)=Wp05_columnCode 14 := by decide +kernel

private theorem Wp05_column_15 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 15)=Wp05_columnCode 15 := by decide +kernel

private theorem Wp05_column_16 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 16)=Wp05_columnCode 16 := by decide +kernel

private theorem Wp05_column_17 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 17)=Wp05_columnCode 17 := by decide +kernel

private theorem Wp05_column_18 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 18)=Wp05_columnCode 18 := by decide +kernel

private theorem Wp05_column_19 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 19)=Wp05_columnCode 19 := by decide +kernel

private theorem Wp05_column_20 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 20)=Wp05_columnCode 20 := by decide +kernel

private theorem Wp05_column_21 : reversePack 32 (fun j : Fin 22 => Wp05_digit j 21)=Wp05_columnCode 21 := by decide +kernel

theorem Wp05_column_binding : ∀ i : Fin 22,reversePack 32 (fun j : Fin 22 => Wp05_digit j i)=Wp05_columnCode i := by
  intro i
  fin_cases i
  · exact Wp05_column_00
  · exact Wp05_column_01
  · exact Wp05_column_02
  · exact Wp05_column_03
  · exact Wp05_column_04
  · exact Wp05_column_05
  · exact Wp05_column_06
  · exact Wp05_column_07
  · exact Wp05_column_08
  · exact Wp05_column_09
  · exact Wp05_column_10
  · exact Wp05_column_11
  · exact Wp05_column_12
  · exact Wp05_column_13
  · exact Wp05_column_14
  · exact Wp05_column_15
  · exact Wp05_column_16
  · exact Wp05_column_17
  · exact Wp05_column_18
  · exact Wp05_column_19
  · exact Wp05_column_20
  · exact Wp05_column_21

def Wp05_data : PackedData 22 2 32 where
  raw := Wp05_digit
  digit_lt := Wp05_bound
  rowCode := Wp05_rowCode
  columnCode := Wp05_columnCode
  row_binding := Wp05_row_binding
  column_binding := Wp05_column_binding

def binaryRowCode (i : ℕ) : ℕ :=
  match i with
  | 0 => 299141
  | 1 => 447109
  | 2 => 3981442
  | 3 => 299157
  | 4 => 2227375
  | 5 => 2292507
  | 6 => 528
  | 7 => 133476
  | 8 => 85184
  | 9 => 2217435
  | 10 => 367525
  | 11 => 2291096
  | 12 => 420337
  | 13 => 2627524
  | 14 => 2321593
  | 15 => 1788126
  | 16 => 28820
  | 17 => 1980031
  | 18 => 1104384
  | 19 => 294942
  | 20 => 3177124
  | 21 => 3404539
  | _ => 0

private theorem binary_row_00 : ∀ j : Fin 22,Wp05_digit 0 j=packedDigit 1 (binaryRowCode 0) j.val := by decide +kernel

private theorem binary_row_01 : ∀ j : Fin 22,Wp05_digit 1 j=packedDigit 1 (binaryRowCode 1) j.val := by decide +kernel

private theorem binary_row_02 : ∀ j : Fin 22,Wp05_digit 2 j=packedDigit 1 (binaryRowCode 2) j.val := by decide +kernel

private theorem binary_row_03 : ∀ j : Fin 22,Wp05_digit 3 j=packedDigit 1 (binaryRowCode 3) j.val := by decide +kernel

private theorem binary_row_04 : ∀ j : Fin 22,Wp05_digit 4 j=packedDigit 1 (binaryRowCode 4) j.val := by decide +kernel

private theorem binary_row_05 : ∀ j : Fin 22,Wp05_digit 5 j=packedDigit 1 (binaryRowCode 5) j.val := by decide +kernel

private theorem binary_row_06 : ∀ j : Fin 22,Wp05_digit 6 j=packedDigit 1 (binaryRowCode 6) j.val := by decide +kernel

private theorem binary_row_07 : ∀ j : Fin 22,Wp05_digit 7 j=packedDigit 1 (binaryRowCode 7) j.val := by decide +kernel

private theorem binary_row_08 : ∀ j : Fin 22,Wp05_digit 8 j=packedDigit 1 (binaryRowCode 8) j.val := by decide +kernel

private theorem binary_row_09 : ∀ j : Fin 22,Wp05_digit 9 j=packedDigit 1 (binaryRowCode 9) j.val := by decide +kernel

private theorem binary_row_10 : ∀ j : Fin 22,Wp05_digit 10 j=packedDigit 1 (binaryRowCode 10) j.val := by decide +kernel

private theorem binary_row_11 : ∀ j : Fin 22,Wp05_digit 11 j=packedDigit 1 (binaryRowCode 11) j.val := by decide +kernel

private theorem binary_row_12 : ∀ j : Fin 22,Wp05_digit 12 j=packedDigit 1 (binaryRowCode 12) j.val := by decide +kernel

private theorem binary_row_13 : ∀ j : Fin 22,Wp05_digit 13 j=packedDigit 1 (binaryRowCode 13) j.val := by decide +kernel

private theorem binary_row_14 : ∀ j : Fin 22,Wp05_digit 14 j=packedDigit 1 (binaryRowCode 14) j.val := by decide +kernel

private theorem binary_row_15 : ∀ j : Fin 22,Wp05_digit 15 j=packedDigit 1 (binaryRowCode 15) j.val := by decide +kernel

private theorem binary_row_16 : ∀ j : Fin 22,Wp05_digit 16 j=packedDigit 1 (binaryRowCode 16) j.val := by decide +kernel

private theorem binary_row_17 : ∀ j : Fin 22,Wp05_digit 17 j=packedDigit 1 (binaryRowCode 17) j.val := by decide +kernel

private theorem binary_row_18 : ∀ j : Fin 22,Wp05_digit 18 j=packedDigit 1 (binaryRowCode 18) j.val := by decide +kernel

private theorem binary_row_19 : ∀ j : Fin 22,Wp05_digit 19 j=packedDigit 1 (binaryRowCode 19) j.val := by decide +kernel

private theorem binary_row_20 : ∀ j : Fin 22,Wp05_digit 20 j=packedDigit 1 (binaryRowCode 20) j.val := by decide +kernel

private theorem binary_row_21 : ∀ j : Fin 22,Wp05_digit 21 j=packedDigit 1 (binaryRowCode 21) j.val := by decide +kernel

theorem binary_row_binding : ∀ i j : Fin 22,Wp05_digit i j=packedDigit 1 (binaryRowCode i.val) j.val := by
  intro i j
  fin_cases i
  · exact binary_row_00 j
  · exact binary_row_01 j
  · exact binary_row_02 j
  · exact binary_row_03 j
  · exact binary_row_04 j
  · exact binary_row_05 j
  · exact binary_row_06 j
  · exact binary_row_07 j
  · exact binary_row_08 j
  · exact binary_row_09 j
  · exact binary_row_10 j
  · exact binary_row_11 j
  · exact binary_row_12 j
  · exact binary_row_13 j
  · exact binary_row_14 j
  · exact binary_row_15 j
  · exact binary_row_16 j
  · exact binary_row_17 j
  · exact binary_row_18 j
  · exact binary_row_19 j
  · exact binary_row_20 j
  · exact binary_row_21 j

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoCaches13

end

end
