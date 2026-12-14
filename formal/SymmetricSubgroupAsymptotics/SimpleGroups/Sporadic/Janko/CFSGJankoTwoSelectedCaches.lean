import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.MatrixKroneckerProductReflection
import Mathlib.Tactic.FinCases
section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches00
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C003_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1649451993089
  | 1 => 1855442749442
  | 2 => 619062593035
  | 3 => 1305670189056
  | 4 => 1718037381184
  | 5 => 1100048498688
  | 6 => 1305670062080
  | 7 => 627065225216
  | 8 => 206160527360
  | 9 => 137439215616
  | 10 => 1099578736640
  | 11 => 549755813888
  | 12 => 2474974904320
  | 13 => 68719476736
  | _ => 0

def C003_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 197121
  | 1 => 65536
  | 2 => 4294967296
  | 3 => 197636
  | 4 => 281474976710656
  | 5 => 17247175424
  | 6 => 4722366482869645213696
  | 7 => 18446744073709551616
  | 8 => 4835703278458529583923459
  | 9 => 4398046773249
  | 10 => 79228162514264337593543950336
  | 11 => 72057594037927936
  | 12 => 20599322263208873874305159594752
  | 13 => 317224552918590547457183122179
  | _ => 0

def C003_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20282414439354948885766779961347
  | 1 => 40564824043061959539731841680131
  | 2 => 60926460600302074688859665334529
  | 3 => 73786976294838207234
  | 4 => 309485083608324662097871107
  | 5 => 17179869186
  | 6 => 4722366482869645214466
  | 7 => 65793
  | 8 => 281474976711424
  | 9 => 72057594037928448
  | 10 => 4398046511106
  | 11 => 1
  | 12 => 16778244
  | 13 => 256
  | _ => 0

def C003_digit (i j : Fin 14) : ℕ := packedDigit 3 (C003_lowColumnCode j) i.val

private theorem C003_bound_00 : ∀ j : Fin 14, C003_digit 0 j < 5 := by decide +kernel

private theorem C003_bound_01 : ∀ j : Fin 14, C003_digit 1 j < 5 := by decide +kernel

private theorem C003_bound_02 : ∀ j : Fin 14, C003_digit 2 j < 5 := by decide +kernel

private theorem C003_bound_03 : ∀ j : Fin 14, C003_digit 3 j < 5 := by decide +kernel

private theorem C003_bound_04 : ∀ j : Fin 14, C003_digit 4 j < 5 := by decide +kernel

private theorem C003_bound_05 : ∀ j : Fin 14, C003_digit 5 j < 5 := by decide +kernel

private theorem C003_bound_06 : ∀ j : Fin 14, C003_digit 6 j < 5 := by decide +kernel

private theorem C003_bound_07 : ∀ j : Fin 14, C003_digit 7 j < 5 := by decide +kernel

private theorem C003_bound_08 : ∀ j : Fin 14, C003_digit 8 j < 5 := by decide +kernel

private theorem C003_bound_09 : ∀ j : Fin 14, C003_digit 9 j < 5 := by decide +kernel

private theorem C003_bound_10 : ∀ j : Fin 14, C003_digit 10 j < 5 := by decide +kernel

private theorem C003_bound_11 : ∀ j : Fin 14, C003_digit 11 j < 5 := by decide +kernel

private theorem C003_bound_12 : ∀ j : Fin 14, C003_digit 12 j < 5 := by decide +kernel

private theorem C003_bound_13 : ∀ j : Fin 14, C003_digit 13 j < 5 := by decide +kernel

theorem C003_bound : ∀ i j : Fin 14, C003_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C003_bound_00 j
  · exact C003_bound_01 j
  · exact C003_bound_02 j
  · exact C003_bound_03 j
  · exact C003_bound_04 j
  · exact C003_bound_05 j
  · exact C003_bound_06 j
  · exact C003_bound_07 j
  · exact C003_bound_08 j
  · exact C003_bound_09 j
  · exact C003_bound_10 j
  · exact C003_bound_11 j
  · exact C003_bound_12 j
  · exact C003_bound_13 j

private theorem C003_row_00 : pack 256 (C003_digit 0)=C003_rowCode 0 := by decide +kernel

private theorem C003_row_01 : pack 256 (C003_digit 1)=C003_rowCode 1 := by decide +kernel

private theorem C003_row_02 : pack 256 (C003_digit 2)=C003_rowCode 2 := by decide +kernel

private theorem C003_row_03 : pack 256 (C003_digit 3)=C003_rowCode 3 := by decide +kernel

private theorem C003_row_04 : pack 256 (C003_digit 4)=C003_rowCode 4 := by decide +kernel

private theorem C003_row_05 : pack 256 (C003_digit 5)=C003_rowCode 5 := by decide +kernel

private theorem C003_row_06 : pack 256 (C003_digit 6)=C003_rowCode 6 := by decide +kernel

private theorem C003_row_07 : pack 256 (C003_digit 7)=C003_rowCode 7 := by decide +kernel

private theorem C003_row_08 : pack 256 (C003_digit 8)=C003_rowCode 8 := by decide +kernel

private theorem C003_row_09 : pack 256 (C003_digit 9)=C003_rowCode 9 := by decide +kernel

private theorem C003_row_10 : pack 256 (C003_digit 10)=C003_rowCode 10 := by decide +kernel

private theorem C003_row_11 : pack 256 (C003_digit 11)=C003_rowCode 11 := by decide +kernel

private theorem C003_row_12 : pack 256 (C003_digit 12)=C003_rowCode 12 := by decide +kernel

private theorem C003_row_13 : pack 256 (C003_digit 13)=C003_rowCode 13 := by decide +kernel

theorem C003_row_binding : ∀ i : Fin 14, pack 256 (C003_digit i)=C003_rowCode i := by
  intro i
  fin_cases i
  · exact C003_row_00
  · exact C003_row_01
  · exact C003_row_02
  · exact C003_row_03
  · exact C003_row_04
  · exact C003_row_05
  · exact C003_row_06
  · exact C003_row_07
  · exact C003_row_08
  · exact C003_row_09
  · exact C003_row_10
  · exact C003_row_11
  · exact C003_row_12
  · exact C003_row_13

private theorem C003_column_00 : reversePack 256 (fun j : Fin 14 => C003_digit j 0)=C003_columnCode 0 := by decide +kernel

private theorem C003_column_01 : reversePack 256 (fun j : Fin 14 => C003_digit j 1)=C003_columnCode 1 := by decide +kernel

private theorem C003_column_02 : reversePack 256 (fun j : Fin 14 => C003_digit j 2)=C003_columnCode 2 := by decide +kernel

private theorem C003_column_03 : reversePack 256 (fun j : Fin 14 => C003_digit j 3)=C003_columnCode 3 := by decide +kernel

private theorem C003_column_04 : reversePack 256 (fun j : Fin 14 => C003_digit j 4)=C003_columnCode 4 := by decide +kernel

private theorem C003_column_05 : reversePack 256 (fun j : Fin 14 => C003_digit j 5)=C003_columnCode 5 := by decide +kernel

private theorem C003_column_06 : reversePack 256 (fun j : Fin 14 => C003_digit j 6)=C003_columnCode 6 := by decide +kernel

private theorem C003_column_07 : reversePack 256 (fun j : Fin 14 => C003_digit j 7)=C003_columnCode 7 := by decide +kernel

private theorem C003_column_08 : reversePack 256 (fun j : Fin 14 => C003_digit j 8)=C003_columnCode 8 := by decide +kernel

private theorem C003_column_09 : reversePack 256 (fun j : Fin 14 => C003_digit j 9)=C003_columnCode 9 := by decide +kernel

private theorem C003_column_10 : reversePack 256 (fun j : Fin 14 => C003_digit j 10)=C003_columnCode 10 := by decide +kernel

private theorem C003_column_11 : reversePack 256 (fun j : Fin 14 => C003_digit j 11)=C003_columnCode 11 := by decide +kernel

private theorem C003_column_12 : reversePack 256 (fun j : Fin 14 => C003_digit j 12)=C003_columnCode 12 := by decide +kernel

private theorem C003_column_13 : reversePack 256 (fun j : Fin 14 => C003_digit j 13)=C003_columnCode 13 := by decide +kernel

theorem C003_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C003_digit j i)=C003_columnCode i := by
  intro i
  fin_cases i
  · exact C003_column_00
  · exact C003_column_01
  · exact C003_column_02
  · exact C003_column_03
  · exact C003_column_04
  · exact C003_column_05
  · exact C003_column_06
  · exact C003_column_07
  · exact C003_column_08
  · exact C003_column_09
  · exact C003_column_10
  · exact C003_column_11
  · exact C003_column_12
  · exact C003_column_13

def C003_data : PackedData 14 5 256 where
  raw := C003_digit
  digit_lt := C003_bound
  rowCode := C003_rowCode
  columnCode := C003_columnCode
  row_binding := C003_row_binding
  column_binding := C003_column_binding

def C004_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1237135131172
  | 1 => 2405366235361
  | 2 => 2199493017817
  | 3 => 1374423122176
  | 4 => 2336495763712
  | 5 => 206160527360
  | 6 => 1100048498688
  | 7 => 1099578736640
  | 8 => 1305670062080
  | 9 => 627065225216
  | 10 => 137439215616
  | 11 => 68719476736
  | 12 => 549755813888
  | 13 => 2474974904320
  | _ => 0

def C004_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 65796
  | 1 => 197636
  | 2 => 17247175424
  | 3 => 1
  | 4 => 18446744073709551616
  | 5 => 16777216
  | 6 => 1208925819614629174706176
  | 7 => 1099511627776
  | 8 => 288230384775463683
  | 9 => 1125899907039489
  | 10 => 20282409603651670423947251286016
  | 11 => 4722366482869645213696
  | 12 => 81129950322245848988514045133570
  | 13 => 81208866581880350682554856375298
  | _ => 0

def C004_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81446552273589558664095185502722
  | 1 => 20600250708738191812830431281924
  | 2 => 20521022546223927476344988893188
  | 3 => 1237940057732126547631932418
  | 4 => 1237940039285382473922380292
  | 5 => 281474976711424
  | 6 => 17179869186
  | 7 => 4398046511106
  | 8 => 4722366482869645214466
  | 9 => 65793
  | 10 => 72057594037928448
  | 11 => 256
  | 12 => 1
  | 13 => 16778244
  | _ => 0

def C004_digit (i j : Fin 14) : ℕ := packedDigit 3 (C004_lowColumnCode j) i.val

private theorem C004_bound_00 : ∀ j : Fin 14, C004_digit 0 j < 5 := by decide +kernel

private theorem C004_bound_01 : ∀ j : Fin 14, C004_digit 1 j < 5 := by decide +kernel

private theorem C004_bound_02 : ∀ j : Fin 14, C004_digit 2 j < 5 := by decide +kernel

private theorem C004_bound_03 : ∀ j : Fin 14, C004_digit 3 j < 5 := by decide +kernel

private theorem C004_bound_04 : ∀ j : Fin 14, C004_digit 4 j < 5 := by decide +kernel

private theorem C004_bound_05 : ∀ j : Fin 14, C004_digit 5 j < 5 := by decide +kernel

private theorem C004_bound_06 : ∀ j : Fin 14, C004_digit 6 j < 5 := by decide +kernel

private theorem C004_bound_07 : ∀ j : Fin 14, C004_digit 7 j < 5 := by decide +kernel

private theorem C004_bound_08 : ∀ j : Fin 14, C004_digit 8 j < 5 := by decide +kernel

private theorem C004_bound_09 : ∀ j : Fin 14, C004_digit 9 j < 5 := by decide +kernel

private theorem C004_bound_10 : ∀ j : Fin 14, C004_digit 10 j < 5 := by decide +kernel

private theorem C004_bound_11 : ∀ j : Fin 14, C004_digit 11 j < 5 := by decide +kernel

private theorem C004_bound_12 : ∀ j : Fin 14, C004_digit 12 j < 5 := by decide +kernel

private theorem C004_bound_13 : ∀ j : Fin 14, C004_digit 13 j < 5 := by decide +kernel

theorem C004_bound : ∀ i j : Fin 14, C004_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C004_bound_00 j
  · exact C004_bound_01 j
  · exact C004_bound_02 j
  · exact C004_bound_03 j
  · exact C004_bound_04 j
  · exact C004_bound_05 j
  · exact C004_bound_06 j
  · exact C004_bound_07 j
  · exact C004_bound_08 j
  · exact C004_bound_09 j
  · exact C004_bound_10 j
  · exact C004_bound_11 j
  · exact C004_bound_12 j
  · exact C004_bound_13 j

private theorem C004_row_00 : pack 256 (C004_digit 0)=C004_rowCode 0 := by decide +kernel

private theorem C004_row_01 : pack 256 (C004_digit 1)=C004_rowCode 1 := by decide +kernel

private theorem C004_row_02 : pack 256 (C004_digit 2)=C004_rowCode 2 := by decide +kernel

private theorem C004_row_03 : pack 256 (C004_digit 3)=C004_rowCode 3 := by decide +kernel

private theorem C004_row_04 : pack 256 (C004_digit 4)=C004_rowCode 4 := by decide +kernel

private theorem C004_row_05 : pack 256 (C004_digit 5)=C004_rowCode 5 := by decide +kernel

private theorem C004_row_06 : pack 256 (C004_digit 6)=C004_rowCode 6 := by decide +kernel

private theorem C004_row_07 : pack 256 (C004_digit 7)=C004_rowCode 7 := by decide +kernel

private theorem C004_row_08 : pack 256 (C004_digit 8)=C004_rowCode 8 := by decide +kernel

private theorem C004_row_09 : pack 256 (C004_digit 9)=C004_rowCode 9 := by decide +kernel

private theorem C004_row_10 : pack 256 (C004_digit 10)=C004_rowCode 10 := by decide +kernel

private theorem C004_row_11 : pack 256 (C004_digit 11)=C004_rowCode 11 := by decide +kernel

private theorem C004_row_12 : pack 256 (C004_digit 12)=C004_rowCode 12 := by decide +kernel

private theorem C004_row_13 : pack 256 (C004_digit 13)=C004_rowCode 13 := by decide +kernel

theorem C004_row_binding : ∀ i : Fin 14, pack 256 (C004_digit i)=C004_rowCode i := by
  intro i
  fin_cases i
  · exact C004_row_00
  · exact C004_row_01
  · exact C004_row_02
  · exact C004_row_03
  · exact C004_row_04
  · exact C004_row_05
  · exact C004_row_06
  · exact C004_row_07
  · exact C004_row_08
  · exact C004_row_09
  · exact C004_row_10
  · exact C004_row_11
  · exact C004_row_12
  · exact C004_row_13

private theorem C004_column_00 : reversePack 256 (fun j : Fin 14 => C004_digit j 0)=C004_columnCode 0 := by decide +kernel

private theorem C004_column_01 : reversePack 256 (fun j : Fin 14 => C004_digit j 1)=C004_columnCode 1 := by decide +kernel

private theorem C004_column_02 : reversePack 256 (fun j : Fin 14 => C004_digit j 2)=C004_columnCode 2 := by decide +kernel

private theorem C004_column_03 : reversePack 256 (fun j : Fin 14 => C004_digit j 3)=C004_columnCode 3 := by decide +kernel

private theorem C004_column_04 : reversePack 256 (fun j : Fin 14 => C004_digit j 4)=C004_columnCode 4 := by decide +kernel

private theorem C004_column_05 : reversePack 256 (fun j : Fin 14 => C004_digit j 5)=C004_columnCode 5 := by decide +kernel

private theorem C004_column_06 : reversePack 256 (fun j : Fin 14 => C004_digit j 6)=C004_columnCode 6 := by decide +kernel

private theorem C004_column_07 : reversePack 256 (fun j : Fin 14 => C004_digit j 7)=C004_columnCode 7 := by decide +kernel

private theorem C004_column_08 : reversePack 256 (fun j : Fin 14 => C004_digit j 8)=C004_columnCode 8 := by decide +kernel

private theorem C004_column_09 : reversePack 256 (fun j : Fin 14 => C004_digit j 9)=C004_columnCode 9 := by decide +kernel

private theorem C004_column_10 : reversePack 256 (fun j : Fin 14 => C004_digit j 10)=C004_columnCode 10 := by decide +kernel

private theorem C004_column_11 : reversePack 256 (fun j : Fin 14 => C004_digit j 11)=C004_columnCode 11 := by decide +kernel

private theorem C004_column_12 : reversePack 256 (fun j : Fin 14 => C004_digit j 12)=C004_columnCode 12 := by decide +kernel

private theorem C004_column_13 : reversePack 256 (fun j : Fin 14 => C004_digit j 13)=C004_columnCode 13 := by decide +kernel

theorem C004_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C004_digit j i)=C004_columnCode i := by
  intro i
  fin_cases i
  · exact C004_column_00
  · exact C004_column_01
  · exact C004_column_02
  · exact C004_column_03
  · exact C004_column_04
  · exact C004_column_05
  · exact C004_column_06
  · exact C004_column_07
  · exact C004_column_08
  · exact C004_column_09
  · exact C004_column_10
  · exact C004_column_11
  · exact C004_column_12
  · exact C004_column_13

def C004_data : PackedData 14 5 256 where
  raw := C004_digit
  digit_lt := C004_bound
  rowCode := C004_rowCode
  columnCode := C004_columnCode
  row_binding := C004_row_binding
  column_binding := C004_column_binding

def C005_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2270450451458
  | 1 => 141086197787
  | 2 => 275289833497
  | 3 => 1310002840610
  | 4 => 1239270097954
  | 5 => 1867237031936
  | 6 => 1048576
  | 7 => 274886295552
  | 8 => 3271688256
  | 9 => 1073741824
  | 10 => 70866964480
  | 11 => 2474974904320
  | 12 => 68719476736
  | 13 => 1653629517824
  | _ => 0

def C005_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 8623555330
  | 1 => 17247175424
  | 2 => 18446744073709551616
  | 3 => 8623490050
  | 4 => 1208925819614629174706176
  | 5 => 73786976303461892353
  | 6 => 1125899907039489
  | 7 => 288230384775463683
  | 8 => 81129638414662021928018757288193
  | 9 => 4295164676
  | 10 => 81129950322245848988514045133570
  | 11 => 1099511627776
  | 12 => 80467311479657566180944904705
  | 13 => 60848466750994296655423811354628
  | _ => 0

def C005_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40564821625173499724362254647556
  | 1 => 61084918134219602390344209007104
  | 2 => 20520094091250020967643917321216
  | 3 => 40881734275248931480823490675458
  | 4 => 40881734275248931480827752088066
  | 5 => 50397955
  | 6 => 288230376151711744
  | 7 => 1125899906843648
  | 8 => 309485083608324662148202496
  | 9 => 16777216
  | 10 => 4722366482869678768384
  | 11 => 16778244
  | 12 => 256
  | 13 => 4398113619971
  | _ => 0

def C005_digit (i j : Fin 14) : ℕ := packedDigit 3 (C005_lowColumnCode j) i.val

private theorem C005_bound_00 : ∀ j : Fin 14, C005_digit 0 j < 5 := by decide +kernel

private theorem C005_bound_01 : ∀ j : Fin 14, C005_digit 1 j < 5 := by decide +kernel

private theorem C005_bound_02 : ∀ j : Fin 14, C005_digit 2 j < 5 := by decide +kernel

private theorem C005_bound_03 : ∀ j : Fin 14, C005_digit 3 j < 5 := by decide +kernel

private theorem C005_bound_04 : ∀ j : Fin 14, C005_digit 4 j < 5 := by decide +kernel

private theorem C005_bound_05 : ∀ j : Fin 14, C005_digit 5 j < 5 := by decide +kernel

private theorem C005_bound_06 : ∀ j : Fin 14, C005_digit 6 j < 5 := by decide +kernel

private theorem C005_bound_07 : ∀ j : Fin 14, C005_digit 7 j < 5 := by decide +kernel

private theorem C005_bound_08 : ∀ j : Fin 14, C005_digit 8 j < 5 := by decide +kernel

private theorem C005_bound_09 : ∀ j : Fin 14, C005_digit 9 j < 5 := by decide +kernel

private theorem C005_bound_10 : ∀ j : Fin 14, C005_digit 10 j < 5 := by decide +kernel

private theorem C005_bound_11 : ∀ j : Fin 14, C005_digit 11 j < 5 := by decide +kernel

private theorem C005_bound_12 : ∀ j : Fin 14, C005_digit 12 j < 5 := by decide +kernel

private theorem C005_bound_13 : ∀ j : Fin 14, C005_digit 13 j < 5 := by decide +kernel

theorem C005_bound : ∀ i j : Fin 14, C005_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C005_bound_00 j
  · exact C005_bound_01 j
  · exact C005_bound_02 j
  · exact C005_bound_03 j
  · exact C005_bound_04 j
  · exact C005_bound_05 j
  · exact C005_bound_06 j
  · exact C005_bound_07 j
  · exact C005_bound_08 j
  · exact C005_bound_09 j
  · exact C005_bound_10 j
  · exact C005_bound_11 j
  · exact C005_bound_12 j
  · exact C005_bound_13 j

private theorem C005_row_00 : pack 256 (C005_digit 0)=C005_rowCode 0 := by decide +kernel

private theorem C005_row_01 : pack 256 (C005_digit 1)=C005_rowCode 1 := by decide +kernel

private theorem C005_row_02 : pack 256 (C005_digit 2)=C005_rowCode 2 := by decide +kernel

private theorem C005_row_03 : pack 256 (C005_digit 3)=C005_rowCode 3 := by decide +kernel

private theorem C005_row_04 : pack 256 (C005_digit 4)=C005_rowCode 4 := by decide +kernel

private theorem C005_row_05 : pack 256 (C005_digit 5)=C005_rowCode 5 := by decide +kernel

private theorem C005_row_06 : pack 256 (C005_digit 6)=C005_rowCode 6 := by decide +kernel

private theorem C005_row_07 : pack 256 (C005_digit 7)=C005_rowCode 7 := by decide +kernel

private theorem C005_row_08 : pack 256 (C005_digit 8)=C005_rowCode 8 := by decide +kernel

private theorem C005_row_09 : pack 256 (C005_digit 9)=C005_rowCode 9 := by decide +kernel

private theorem C005_row_10 : pack 256 (C005_digit 10)=C005_rowCode 10 := by decide +kernel

private theorem C005_row_11 : pack 256 (C005_digit 11)=C005_rowCode 11 := by decide +kernel

private theorem C005_row_12 : pack 256 (C005_digit 12)=C005_rowCode 12 := by decide +kernel

private theorem C005_row_13 : pack 256 (C005_digit 13)=C005_rowCode 13 := by decide +kernel

theorem C005_row_binding : ∀ i : Fin 14, pack 256 (C005_digit i)=C005_rowCode i := by
  intro i
  fin_cases i
  · exact C005_row_00
  · exact C005_row_01
  · exact C005_row_02
  · exact C005_row_03
  · exact C005_row_04
  · exact C005_row_05
  · exact C005_row_06
  · exact C005_row_07
  · exact C005_row_08
  · exact C005_row_09
  · exact C005_row_10
  · exact C005_row_11
  · exact C005_row_12
  · exact C005_row_13

private theorem C005_column_00 : reversePack 256 (fun j : Fin 14 => C005_digit j 0)=C005_columnCode 0 := by decide +kernel

private theorem C005_column_01 : reversePack 256 (fun j : Fin 14 => C005_digit j 1)=C005_columnCode 1 := by decide +kernel

private theorem C005_column_02 : reversePack 256 (fun j : Fin 14 => C005_digit j 2)=C005_columnCode 2 := by decide +kernel

private theorem C005_column_03 : reversePack 256 (fun j : Fin 14 => C005_digit j 3)=C005_columnCode 3 := by decide +kernel

private theorem C005_column_04 : reversePack 256 (fun j : Fin 14 => C005_digit j 4)=C005_columnCode 4 := by decide +kernel

private theorem C005_column_05 : reversePack 256 (fun j : Fin 14 => C005_digit j 5)=C005_columnCode 5 := by decide +kernel

private theorem C005_column_06 : reversePack 256 (fun j : Fin 14 => C005_digit j 6)=C005_columnCode 6 := by decide +kernel

private theorem C005_column_07 : reversePack 256 (fun j : Fin 14 => C005_digit j 7)=C005_columnCode 7 := by decide +kernel

private theorem C005_column_08 : reversePack 256 (fun j : Fin 14 => C005_digit j 8)=C005_columnCode 8 := by decide +kernel

private theorem C005_column_09 : reversePack 256 (fun j : Fin 14 => C005_digit j 9)=C005_columnCode 9 := by decide +kernel

private theorem C005_column_10 : reversePack 256 (fun j : Fin 14 => C005_digit j 10)=C005_columnCode 10 := by decide +kernel

private theorem C005_column_11 : reversePack 256 (fun j : Fin 14 => C005_digit j 11)=C005_columnCode 11 := by decide +kernel

private theorem C005_column_12 : reversePack 256 (fun j : Fin 14 => C005_digit j 12)=C005_columnCode 12 := by decide +kernel

private theorem C005_column_13 : reversePack 256 (fun j : Fin 14 => C005_digit j 13)=C005_columnCode 13 := by decide +kernel

theorem C005_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C005_digit j i)=C005_columnCode i := by
  intro i
  fin_cases i
  · exact C005_column_00
  · exact C005_column_01
  · exact C005_column_02
  · exact C005_column_03
  · exact C005_column_04
  · exact C005_column_05
  · exact C005_column_06
  · exact C005_column_07
  · exact C005_column_08
  · exact C005_column_09
  · exact C005_column_10
  · exact C005_column_11
  · exact C005_column_12
  · exact C005_column_13

def C005_data : PackedData 14 5 256 where
  raw := C005_digit
  digit_lt := C005_bound
  rowCode := C005_rowCode
  columnCode := C005_columnCode
  row_binding := C005_row_binding
  column_binding := C005_column_binding

def C006_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 95767598594
  | 1 => 1402645256196
  | 2 => 2512976228866
  | 3 => 1669689509888
  | 4 => 225540573184
  | 5 => 2202278035456
  | 6 => 1786706411520
  | 7 => 38654705664
  | 8 => 6391307
  | 9 => 1099578736640
  | 10 => 550846464064
  | 11 => 1653629517824
  | 12 => 2474974904320
  | 13 => 1649292607488
  | _ => 0

def C006_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 55340232221128786946
  | 1 => 18446744073709551616
  | 2 => 1208925819614629174706176
  | 3 => 55340232238375699459
  | 4 => 1125899907039489
  | 5 => 4835758618690737827741699
  | 6 => 4295164676
  | 7 => 81129638414662021928018757288193
  | 8 => 20283648771506241352541830972420
  | 9 => 197121
  | 10 => 80467311479657566180944904705
  | 11 => 288230384775463683
  | 12 => 316912650057057913337014387713
  | 13 => 61165071134412086086613596373504
  | _ => 0

def C006_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40564822838858794923126287433984
  | 1 => 81129643255032543095839109874690
  | 2 => 40564820430470263061322028811268
  | 3 => 4835703279022566214336515
  | 4 => 4835703351082359258743552
  | 5 => 2199073587204
  | 6 => 18889465931478580855299
  | 7 => 67371008
  | 8 => 60926460600302075529968880713728
  | 9 => 4398046511106
  | 10 => 309485083608322463091392513
  | 11 => 4398113619971
  | 12 => 16778244
  | 13 => 1126999418470403
  | _ => 0

def C006_digit (i j : Fin 14) : ℕ := packedDigit 3 (C006_lowColumnCode j) i.val

private theorem C006_bound_00 : ∀ j : Fin 14, C006_digit 0 j < 5 := by decide +kernel

private theorem C006_bound_01 : ∀ j : Fin 14, C006_digit 1 j < 5 := by decide +kernel

private theorem C006_bound_02 : ∀ j : Fin 14, C006_digit 2 j < 5 := by decide +kernel

private theorem C006_bound_03 : ∀ j : Fin 14, C006_digit 3 j < 5 := by decide +kernel

private theorem C006_bound_04 : ∀ j : Fin 14, C006_digit 4 j < 5 := by decide +kernel

private theorem C006_bound_05 : ∀ j : Fin 14, C006_digit 5 j < 5 := by decide +kernel

private theorem C006_bound_06 : ∀ j : Fin 14, C006_digit 6 j < 5 := by decide +kernel

private theorem C006_bound_07 : ∀ j : Fin 14, C006_digit 7 j < 5 := by decide +kernel

private theorem C006_bound_08 : ∀ j : Fin 14, C006_digit 8 j < 5 := by decide +kernel

private theorem C006_bound_09 : ∀ j : Fin 14, C006_digit 9 j < 5 := by decide +kernel

private theorem C006_bound_10 : ∀ j : Fin 14, C006_digit 10 j < 5 := by decide +kernel

private theorem C006_bound_11 : ∀ j : Fin 14, C006_digit 11 j < 5 := by decide +kernel

private theorem C006_bound_12 : ∀ j : Fin 14, C006_digit 12 j < 5 := by decide +kernel

private theorem C006_bound_13 : ∀ j : Fin 14, C006_digit 13 j < 5 := by decide +kernel

theorem C006_bound : ∀ i j : Fin 14, C006_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C006_bound_00 j
  · exact C006_bound_01 j
  · exact C006_bound_02 j
  · exact C006_bound_03 j
  · exact C006_bound_04 j
  · exact C006_bound_05 j
  · exact C006_bound_06 j
  · exact C006_bound_07 j
  · exact C006_bound_08 j
  · exact C006_bound_09 j
  · exact C006_bound_10 j
  · exact C006_bound_11 j
  · exact C006_bound_12 j
  · exact C006_bound_13 j

private theorem C006_row_00 : pack 256 (C006_digit 0)=C006_rowCode 0 := by decide +kernel

private theorem C006_row_01 : pack 256 (C006_digit 1)=C006_rowCode 1 := by decide +kernel

private theorem C006_row_02 : pack 256 (C006_digit 2)=C006_rowCode 2 := by decide +kernel

private theorem C006_row_03 : pack 256 (C006_digit 3)=C006_rowCode 3 := by decide +kernel

private theorem C006_row_04 : pack 256 (C006_digit 4)=C006_rowCode 4 := by decide +kernel

private theorem C006_row_05 : pack 256 (C006_digit 5)=C006_rowCode 5 := by decide +kernel

private theorem C006_row_06 : pack 256 (C006_digit 6)=C006_rowCode 6 := by decide +kernel

private theorem C006_row_07 : pack 256 (C006_digit 7)=C006_rowCode 7 := by decide +kernel

private theorem C006_row_08 : pack 256 (C006_digit 8)=C006_rowCode 8 := by decide +kernel

private theorem C006_row_09 : pack 256 (C006_digit 9)=C006_rowCode 9 := by decide +kernel

private theorem C006_row_10 : pack 256 (C006_digit 10)=C006_rowCode 10 := by decide +kernel

private theorem C006_row_11 : pack 256 (C006_digit 11)=C006_rowCode 11 := by decide +kernel

private theorem C006_row_12 : pack 256 (C006_digit 12)=C006_rowCode 12 := by decide +kernel

private theorem C006_row_13 : pack 256 (C006_digit 13)=C006_rowCode 13 := by decide +kernel

theorem C006_row_binding : ∀ i : Fin 14, pack 256 (C006_digit i)=C006_rowCode i := by
  intro i
  fin_cases i
  · exact C006_row_00
  · exact C006_row_01
  · exact C006_row_02
  · exact C006_row_03
  · exact C006_row_04
  · exact C006_row_05
  · exact C006_row_06
  · exact C006_row_07
  · exact C006_row_08
  · exact C006_row_09
  · exact C006_row_10
  · exact C006_row_11
  · exact C006_row_12
  · exact C006_row_13

private theorem C006_column_00 : reversePack 256 (fun j : Fin 14 => C006_digit j 0)=C006_columnCode 0 := by decide +kernel

private theorem C006_column_01 : reversePack 256 (fun j : Fin 14 => C006_digit j 1)=C006_columnCode 1 := by decide +kernel

private theorem C006_column_02 : reversePack 256 (fun j : Fin 14 => C006_digit j 2)=C006_columnCode 2 := by decide +kernel

private theorem C006_column_03 : reversePack 256 (fun j : Fin 14 => C006_digit j 3)=C006_columnCode 3 := by decide +kernel

private theorem C006_column_04 : reversePack 256 (fun j : Fin 14 => C006_digit j 4)=C006_columnCode 4 := by decide +kernel

private theorem C006_column_05 : reversePack 256 (fun j : Fin 14 => C006_digit j 5)=C006_columnCode 5 := by decide +kernel

private theorem C006_column_06 : reversePack 256 (fun j : Fin 14 => C006_digit j 6)=C006_columnCode 6 := by decide +kernel

private theorem C006_column_07 : reversePack 256 (fun j : Fin 14 => C006_digit j 7)=C006_columnCode 7 := by decide +kernel

private theorem C006_column_08 : reversePack 256 (fun j : Fin 14 => C006_digit j 8)=C006_columnCode 8 := by decide +kernel

private theorem C006_column_09 : reversePack 256 (fun j : Fin 14 => C006_digit j 9)=C006_columnCode 9 := by decide +kernel

private theorem C006_column_10 : reversePack 256 (fun j : Fin 14 => C006_digit j 10)=C006_columnCode 10 := by decide +kernel

private theorem C006_column_11 : reversePack 256 (fun j : Fin 14 => C006_digit j 11)=C006_columnCode 11 := by decide +kernel

private theorem C006_column_12 : reversePack 256 (fun j : Fin 14 => C006_digit j 12)=C006_columnCode 12 := by decide +kernel

private theorem C006_column_13 : reversePack 256 (fun j : Fin 14 => C006_digit j 13)=C006_columnCode 13 := by decide +kernel

theorem C006_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C006_digit j i)=C006_columnCode i := by
  intro i
  fin_cases i
  · exact C006_column_00
  · exact C006_column_01
  · exact C006_column_02
  · exact C006_column_03
  · exact C006_column_04
  · exact C006_column_05
  · exact C006_column_06
  · exact C006_column_07
  · exact C006_column_08
  · exact C006_column_09
  · exact C006_column_10
  · exact C006_column_11
  · exact C006_column_12
  · exact C006_column_13

def C006_data : PackedData 14 5 256 where
  raw := C006_digit
  digit_lt := C006_bound
  rowCode := C006_rowCode
  columnCode := C006_columnCode
  row_binding := C006_row_binding
  column_binding := C006_column_binding

def C007_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1179375642203
  | 1 => 1727824769603
  | 2 => 1747454396449
  | 3 => 2355857049728
  | 4 => 2495443478656
  | 5 => 1653595975680
  | 6 => 262144
  | 7 => 2097152
  | 8 => 1411375706329
  | 9 => 70866964480
  | 10 => 1100757410850
  | 11 => 1102749634560
  | 12 => 68719476736
  | 13 => 2476115804416
  | _ => 0

def C007_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2417870085973332059030275
  | 1 => 4835758618690737827741699
  | 2 => 81129638414662021928018757288193
  | 3 => 2417851639229275596652803
  | 4 => 81129950322245848988514045133570
  | 5 => 20282412021503309653218536194816
  | 6 => 55340513700417175553
  | 7 => 2417925498263147225744130
  | 8 => 81129950317541929248627188040192
  | 9 => 1208981159846850303557891
  | 10 => 40565748880740250956031821283586
  | 11 => 73786976303461892353
  | 12 => 81208866581917099492564246003969
  | 13 => 81130259802514857106648005280514
  | _ => 0

def C007_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61085226419729890059874834907394
  | 1 => 60847539519113092758997982839043
  | 2 => 20599327089485866115562914119939
  | 3 => 623824667799374345976021508
  | 4 => 623815223066408606719149060
  | 5 => 14167099450808026005507
  | 6 => 72057594037927936
  | 7 => 281474976710656
  | 8 => 20521022560391244223635978978306
  | 9 => 4722366482869678768384
  | 10 => 40881734284693664446567025737730
  | 11 => 4722366483969207173122
  | 12 => 256
  | 13 => 1237958947198060225269597188
  | _ => 0

def C007_digit (i j : Fin 14) : ℕ := packedDigit 3 (C007_lowColumnCode j) i.val

private theorem C007_bound_00 : ∀ j : Fin 14, C007_digit 0 j < 5 := by decide +kernel

private theorem C007_bound_01 : ∀ j : Fin 14, C007_digit 1 j < 5 := by decide +kernel

private theorem C007_bound_02 : ∀ j : Fin 14, C007_digit 2 j < 5 := by decide +kernel

private theorem C007_bound_03 : ∀ j : Fin 14, C007_digit 3 j < 5 := by decide +kernel

private theorem C007_bound_04 : ∀ j : Fin 14, C007_digit 4 j < 5 := by decide +kernel

private theorem C007_bound_05 : ∀ j : Fin 14, C007_digit 5 j < 5 := by decide +kernel

private theorem C007_bound_06 : ∀ j : Fin 14, C007_digit 6 j < 5 := by decide +kernel

private theorem C007_bound_07 : ∀ j : Fin 14, C007_digit 7 j < 5 := by decide +kernel

private theorem C007_bound_08 : ∀ j : Fin 14, C007_digit 8 j < 5 := by decide +kernel

private theorem C007_bound_09 : ∀ j : Fin 14, C007_digit 9 j < 5 := by decide +kernel

private theorem C007_bound_10 : ∀ j : Fin 14, C007_digit 10 j < 5 := by decide +kernel

private theorem C007_bound_11 : ∀ j : Fin 14, C007_digit 11 j < 5 := by decide +kernel

private theorem C007_bound_12 : ∀ j : Fin 14, C007_digit 12 j < 5 := by decide +kernel

private theorem C007_bound_13 : ∀ j : Fin 14, C007_digit 13 j < 5 := by decide +kernel

theorem C007_bound : ∀ i j : Fin 14, C007_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C007_bound_00 j
  · exact C007_bound_01 j
  · exact C007_bound_02 j
  · exact C007_bound_03 j
  · exact C007_bound_04 j
  · exact C007_bound_05 j
  · exact C007_bound_06 j
  · exact C007_bound_07 j
  · exact C007_bound_08 j
  · exact C007_bound_09 j
  · exact C007_bound_10 j
  · exact C007_bound_11 j
  · exact C007_bound_12 j
  · exact C007_bound_13 j

private theorem C007_row_00 : pack 256 (C007_digit 0)=C007_rowCode 0 := by decide +kernel

private theorem C007_row_01 : pack 256 (C007_digit 1)=C007_rowCode 1 := by decide +kernel

private theorem C007_row_02 : pack 256 (C007_digit 2)=C007_rowCode 2 := by decide +kernel

private theorem C007_row_03 : pack 256 (C007_digit 3)=C007_rowCode 3 := by decide +kernel

private theorem C007_row_04 : pack 256 (C007_digit 4)=C007_rowCode 4 := by decide +kernel

private theorem C007_row_05 : pack 256 (C007_digit 5)=C007_rowCode 5 := by decide +kernel

private theorem C007_row_06 : pack 256 (C007_digit 6)=C007_rowCode 6 := by decide +kernel

private theorem C007_row_07 : pack 256 (C007_digit 7)=C007_rowCode 7 := by decide +kernel

private theorem C007_row_08 : pack 256 (C007_digit 8)=C007_rowCode 8 := by decide +kernel

private theorem C007_row_09 : pack 256 (C007_digit 9)=C007_rowCode 9 := by decide +kernel

private theorem C007_row_10 : pack 256 (C007_digit 10)=C007_rowCode 10 := by decide +kernel

private theorem C007_row_11 : pack 256 (C007_digit 11)=C007_rowCode 11 := by decide +kernel

private theorem C007_row_12 : pack 256 (C007_digit 12)=C007_rowCode 12 := by decide +kernel

private theorem C007_row_13 : pack 256 (C007_digit 13)=C007_rowCode 13 := by decide +kernel

theorem C007_row_binding : ∀ i : Fin 14, pack 256 (C007_digit i)=C007_rowCode i := by
  intro i
  fin_cases i
  · exact C007_row_00
  · exact C007_row_01
  · exact C007_row_02
  · exact C007_row_03
  · exact C007_row_04
  · exact C007_row_05
  · exact C007_row_06
  · exact C007_row_07
  · exact C007_row_08
  · exact C007_row_09
  · exact C007_row_10
  · exact C007_row_11
  · exact C007_row_12
  · exact C007_row_13

private theorem C007_column_00 : reversePack 256 (fun j : Fin 14 => C007_digit j 0)=C007_columnCode 0 := by decide +kernel

private theorem C007_column_01 : reversePack 256 (fun j : Fin 14 => C007_digit j 1)=C007_columnCode 1 := by decide +kernel

private theorem C007_column_02 : reversePack 256 (fun j : Fin 14 => C007_digit j 2)=C007_columnCode 2 := by decide +kernel

private theorem C007_column_03 : reversePack 256 (fun j : Fin 14 => C007_digit j 3)=C007_columnCode 3 := by decide +kernel

private theorem C007_column_04 : reversePack 256 (fun j : Fin 14 => C007_digit j 4)=C007_columnCode 4 := by decide +kernel

private theorem C007_column_05 : reversePack 256 (fun j : Fin 14 => C007_digit j 5)=C007_columnCode 5 := by decide +kernel

private theorem C007_column_06 : reversePack 256 (fun j : Fin 14 => C007_digit j 6)=C007_columnCode 6 := by decide +kernel

private theorem C007_column_07 : reversePack 256 (fun j : Fin 14 => C007_digit j 7)=C007_columnCode 7 := by decide +kernel

private theorem C007_column_08 : reversePack 256 (fun j : Fin 14 => C007_digit j 8)=C007_columnCode 8 := by decide +kernel

private theorem C007_column_09 : reversePack 256 (fun j : Fin 14 => C007_digit j 9)=C007_columnCode 9 := by decide +kernel

private theorem C007_column_10 : reversePack 256 (fun j : Fin 14 => C007_digit j 10)=C007_columnCode 10 := by decide +kernel

private theorem C007_column_11 : reversePack 256 (fun j : Fin 14 => C007_digit j 11)=C007_columnCode 11 := by decide +kernel

private theorem C007_column_12 : reversePack 256 (fun j : Fin 14 => C007_digit j 12)=C007_columnCode 12 := by decide +kernel

private theorem C007_column_13 : reversePack 256 (fun j : Fin 14 => C007_digit j 13)=C007_columnCode 13 := by decide +kernel

theorem C007_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C007_digit j i)=C007_columnCode i := by
  intro i
  fin_cases i
  · exact C007_column_00
  · exact C007_column_01
  · exact C007_column_02
  · exact C007_column_03
  · exact C007_column_04
  · exact C007_column_05
  · exact C007_column_06
  · exact C007_column_07
  · exact C007_column_08
  · exact C007_column_09
  · exact C007_column_10
  · exact C007_column_11
  · exact C007_column_12
  · exact C007_column_13

def C007_data : PackedData 14 5 256 where
  raw := C007_digit
  digit_lt := C007_bound
  rowCode := C007_rowCode
  columnCode := C007_columnCode
  row_binding := C007_row_binding
  column_binding := C007_column_binding

def C008_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 837796497425
  | 1 => 1961247130658
  | 2 => 87528940760
  | 3 => 68736319680
  | 4 => 1719345952860
  | 5 => 1788904284352
  | 6 => 1119946541056
  | 7 => 549755846912
  | 8 => 206160527360
  | 9 => 137439215616
  | 10 => 835709370388
  | 11 => 2476115804416
  | 12 => 1653751198818
  | 13 => 68719476736
  | _ => 0

def C008_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 158461160731807133720966595073
  | 1 => 316915067908696579645410313218
  | 2 => 80466102553837951547475165184
  | 3 => 158456325028529801104174744068
  | 4 => 238922427582078395267439264768
  | 5 => 79540065375796971722303012864
  | 6 => 2422574005993602971337732
  | 7 => 158457533972795033889972224772
  | 8 => 238927263285357417825029915392
  | 9 => 79230580365903566860483560450
  | 10 => 317534037928340116398223196676
  | 11 => 1208925820177579128259585
  | 12 => 20283652388894307462902603383812
  | 13 => 238923636507970631540116816641
  | _ => 0

def C008_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20440870764383766913935753675777
  | 1 => 40881734294101792437122439054339
  | 2 => 238615369923969757797259804928
  | 3 => 928455066357524453105074432
  | 4 => 81367637237066567450019533684995
  | 5 => 928464511090492391452312067
  | 6 => 4835703350518309810470914
  | 7 => 1237940057732124348608675841
  | 8 => 281474976711424
  | 9 => 72057594037928448
  | 10 => 81288094739672248260193234781185
  | 11 => 1237958947198060225269597188
  | 12 => 40882043774407405531531248140291
  | 13 => 256
  | _ => 0

def C008_digit (i j : Fin 14) : ℕ := packedDigit 3 (C008_lowColumnCode j) i.val

private theorem C008_bound_00 : ∀ j : Fin 14, C008_digit 0 j < 5 := by decide +kernel

private theorem C008_bound_01 : ∀ j : Fin 14, C008_digit 1 j < 5 := by decide +kernel

private theorem C008_bound_02 : ∀ j : Fin 14, C008_digit 2 j < 5 := by decide +kernel

private theorem C008_bound_03 : ∀ j : Fin 14, C008_digit 3 j < 5 := by decide +kernel

private theorem C008_bound_04 : ∀ j : Fin 14, C008_digit 4 j < 5 := by decide +kernel

private theorem C008_bound_05 : ∀ j : Fin 14, C008_digit 5 j < 5 := by decide +kernel

private theorem C008_bound_06 : ∀ j : Fin 14, C008_digit 6 j < 5 := by decide +kernel

private theorem C008_bound_07 : ∀ j : Fin 14, C008_digit 7 j < 5 := by decide +kernel

private theorem C008_bound_08 : ∀ j : Fin 14, C008_digit 8 j < 5 := by decide +kernel

private theorem C008_bound_09 : ∀ j : Fin 14, C008_digit 9 j < 5 := by decide +kernel

private theorem C008_bound_10 : ∀ j : Fin 14, C008_digit 10 j < 5 := by decide +kernel

private theorem C008_bound_11 : ∀ j : Fin 14, C008_digit 11 j < 5 := by decide +kernel

private theorem C008_bound_12 : ∀ j : Fin 14, C008_digit 12 j < 5 := by decide +kernel

private theorem C008_bound_13 : ∀ j : Fin 14, C008_digit 13 j < 5 := by decide +kernel

theorem C008_bound : ∀ i j : Fin 14, C008_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C008_bound_00 j
  · exact C008_bound_01 j
  · exact C008_bound_02 j
  · exact C008_bound_03 j
  · exact C008_bound_04 j
  · exact C008_bound_05 j
  · exact C008_bound_06 j
  · exact C008_bound_07 j
  · exact C008_bound_08 j
  · exact C008_bound_09 j
  · exact C008_bound_10 j
  · exact C008_bound_11 j
  · exact C008_bound_12 j
  · exact C008_bound_13 j

private theorem C008_row_00 : pack 256 (C008_digit 0)=C008_rowCode 0 := by decide +kernel

private theorem C008_row_01 : pack 256 (C008_digit 1)=C008_rowCode 1 := by decide +kernel

private theorem C008_row_02 : pack 256 (C008_digit 2)=C008_rowCode 2 := by decide +kernel

private theorem C008_row_03 : pack 256 (C008_digit 3)=C008_rowCode 3 := by decide +kernel

private theorem C008_row_04 : pack 256 (C008_digit 4)=C008_rowCode 4 := by decide +kernel

private theorem C008_row_05 : pack 256 (C008_digit 5)=C008_rowCode 5 := by decide +kernel

private theorem C008_row_06 : pack 256 (C008_digit 6)=C008_rowCode 6 := by decide +kernel

private theorem C008_row_07 : pack 256 (C008_digit 7)=C008_rowCode 7 := by decide +kernel

private theorem C008_row_08 : pack 256 (C008_digit 8)=C008_rowCode 8 := by decide +kernel

private theorem C008_row_09 : pack 256 (C008_digit 9)=C008_rowCode 9 := by decide +kernel

private theorem C008_row_10 : pack 256 (C008_digit 10)=C008_rowCode 10 := by decide +kernel

private theorem C008_row_11 : pack 256 (C008_digit 11)=C008_rowCode 11 := by decide +kernel

private theorem C008_row_12 : pack 256 (C008_digit 12)=C008_rowCode 12 := by decide +kernel

private theorem C008_row_13 : pack 256 (C008_digit 13)=C008_rowCode 13 := by decide +kernel

theorem C008_row_binding : ∀ i : Fin 14, pack 256 (C008_digit i)=C008_rowCode i := by
  intro i
  fin_cases i
  · exact C008_row_00
  · exact C008_row_01
  · exact C008_row_02
  · exact C008_row_03
  · exact C008_row_04
  · exact C008_row_05
  · exact C008_row_06
  · exact C008_row_07
  · exact C008_row_08
  · exact C008_row_09
  · exact C008_row_10
  · exact C008_row_11
  · exact C008_row_12
  · exact C008_row_13

private theorem C008_column_00 : reversePack 256 (fun j : Fin 14 => C008_digit j 0)=C008_columnCode 0 := by decide +kernel

private theorem C008_column_01 : reversePack 256 (fun j : Fin 14 => C008_digit j 1)=C008_columnCode 1 := by decide +kernel

private theorem C008_column_02 : reversePack 256 (fun j : Fin 14 => C008_digit j 2)=C008_columnCode 2 := by decide +kernel

private theorem C008_column_03 : reversePack 256 (fun j : Fin 14 => C008_digit j 3)=C008_columnCode 3 := by decide +kernel

private theorem C008_column_04 : reversePack 256 (fun j : Fin 14 => C008_digit j 4)=C008_columnCode 4 := by decide +kernel

private theorem C008_column_05 : reversePack 256 (fun j : Fin 14 => C008_digit j 5)=C008_columnCode 5 := by decide +kernel

private theorem C008_column_06 : reversePack 256 (fun j : Fin 14 => C008_digit j 6)=C008_columnCode 6 := by decide +kernel

private theorem C008_column_07 : reversePack 256 (fun j : Fin 14 => C008_digit j 7)=C008_columnCode 7 := by decide +kernel

private theorem C008_column_08 : reversePack 256 (fun j : Fin 14 => C008_digit j 8)=C008_columnCode 8 := by decide +kernel

private theorem C008_column_09 : reversePack 256 (fun j : Fin 14 => C008_digit j 9)=C008_columnCode 9 := by decide +kernel

private theorem C008_column_10 : reversePack 256 (fun j : Fin 14 => C008_digit j 10)=C008_columnCode 10 := by decide +kernel

private theorem C008_column_11 : reversePack 256 (fun j : Fin 14 => C008_digit j 11)=C008_columnCode 11 := by decide +kernel

private theorem C008_column_12 : reversePack 256 (fun j : Fin 14 => C008_digit j 12)=C008_columnCode 12 := by decide +kernel

private theorem C008_column_13 : reversePack 256 (fun j : Fin 14 => C008_digit j 13)=C008_columnCode 13 := by decide +kernel

theorem C008_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C008_digit j i)=C008_columnCode i := by
  intro i
  fin_cases i
  · exact C008_column_00
  · exact C008_column_01
  · exact C008_column_02
  · exact C008_column_03
  · exact C008_column_04
  · exact C008_column_05
  · exact C008_column_06
  · exact C008_column_07
  · exact C008_column_08
  · exact C008_column_09
  · exact C008_column_10
  · exact C008_column_11
  · exact C008_column_12
  · exact C008_column_13

def C008_data : PackedData 14 5 256 where
  raw := C008_digit
  digit_lt := C008_bound
  rowCode := C008_rowCode
  columnCode := C008_columnCode
  row_binding := C008_row_binding
  column_binding := C008_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches00

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches01
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C009_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2362539325537
  | 1 => 1933314693280
  | 2 => 1892243751178
  | 3 => 9720301771
  | 4 => 286760452252
  | 5 => 3259073233
  | 6 => 1125282480640
  | 7 => 549755846912
  | 8 => 1786706542592
  | 9 => 549789434914
  | 10 => 2510832842824
  | 11 => 1653604451618
  | 12 => 2267744960576
  | 13 => 2208737363467
  | _ => 0

def C009_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60847847790419386928835235807233
  | 1 => 20283648771506241352541830972420
  | 2 => 80467311479657566180944904705
  | 3 => 60847852626122665668809748120580
  | 4 => 3626851245820199542456579
  | 5 => 61165071134485944274986570088962
  | 6 => 3626777459969787431027204
  | 7 => 80468520405188949334456271874
  | 8 => 60847848999345206544563922141698
  | 9 => 3626777458843887524250626
  | 10 => 20283649961542595036791936516096
  | 11 => 20282414439354949726893192249603
  | 12 => 79232998254436284274841945090
  | 13 => 81447484360174260875520819528452
  | _ => 0

def C009_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599636588626109310196923957764
  | 1 => 317536460539383713349574394883
  | 2 => 40645285328746429682943118279427
  | 3 => 60927390264202018950881652834304
  | 4 => 81367941891095477385681136845824
  | 5 => 20441795592690823546339843899392
  | 6 => 1208926107845005326614530
  | 7 => 1237940057732124348608675841
  | 8 => 18963252907773419061763
  | 9 => 40881734275248930917873470144513
  | 10 => 79542497413127070706110301188
  | 11 => 40882972215306664168122052771843
  | 12 => 309485083608602838539698436
  | 13 => 60926460600302074688842502307844
  | _ => 0

def C009_digit (i j : Fin 14) : ℕ := packedDigit 3 (C009_lowColumnCode j) i.val

private theorem C009_bound_00 : ∀ j : Fin 14, C009_digit 0 j < 5 := by decide +kernel

private theorem C009_bound_01 : ∀ j : Fin 14, C009_digit 1 j < 5 := by decide +kernel

private theorem C009_bound_02 : ∀ j : Fin 14, C009_digit 2 j < 5 := by decide +kernel

private theorem C009_bound_03 : ∀ j : Fin 14, C009_digit 3 j < 5 := by decide +kernel

private theorem C009_bound_04 : ∀ j : Fin 14, C009_digit 4 j < 5 := by decide +kernel

private theorem C009_bound_05 : ∀ j : Fin 14, C009_digit 5 j < 5 := by decide +kernel

private theorem C009_bound_06 : ∀ j : Fin 14, C009_digit 6 j < 5 := by decide +kernel

private theorem C009_bound_07 : ∀ j : Fin 14, C009_digit 7 j < 5 := by decide +kernel

private theorem C009_bound_08 : ∀ j : Fin 14, C009_digit 8 j < 5 := by decide +kernel

private theorem C009_bound_09 : ∀ j : Fin 14, C009_digit 9 j < 5 := by decide +kernel

private theorem C009_bound_10 : ∀ j : Fin 14, C009_digit 10 j < 5 := by decide +kernel

private theorem C009_bound_11 : ∀ j : Fin 14, C009_digit 11 j < 5 := by decide +kernel

private theorem C009_bound_12 : ∀ j : Fin 14, C009_digit 12 j < 5 := by decide +kernel

private theorem C009_bound_13 : ∀ j : Fin 14, C009_digit 13 j < 5 := by decide +kernel

theorem C009_bound : ∀ i j : Fin 14, C009_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C009_bound_00 j
  · exact C009_bound_01 j
  · exact C009_bound_02 j
  · exact C009_bound_03 j
  · exact C009_bound_04 j
  · exact C009_bound_05 j
  · exact C009_bound_06 j
  · exact C009_bound_07 j
  · exact C009_bound_08 j
  · exact C009_bound_09 j
  · exact C009_bound_10 j
  · exact C009_bound_11 j
  · exact C009_bound_12 j
  · exact C009_bound_13 j

private theorem C009_row_00 : pack 256 (C009_digit 0)=C009_rowCode 0 := by decide +kernel

private theorem C009_row_01 : pack 256 (C009_digit 1)=C009_rowCode 1 := by decide +kernel

private theorem C009_row_02 : pack 256 (C009_digit 2)=C009_rowCode 2 := by decide +kernel

private theorem C009_row_03 : pack 256 (C009_digit 3)=C009_rowCode 3 := by decide +kernel

private theorem C009_row_04 : pack 256 (C009_digit 4)=C009_rowCode 4 := by decide +kernel

private theorem C009_row_05 : pack 256 (C009_digit 5)=C009_rowCode 5 := by decide +kernel

private theorem C009_row_06 : pack 256 (C009_digit 6)=C009_rowCode 6 := by decide +kernel

private theorem C009_row_07 : pack 256 (C009_digit 7)=C009_rowCode 7 := by decide +kernel

private theorem C009_row_08 : pack 256 (C009_digit 8)=C009_rowCode 8 := by decide +kernel

private theorem C009_row_09 : pack 256 (C009_digit 9)=C009_rowCode 9 := by decide +kernel

private theorem C009_row_10 : pack 256 (C009_digit 10)=C009_rowCode 10 := by decide +kernel

private theorem C009_row_11 : pack 256 (C009_digit 11)=C009_rowCode 11 := by decide +kernel

private theorem C009_row_12 : pack 256 (C009_digit 12)=C009_rowCode 12 := by decide +kernel

private theorem C009_row_13 : pack 256 (C009_digit 13)=C009_rowCode 13 := by decide +kernel

theorem C009_row_binding : ∀ i : Fin 14, pack 256 (C009_digit i)=C009_rowCode i := by
  intro i
  fin_cases i
  · exact C009_row_00
  · exact C009_row_01
  · exact C009_row_02
  · exact C009_row_03
  · exact C009_row_04
  · exact C009_row_05
  · exact C009_row_06
  · exact C009_row_07
  · exact C009_row_08
  · exact C009_row_09
  · exact C009_row_10
  · exact C009_row_11
  · exact C009_row_12
  · exact C009_row_13

private theorem C009_column_00 : reversePack 256 (fun j : Fin 14 => C009_digit j 0)=C009_columnCode 0 := by decide +kernel

private theorem C009_column_01 : reversePack 256 (fun j : Fin 14 => C009_digit j 1)=C009_columnCode 1 := by decide +kernel

private theorem C009_column_02 : reversePack 256 (fun j : Fin 14 => C009_digit j 2)=C009_columnCode 2 := by decide +kernel

private theorem C009_column_03 : reversePack 256 (fun j : Fin 14 => C009_digit j 3)=C009_columnCode 3 := by decide +kernel

private theorem C009_column_04 : reversePack 256 (fun j : Fin 14 => C009_digit j 4)=C009_columnCode 4 := by decide +kernel

private theorem C009_column_05 : reversePack 256 (fun j : Fin 14 => C009_digit j 5)=C009_columnCode 5 := by decide +kernel

private theorem C009_column_06 : reversePack 256 (fun j : Fin 14 => C009_digit j 6)=C009_columnCode 6 := by decide +kernel

private theorem C009_column_07 : reversePack 256 (fun j : Fin 14 => C009_digit j 7)=C009_columnCode 7 := by decide +kernel

private theorem C009_column_08 : reversePack 256 (fun j : Fin 14 => C009_digit j 8)=C009_columnCode 8 := by decide +kernel

private theorem C009_column_09 : reversePack 256 (fun j : Fin 14 => C009_digit j 9)=C009_columnCode 9 := by decide +kernel

private theorem C009_column_10 : reversePack 256 (fun j : Fin 14 => C009_digit j 10)=C009_columnCode 10 := by decide +kernel

private theorem C009_column_11 : reversePack 256 (fun j : Fin 14 => C009_digit j 11)=C009_columnCode 11 := by decide +kernel

private theorem C009_column_12 : reversePack 256 (fun j : Fin 14 => C009_digit j 12)=C009_columnCode 12 := by decide +kernel

private theorem C009_column_13 : reversePack 256 (fun j : Fin 14 => C009_digit j 13)=C009_columnCode 13 := by decide +kernel

theorem C009_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C009_digit j i)=C009_columnCode i := by
  intro i
  fin_cases i
  · exact C009_column_00
  · exact C009_column_01
  · exact C009_column_02
  · exact C009_column_03
  · exact C009_column_04
  · exact C009_column_05
  · exact C009_column_06
  · exact C009_column_07
  · exact C009_column_08
  · exact C009_column_09
  · exact C009_column_10
  · exact C009_column_11
  · exact C009_column_12
  · exact C009_column_13

def C009_data : PackedData 14 5 256 where
  raw := C009_digit
  digit_lt := C009_bound
  rowCode := C009_rowCode
  columnCode := C009_columnCode
  row_binding := C009_row_binding
  column_binding := C009_column_binding

def C010_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1181420734481
  | 1 => 1795872143377
  | 2 => 240694903442
  | 3 => 310901879384
  | 4 => 2337724840161
  | 5 => 2276872792274
  | 6 => 223338305536
  | 7 => 1731182766083
  | 8 => 1677236109824
  | 9 => 225502630417
  | 10 => 2510484935308
  | 11 => 310637113620
  | 12 => 783213801986
  | 13 => 2365520431196
  | _ => 0

def C010_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81289337520100356867622768345345
  | 1 => 60847848999345206544563922141698
  | 2 => 20283649961542595036791936516096
  | 3 => 81208867790787868235646380344324
  | 4 => 81368252570827269240149642576644
  | 5 => 40882969806844488605192687780867
  | 6 => 238308293339645257315808052226
  | 7 => 80161453247295062800687432193
  | 8 => 81368256197660068032584295252482
  | 9 => 238303457562579822508565922818
  | 10 => 60926768885812650868029544988676
  | 11 => 61086156083740513943017973088513
  | 12 => 40803746484755870051202804941313
  | 13 => 81208871412879780901317716738818
  | _ => 0

def C010_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20440870783328428120221480452354
  | 1 => 20440870778624652778097120182787
  | 2 => 40723895730185389746691806331648
  | 3 => 237995195719608912549165401088
  | 4 => 20600255558682357259200874152452
  | 5 => 40724208832564973726633191080196
  | 6 => 4840425644941386344170240
  | 7 => 60847233656121614683467115725059
  | 8 => 1208926107848303895052291
  | 9 => 20440867142365278685880123523840
  | 10 => 81209486760789064181692957459460
  | 11 => 81289332693915527139074913862656
  | 12 => 40564820430470263344995978380033
  | 13 => 81367637241788933936179157598724
  | _ => 0

def C010_digit (i j : Fin 14) : ℕ := packedDigit 3 (C010_lowColumnCode j) i.val

private theorem C010_bound_00 : ∀ j : Fin 14, C010_digit 0 j < 5 := by decide +kernel

private theorem C010_bound_01 : ∀ j : Fin 14, C010_digit 1 j < 5 := by decide +kernel

private theorem C010_bound_02 : ∀ j : Fin 14, C010_digit 2 j < 5 := by decide +kernel

private theorem C010_bound_03 : ∀ j : Fin 14, C010_digit 3 j < 5 := by decide +kernel

private theorem C010_bound_04 : ∀ j : Fin 14, C010_digit 4 j < 5 := by decide +kernel

private theorem C010_bound_05 : ∀ j : Fin 14, C010_digit 5 j < 5 := by decide +kernel

private theorem C010_bound_06 : ∀ j : Fin 14, C010_digit 6 j < 5 := by decide +kernel

private theorem C010_bound_07 : ∀ j : Fin 14, C010_digit 7 j < 5 := by decide +kernel

private theorem C010_bound_08 : ∀ j : Fin 14, C010_digit 8 j < 5 := by decide +kernel

private theorem C010_bound_09 : ∀ j : Fin 14, C010_digit 9 j < 5 := by decide +kernel

private theorem C010_bound_10 : ∀ j : Fin 14, C010_digit 10 j < 5 := by decide +kernel

private theorem C010_bound_11 : ∀ j : Fin 14, C010_digit 11 j < 5 := by decide +kernel

private theorem C010_bound_12 : ∀ j : Fin 14, C010_digit 12 j < 5 := by decide +kernel

private theorem C010_bound_13 : ∀ j : Fin 14, C010_digit 13 j < 5 := by decide +kernel

theorem C010_bound : ∀ i j : Fin 14, C010_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C010_bound_00 j
  · exact C010_bound_01 j
  · exact C010_bound_02 j
  · exact C010_bound_03 j
  · exact C010_bound_04 j
  · exact C010_bound_05 j
  · exact C010_bound_06 j
  · exact C010_bound_07 j
  · exact C010_bound_08 j
  · exact C010_bound_09 j
  · exact C010_bound_10 j
  · exact C010_bound_11 j
  · exact C010_bound_12 j
  · exact C010_bound_13 j

private theorem C010_row_00 : pack 256 (C010_digit 0)=C010_rowCode 0 := by decide +kernel

private theorem C010_row_01 : pack 256 (C010_digit 1)=C010_rowCode 1 := by decide +kernel

private theorem C010_row_02 : pack 256 (C010_digit 2)=C010_rowCode 2 := by decide +kernel

private theorem C010_row_03 : pack 256 (C010_digit 3)=C010_rowCode 3 := by decide +kernel

private theorem C010_row_04 : pack 256 (C010_digit 4)=C010_rowCode 4 := by decide +kernel

private theorem C010_row_05 : pack 256 (C010_digit 5)=C010_rowCode 5 := by decide +kernel

private theorem C010_row_06 : pack 256 (C010_digit 6)=C010_rowCode 6 := by decide +kernel

private theorem C010_row_07 : pack 256 (C010_digit 7)=C010_rowCode 7 := by decide +kernel

private theorem C010_row_08 : pack 256 (C010_digit 8)=C010_rowCode 8 := by decide +kernel

private theorem C010_row_09 : pack 256 (C010_digit 9)=C010_rowCode 9 := by decide +kernel

private theorem C010_row_10 : pack 256 (C010_digit 10)=C010_rowCode 10 := by decide +kernel

private theorem C010_row_11 : pack 256 (C010_digit 11)=C010_rowCode 11 := by decide +kernel

private theorem C010_row_12 : pack 256 (C010_digit 12)=C010_rowCode 12 := by decide +kernel

private theorem C010_row_13 : pack 256 (C010_digit 13)=C010_rowCode 13 := by decide +kernel

theorem C010_row_binding : ∀ i : Fin 14, pack 256 (C010_digit i)=C010_rowCode i := by
  intro i
  fin_cases i
  · exact C010_row_00
  · exact C010_row_01
  · exact C010_row_02
  · exact C010_row_03
  · exact C010_row_04
  · exact C010_row_05
  · exact C010_row_06
  · exact C010_row_07
  · exact C010_row_08
  · exact C010_row_09
  · exact C010_row_10
  · exact C010_row_11
  · exact C010_row_12
  · exact C010_row_13

private theorem C010_column_00 : reversePack 256 (fun j : Fin 14 => C010_digit j 0)=C010_columnCode 0 := by decide +kernel

private theorem C010_column_01 : reversePack 256 (fun j : Fin 14 => C010_digit j 1)=C010_columnCode 1 := by decide +kernel

private theorem C010_column_02 : reversePack 256 (fun j : Fin 14 => C010_digit j 2)=C010_columnCode 2 := by decide +kernel

private theorem C010_column_03 : reversePack 256 (fun j : Fin 14 => C010_digit j 3)=C010_columnCode 3 := by decide +kernel

private theorem C010_column_04 : reversePack 256 (fun j : Fin 14 => C010_digit j 4)=C010_columnCode 4 := by decide +kernel

private theorem C010_column_05 : reversePack 256 (fun j : Fin 14 => C010_digit j 5)=C010_columnCode 5 := by decide +kernel

private theorem C010_column_06 : reversePack 256 (fun j : Fin 14 => C010_digit j 6)=C010_columnCode 6 := by decide +kernel

private theorem C010_column_07 : reversePack 256 (fun j : Fin 14 => C010_digit j 7)=C010_columnCode 7 := by decide +kernel

private theorem C010_column_08 : reversePack 256 (fun j : Fin 14 => C010_digit j 8)=C010_columnCode 8 := by decide +kernel

private theorem C010_column_09 : reversePack 256 (fun j : Fin 14 => C010_digit j 9)=C010_columnCode 9 := by decide +kernel

private theorem C010_column_10 : reversePack 256 (fun j : Fin 14 => C010_digit j 10)=C010_columnCode 10 := by decide +kernel

private theorem C010_column_11 : reversePack 256 (fun j : Fin 14 => C010_digit j 11)=C010_columnCode 11 := by decide +kernel

private theorem C010_column_12 : reversePack 256 (fun j : Fin 14 => C010_digit j 12)=C010_columnCode 12 := by decide +kernel

private theorem C010_column_13 : reversePack 256 (fun j : Fin 14 => C010_digit j 13)=C010_columnCode 13 := by decide +kernel

theorem C010_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C010_digit j i)=C010_columnCode i := by
  intro i
  fin_cases i
  · exact C010_column_00
  · exact C010_column_01
  · exact C010_column_02
  · exact C010_column_03
  · exact C010_column_04
  · exact C010_column_05
  · exact C010_column_06
  · exact C010_column_07
  · exact C010_column_08
  · exact C010_column_09
  · exact C010_column_10
  · exact C010_column_11
  · exact C010_column_12
  · exact C010_column_13

def C010_data : PackedData 14 5 256 where
  raw := C010_digit
  digit_lt := C010_bound
  rowCode := C010_rowCode
  columnCode := C010_columnCode
  row_binding := C010_row_binding
  column_binding := C010_column_binding

def C011_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2277679318116
  | 1 => 1400333734546
  | 2 => 1342314517784
  | 3 => 2209125381722
  | 4 => 1410226325019
  | 5 => 301995239184
  | 6 => 1790079186954
  | 7 => 1813726234128
  | 8 => 2619490961
  | 9 => 1667848541852
  | 10 => 2364919132876
  | 11 => 2474193732834
  | 12 => 1271753621699
  | 13 => 1653751198818
  | _ => 0

def C011_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40803127519476968247844445094404
  | 1 => 81130877577775924026324444971524
  | 2 => 20521026182483012774106354680321
  | 3 => 40565439400434566647337262907650
  | 4 => 61165383032624967152166840107268
  | 5 => 20282414448873757339664989291008
  | 6 => 238924850156084672540115665153
  | 7 => 40803433377709618418637965689602
  | 8 => 61005994635234392113664426508800
  | 9 => 20520717906417530124623423799554
  | 10 => 81129640837217653799187210436609
  | 11 => 316916286279465336098835923713
  | 12 => 159696682919597967273592292353
  | 13 => 61006927925893420251645076439556
  | _ => 0

def C011_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81446862986414738172521434120452
  | 1 => 40723895716036664703087565538306
  | 2 => 238924850230087535739783086850
  | 3 => 40802816820874300758222058881028
  | 4 => 61084916925349194220005725832194
  | 5 => 159697901345634890644642268160
  | 6 => 40644052219706573952979323322883
  | 7 => 158459951879775623472692265475
  | 8 => 20441486126588914597560324194304
  | 9 => 81367945503705909400412761489411
  | 10 => 81209796255317260504801938178564
  | 11 => 40882662749131256470120966390788
  | 12 => 60848157284874158257945461391874
  | 13 => 40882043774407405531531248140291
  | _ => 0

def C011_digit (i j : Fin 14) : ℕ := packedDigit 3 (C011_lowColumnCode j) i.val

private theorem C011_bound_00 : ∀ j : Fin 14, C011_digit 0 j < 5 := by decide +kernel

private theorem C011_bound_01 : ∀ j : Fin 14, C011_digit 1 j < 5 := by decide +kernel

private theorem C011_bound_02 : ∀ j : Fin 14, C011_digit 2 j < 5 := by decide +kernel

private theorem C011_bound_03 : ∀ j : Fin 14, C011_digit 3 j < 5 := by decide +kernel

private theorem C011_bound_04 : ∀ j : Fin 14, C011_digit 4 j < 5 := by decide +kernel

private theorem C011_bound_05 : ∀ j : Fin 14, C011_digit 5 j < 5 := by decide +kernel

private theorem C011_bound_06 : ∀ j : Fin 14, C011_digit 6 j < 5 := by decide +kernel

private theorem C011_bound_07 : ∀ j : Fin 14, C011_digit 7 j < 5 := by decide +kernel

private theorem C011_bound_08 : ∀ j : Fin 14, C011_digit 8 j < 5 := by decide +kernel

private theorem C011_bound_09 : ∀ j : Fin 14, C011_digit 9 j < 5 := by decide +kernel

private theorem C011_bound_10 : ∀ j : Fin 14, C011_digit 10 j < 5 := by decide +kernel

private theorem C011_bound_11 : ∀ j : Fin 14, C011_digit 11 j < 5 := by decide +kernel

private theorem C011_bound_12 : ∀ j : Fin 14, C011_digit 12 j < 5 := by decide +kernel

private theorem C011_bound_13 : ∀ j : Fin 14, C011_digit 13 j < 5 := by decide +kernel

theorem C011_bound : ∀ i j : Fin 14, C011_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C011_bound_00 j
  · exact C011_bound_01 j
  · exact C011_bound_02 j
  · exact C011_bound_03 j
  · exact C011_bound_04 j
  · exact C011_bound_05 j
  · exact C011_bound_06 j
  · exact C011_bound_07 j
  · exact C011_bound_08 j
  · exact C011_bound_09 j
  · exact C011_bound_10 j
  · exact C011_bound_11 j
  · exact C011_bound_12 j
  · exact C011_bound_13 j

private theorem C011_row_00 : pack 256 (C011_digit 0)=C011_rowCode 0 := by decide +kernel

private theorem C011_row_01 : pack 256 (C011_digit 1)=C011_rowCode 1 := by decide +kernel

private theorem C011_row_02 : pack 256 (C011_digit 2)=C011_rowCode 2 := by decide +kernel

private theorem C011_row_03 : pack 256 (C011_digit 3)=C011_rowCode 3 := by decide +kernel

private theorem C011_row_04 : pack 256 (C011_digit 4)=C011_rowCode 4 := by decide +kernel

private theorem C011_row_05 : pack 256 (C011_digit 5)=C011_rowCode 5 := by decide +kernel

private theorem C011_row_06 : pack 256 (C011_digit 6)=C011_rowCode 6 := by decide +kernel

private theorem C011_row_07 : pack 256 (C011_digit 7)=C011_rowCode 7 := by decide +kernel

private theorem C011_row_08 : pack 256 (C011_digit 8)=C011_rowCode 8 := by decide +kernel

private theorem C011_row_09 : pack 256 (C011_digit 9)=C011_rowCode 9 := by decide +kernel

private theorem C011_row_10 : pack 256 (C011_digit 10)=C011_rowCode 10 := by decide +kernel

private theorem C011_row_11 : pack 256 (C011_digit 11)=C011_rowCode 11 := by decide +kernel

private theorem C011_row_12 : pack 256 (C011_digit 12)=C011_rowCode 12 := by decide +kernel

private theorem C011_row_13 : pack 256 (C011_digit 13)=C011_rowCode 13 := by decide +kernel

theorem C011_row_binding : ∀ i : Fin 14, pack 256 (C011_digit i)=C011_rowCode i := by
  intro i
  fin_cases i
  · exact C011_row_00
  · exact C011_row_01
  · exact C011_row_02
  · exact C011_row_03
  · exact C011_row_04
  · exact C011_row_05
  · exact C011_row_06
  · exact C011_row_07
  · exact C011_row_08
  · exact C011_row_09
  · exact C011_row_10
  · exact C011_row_11
  · exact C011_row_12
  · exact C011_row_13

private theorem C011_column_00 : reversePack 256 (fun j : Fin 14 => C011_digit j 0)=C011_columnCode 0 := by decide +kernel

private theorem C011_column_01 : reversePack 256 (fun j : Fin 14 => C011_digit j 1)=C011_columnCode 1 := by decide +kernel

private theorem C011_column_02 : reversePack 256 (fun j : Fin 14 => C011_digit j 2)=C011_columnCode 2 := by decide +kernel

private theorem C011_column_03 : reversePack 256 (fun j : Fin 14 => C011_digit j 3)=C011_columnCode 3 := by decide +kernel

private theorem C011_column_04 : reversePack 256 (fun j : Fin 14 => C011_digit j 4)=C011_columnCode 4 := by decide +kernel

private theorem C011_column_05 : reversePack 256 (fun j : Fin 14 => C011_digit j 5)=C011_columnCode 5 := by decide +kernel

private theorem C011_column_06 : reversePack 256 (fun j : Fin 14 => C011_digit j 6)=C011_columnCode 6 := by decide +kernel

private theorem C011_column_07 : reversePack 256 (fun j : Fin 14 => C011_digit j 7)=C011_columnCode 7 := by decide +kernel

private theorem C011_column_08 : reversePack 256 (fun j : Fin 14 => C011_digit j 8)=C011_columnCode 8 := by decide +kernel

private theorem C011_column_09 : reversePack 256 (fun j : Fin 14 => C011_digit j 9)=C011_columnCode 9 := by decide +kernel

private theorem C011_column_10 : reversePack 256 (fun j : Fin 14 => C011_digit j 10)=C011_columnCode 10 := by decide +kernel

private theorem C011_column_11 : reversePack 256 (fun j : Fin 14 => C011_digit j 11)=C011_columnCode 11 := by decide +kernel

private theorem C011_column_12 : reversePack 256 (fun j : Fin 14 => C011_digit j 12)=C011_columnCode 12 := by decide +kernel

private theorem C011_column_13 : reversePack 256 (fun j : Fin 14 => C011_digit j 13)=C011_columnCode 13 := by decide +kernel

theorem C011_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C011_digit j i)=C011_columnCode i := by
  intro i
  fin_cases i
  · exact C011_column_00
  · exact C011_column_01
  · exact C011_column_02
  · exact C011_column_03
  · exact C011_column_04
  · exact C011_column_05
  · exact C011_column_06
  · exact C011_column_07
  · exact C011_column_08
  · exact C011_column_09
  · exact C011_column_10
  · exact C011_column_11
  · exact C011_column_12
  · exact C011_column_13

def C011_data : PackedData 14 5 256 where
  raw := C011_digit
  digit_lt := C011_bound
  rowCode := C011_rowCode
  columnCode := C011_columnCode
  row_binding := C011_row_binding
  column_binding := C011_column_binding

def C012_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2407522699282
  | 1 => 1756658958482
  | 2 => 218312480866
  | 3 => 790610659426
  | 4 => 2289239728331
  | 5 => 838060087524
  | 6 => 646566674688
  | 7 => 8593114635
  | 8 => 2439728186905
  | 9 => 1403785877579
  | 10 => 657472210650
  | 11 => 30639465556
  | 12 => 2233387583010
  | 13 => 829334257859
  | _ => 0

def C012_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61006925508060226926437814370818
  | 1 => 317535251631937661486370128386
  | 2 => 60847541927464659072878991442432
  | 3 => 238307103284916887685542707204
  | 4 => 623810519074608926800543744
  | 5 => 20599944855283608366921449210114
  | 6 => 60926458191840116421296673522178
  | 7 => 20441488530218186764329249079300
  | 8 => 623805778261943829592801539
  | 9 => 60848469183031482359930704494593
  | 10 => 81130881204516345550554718733314
  | 11 => 317845955030759172127959614464
  | 12 => 81129639642477307759995258077443
  | 13 => 20599323472153067613576415412996
  | _ => 0

def C012_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40723280368072186714136554504964
  | 1 => 40723894502370103073580404441347
  | 2 => 40882046182796153563931515880192
  | 3 => 40882046197000145656262890357505
  | 4 => 60927385438017548381101284786436
  | 5 => 81447484360192707619611775927297
  | 6 => 1237940057732970976890781953
  | 7 => 60926460600265469709247659966464
  | 8 => 20520097736916728729092923589380
  | 9 => 60926771298923333036640064177154
  | 10 => 40803435795597935809894214271233
  | 11 => 81288406651978297964356100620288
  | 12 => 40881735484211716638995032309764
  | 13 => 60848157266003138505391680259073
  | _ => 0

def C012_digit (i j : Fin 14) : ℕ := packedDigit 3 (C012_lowColumnCode j) i.val

private theorem C012_bound_00 : ∀ j : Fin 14, C012_digit 0 j < 5 := by decide +kernel

private theorem C012_bound_01 : ∀ j : Fin 14, C012_digit 1 j < 5 := by decide +kernel

private theorem C012_bound_02 : ∀ j : Fin 14, C012_digit 2 j < 5 := by decide +kernel

private theorem C012_bound_03 : ∀ j : Fin 14, C012_digit 3 j < 5 := by decide +kernel

private theorem C012_bound_04 : ∀ j : Fin 14, C012_digit 4 j < 5 := by decide +kernel

private theorem C012_bound_05 : ∀ j : Fin 14, C012_digit 5 j < 5 := by decide +kernel

private theorem C012_bound_06 : ∀ j : Fin 14, C012_digit 6 j < 5 := by decide +kernel

private theorem C012_bound_07 : ∀ j : Fin 14, C012_digit 7 j < 5 := by decide +kernel

private theorem C012_bound_08 : ∀ j : Fin 14, C012_digit 8 j < 5 := by decide +kernel

private theorem C012_bound_09 : ∀ j : Fin 14, C012_digit 9 j < 5 := by decide +kernel

private theorem C012_bound_10 : ∀ j : Fin 14, C012_digit 10 j < 5 := by decide +kernel

private theorem C012_bound_11 : ∀ j : Fin 14, C012_digit 11 j < 5 := by decide +kernel

private theorem C012_bound_12 : ∀ j : Fin 14, C012_digit 12 j < 5 := by decide +kernel

private theorem C012_bound_13 : ∀ j : Fin 14, C012_digit 13 j < 5 := by decide +kernel

theorem C012_bound : ∀ i j : Fin 14, C012_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C012_bound_00 j
  · exact C012_bound_01 j
  · exact C012_bound_02 j
  · exact C012_bound_03 j
  · exact C012_bound_04 j
  · exact C012_bound_05 j
  · exact C012_bound_06 j
  · exact C012_bound_07 j
  · exact C012_bound_08 j
  · exact C012_bound_09 j
  · exact C012_bound_10 j
  · exact C012_bound_11 j
  · exact C012_bound_12 j
  · exact C012_bound_13 j

private theorem C012_row_00 : pack 256 (C012_digit 0)=C012_rowCode 0 := by decide +kernel

private theorem C012_row_01 : pack 256 (C012_digit 1)=C012_rowCode 1 := by decide +kernel

private theorem C012_row_02 : pack 256 (C012_digit 2)=C012_rowCode 2 := by decide +kernel

private theorem C012_row_03 : pack 256 (C012_digit 3)=C012_rowCode 3 := by decide +kernel

private theorem C012_row_04 : pack 256 (C012_digit 4)=C012_rowCode 4 := by decide +kernel

private theorem C012_row_05 : pack 256 (C012_digit 5)=C012_rowCode 5 := by decide +kernel

private theorem C012_row_06 : pack 256 (C012_digit 6)=C012_rowCode 6 := by decide +kernel

private theorem C012_row_07 : pack 256 (C012_digit 7)=C012_rowCode 7 := by decide +kernel

private theorem C012_row_08 : pack 256 (C012_digit 8)=C012_rowCode 8 := by decide +kernel

private theorem C012_row_09 : pack 256 (C012_digit 9)=C012_rowCode 9 := by decide +kernel

private theorem C012_row_10 : pack 256 (C012_digit 10)=C012_rowCode 10 := by decide +kernel

private theorem C012_row_11 : pack 256 (C012_digit 11)=C012_rowCode 11 := by decide +kernel

private theorem C012_row_12 : pack 256 (C012_digit 12)=C012_rowCode 12 := by decide +kernel

private theorem C012_row_13 : pack 256 (C012_digit 13)=C012_rowCode 13 := by decide +kernel

theorem C012_row_binding : ∀ i : Fin 14, pack 256 (C012_digit i)=C012_rowCode i := by
  intro i
  fin_cases i
  · exact C012_row_00
  · exact C012_row_01
  · exact C012_row_02
  · exact C012_row_03
  · exact C012_row_04
  · exact C012_row_05
  · exact C012_row_06
  · exact C012_row_07
  · exact C012_row_08
  · exact C012_row_09
  · exact C012_row_10
  · exact C012_row_11
  · exact C012_row_12
  · exact C012_row_13

private theorem C012_column_00 : reversePack 256 (fun j : Fin 14 => C012_digit j 0)=C012_columnCode 0 := by decide +kernel

private theorem C012_column_01 : reversePack 256 (fun j : Fin 14 => C012_digit j 1)=C012_columnCode 1 := by decide +kernel

private theorem C012_column_02 : reversePack 256 (fun j : Fin 14 => C012_digit j 2)=C012_columnCode 2 := by decide +kernel

private theorem C012_column_03 : reversePack 256 (fun j : Fin 14 => C012_digit j 3)=C012_columnCode 3 := by decide +kernel

private theorem C012_column_04 : reversePack 256 (fun j : Fin 14 => C012_digit j 4)=C012_columnCode 4 := by decide +kernel

private theorem C012_column_05 : reversePack 256 (fun j : Fin 14 => C012_digit j 5)=C012_columnCode 5 := by decide +kernel

private theorem C012_column_06 : reversePack 256 (fun j : Fin 14 => C012_digit j 6)=C012_columnCode 6 := by decide +kernel

private theorem C012_column_07 : reversePack 256 (fun j : Fin 14 => C012_digit j 7)=C012_columnCode 7 := by decide +kernel

private theorem C012_column_08 : reversePack 256 (fun j : Fin 14 => C012_digit j 8)=C012_columnCode 8 := by decide +kernel

private theorem C012_column_09 : reversePack 256 (fun j : Fin 14 => C012_digit j 9)=C012_columnCode 9 := by decide +kernel

private theorem C012_column_10 : reversePack 256 (fun j : Fin 14 => C012_digit j 10)=C012_columnCode 10 := by decide +kernel

private theorem C012_column_11 : reversePack 256 (fun j : Fin 14 => C012_digit j 11)=C012_columnCode 11 := by decide +kernel

private theorem C012_column_12 : reversePack 256 (fun j : Fin 14 => C012_digit j 12)=C012_columnCode 12 := by decide +kernel

private theorem C012_column_13 : reversePack 256 (fun j : Fin 14 => C012_digit j 13)=C012_columnCode 13 := by decide +kernel

theorem C012_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C012_digit j i)=C012_columnCode i := by
  intro i
  fin_cases i
  · exact C012_column_00
  · exact C012_column_01
  · exact C012_column_02
  · exact C012_column_03
  · exact C012_column_04
  · exact C012_column_05
  · exact C012_column_06
  · exact C012_column_07
  · exact C012_column_08
  · exact C012_column_09
  · exact C012_column_10
  · exact C012_column_11
  · exact C012_column_12
  · exact C012_column_13

def C012_data : PackedData 14 5 256 where
  raw := C012_digit
  digit_lt := C012_bound
  rowCode := C012_rowCode
  columnCode := C012_columnCode
  row_binding := C012_row_binding
  column_binding := C012_column_binding

def C013_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1799088870040
  | 1 => 1875296694852
  | 2 => 2345077622818
  | 3 => 27919401746
  | 4 => 2199024173585
  | 5 => 154641973760
  | 6 => 1649401659392
  | 7 => 1099528404992
  | 8 => 1125286249500
  | 9 => 2278652773148
  | 10 => 8590197794
  | 11 => 27120738458
  | 12 => 549755813888
  | 13 => 2233387583010
  | _ => 0

def C013_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40565440614137875675068049261568
  | 1 => 81130571719561863870350566359043
  | 2 => 618988909108621616097526018
  | 3 => 60847231233565910473220991222017
  | 4 => 618970019642694535563444993
  | 5 => 81130566888580951896911092187395
  | 6 => 20282720307068937837544745271555
  | 7 => 40566057156824252685354663150336
  | 8 => 9444805024432840048642
  | 9 => 618974742009454482071487492
  | 10 => 309494454554310808048763395
  | 11 => 81130568083339672062914201715201
  | 12 => 4722366485068668601090
  | 13 => 81208866596047450412638735172355
  | _ => 0

def C013_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 238304671266178207636397294083
  | 1 => 81129949122727941750205731439363
  | 2 => 40881736711971662516931124068868
  | 3 => 40724514700186440730939255619584
  | 4 => 20440867137680021862840465883140
  | 5 => 1227852179879779616555520
  | 6 => 4294967299
  | 7 => 1099511627778
  | 8 => 81367325320056598848187144536066
  | 9 => 81368562051188511360109930152196
  | 10 => 40881734275212109485121065779200
  | 11 => 40803122674365922932275554746368
  | 12 => 1
  | 13 => 40881735484211716638995032309764
  | _ => 0

def C013_digit (i j : Fin 14) : ℕ := packedDigit 3 (C013_lowColumnCode j) i.val

private theorem C013_bound_00 : ∀ j : Fin 14, C013_digit 0 j < 5 := by decide +kernel

private theorem C013_bound_01 : ∀ j : Fin 14, C013_digit 1 j < 5 := by decide +kernel

private theorem C013_bound_02 : ∀ j : Fin 14, C013_digit 2 j < 5 := by decide +kernel

private theorem C013_bound_03 : ∀ j : Fin 14, C013_digit 3 j < 5 := by decide +kernel

private theorem C013_bound_04 : ∀ j : Fin 14, C013_digit 4 j < 5 := by decide +kernel

private theorem C013_bound_05 : ∀ j : Fin 14, C013_digit 5 j < 5 := by decide +kernel

private theorem C013_bound_06 : ∀ j : Fin 14, C013_digit 6 j < 5 := by decide +kernel

private theorem C013_bound_07 : ∀ j : Fin 14, C013_digit 7 j < 5 := by decide +kernel

private theorem C013_bound_08 : ∀ j : Fin 14, C013_digit 8 j < 5 := by decide +kernel

private theorem C013_bound_09 : ∀ j : Fin 14, C013_digit 9 j < 5 := by decide +kernel

private theorem C013_bound_10 : ∀ j : Fin 14, C013_digit 10 j < 5 := by decide +kernel

private theorem C013_bound_11 : ∀ j : Fin 14, C013_digit 11 j < 5 := by decide +kernel

private theorem C013_bound_12 : ∀ j : Fin 14, C013_digit 12 j < 5 := by decide +kernel

private theorem C013_bound_13 : ∀ j : Fin 14, C013_digit 13 j < 5 := by decide +kernel

theorem C013_bound : ∀ i j : Fin 14, C013_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C013_bound_00 j
  · exact C013_bound_01 j
  · exact C013_bound_02 j
  · exact C013_bound_03 j
  · exact C013_bound_04 j
  · exact C013_bound_05 j
  · exact C013_bound_06 j
  · exact C013_bound_07 j
  · exact C013_bound_08 j
  · exact C013_bound_09 j
  · exact C013_bound_10 j
  · exact C013_bound_11 j
  · exact C013_bound_12 j
  · exact C013_bound_13 j

private theorem C013_row_00 : pack 256 (C013_digit 0)=C013_rowCode 0 := by decide +kernel

private theorem C013_row_01 : pack 256 (C013_digit 1)=C013_rowCode 1 := by decide +kernel

private theorem C013_row_02 : pack 256 (C013_digit 2)=C013_rowCode 2 := by decide +kernel

private theorem C013_row_03 : pack 256 (C013_digit 3)=C013_rowCode 3 := by decide +kernel

private theorem C013_row_04 : pack 256 (C013_digit 4)=C013_rowCode 4 := by decide +kernel

private theorem C013_row_05 : pack 256 (C013_digit 5)=C013_rowCode 5 := by decide +kernel

private theorem C013_row_06 : pack 256 (C013_digit 6)=C013_rowCode 6 := by decide +kernel

private theorem C013_row_07 : pack 256 (C013_digit 7)=C013_rowCode 7 := by decide +kernel

private theorem C013_row_08 : pack 256 (C013_digit 8)=C013_rowCode 8 := by decide +kernel

private theorem C013_row_09 : pack 256 (C013_digit 9)=C013_rowCode 9 := by decide +kernel

private theorem C013_row_10 : pack 256 (C013_digit 10)=C013_rowCode 10 := by decide +kernel

private theorem C013_row_11 : pack 256 (C013_digit 11)=C013_rowCode 11 := by decide +kernel

private theorem C013_row_12 : pack 256 (C013_digit 12)=C013_rowCode 12 := by decide +kernel

private theorem C013_row_13 : pack 256 (C013_digit 13)=C013_rowCode 13 := by decide +kernel

theorem C013_row_binding : ∀ i : Fin 14, pack 256 (C013_digit i)=C013_rowCode i := by
  intro i
  fin_cases i
  · exact C013_row_00
  · exact C013_row_01
  · exact C013_row_02
  · exact C013_row_03
  · exact C013_row_04
  · exact C013_row_05
  · exact C013_row_06
  · exact C013_row_07
  · exact C013_row_08
  · exact C013_row_09
  · exact C013_row_10
  · exact C013_row_11
  · exact C013_row_12
  · exact C013_row_13

private theorem C013_column_00 : reversePack 256 (fun j : Fin 14 => C013_digit j 0)=C013_columnCode 0 := by decide +kernel

private theorem C013_column_01 : reversePack 256 (fun j : Fin 14 => C013_digit j 1)=C013_columnCode 1 := by decide +kernel

private theorem C013_column_02 : reversePack 256 (fun j : Fin 14 => C013_digit j 2)=C013_columnCode 2 := by decide +kernel

private theorem C013_column_03 : reversePack 256 (fun j : Fin 14 => C013_digit j 3)=C013_columnCode 3 := by decide +kernel

private theorem C013_column_04 : reversePack 256 (fun j : Fin 14 => C013_digit j 4)=C013_columnCode 4 := by decide +kernel

private theorem C013_column_05 : reversePack 256 (fun j : Fin 14 => C013_digit j 5)=C013_columnCode 5 := by decide +kernel

private theorem C013_column_06 : reversePack 256 (fun j : Fin 14 => C013_digit j 6)=C013_columnCode 6 := by decide +kernel

private theorem C013_column_07 : reversePack 256 (fun j : Fin 14 => C013_digit j 7)=C013_columnCode 7 := by decide +kernel

private theorem C013_column_08 : reversePack 256 (fun j : Fin 14 => C013_digit j 8)=C013_columnCode 8 := by decide +kernel

private theorem C013_column_09 : reversePack 256 (fun j : Fin 14 => C013_digit j 9)=C013_columnCode 9 := by decide +kernel

private theorem C013_column_10 : reversePack 256 (fun j : Fin 14 => C013_digit j 10)=C013_columnCode 10 := by decide +kernel

private theorem C013_column_11 : reversePack 256 (fun j : Fin 14 => C013_digit j 11)=C013_columnCode 11 := by decide +kernel

private theorem C013_column_12 : reversePack 256 (fun j : Fin 14 => C013_digit j 12)=C013_columnCode 12 := by decide +kernel

private theorem C013_column_13 : reversePack 256 (fun j : Fin 14 => C013_digit j 13)=C013_columnCode 13 := by decide +kernel

theorem C013_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C013_digit j i)=C013_columnCode i := by
  intro i
  fin_cases i
  · exact C013_column_00
  · exact C013_column_01
  · exact C013_column_02
  · exact C013_column_03
  · exact C013_column_04
  · exact C013_column_05
  · exact C013_column_06
  · exact C013_column_07
  · exact C013_column_08
  · exact C013_column_09
  · exact C013_column_10
  · exact C013_column_11
  · exact C013_column_12
  · exact C013_column_13

def C013_data : PackedData 14 5 256 where
  raw := C013_digit
  digit_lt := C013_bound
  rowCode := C013_rowCode
  columnCode := C013_columnCode
  row_binding := C013_row_binding
  column_binding := C013_column_binding

def C014_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2276735920152
  | 1 => 554344452801
  | 2 => 707915163267
  | 3 => 240990590050
  | 4 => 860254513228
  | 5 => 2270093640200
  | 6 => 1125822496779
  | 7 => 586666051234
  | 8 => 1048576
  | 9 => 1813758686883
  | 10 => 26114140242
  | 11 => 726034614340
  | 12 => 2235539404900
  | 13 => 1327701009610
  | _ => 0

def C014_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40882972229418567216041082159360
  | 1 => 20599324690450121448013359480835
  | 2 => 60926767676849793650064875455232
  | 3 => 40882974647270277659568050995460
  | 4 => 40802506126864872538551026319618
  | 5 => 60847852626122881559034503102978
  | 6 => 20441486126588986369277044064258
  | 7 => 20599327103579106245500838347776
  | 8 => 20283342913273878853559704027392
  | 9 => 81129950322190726052771602235907
  | 10 => 81289332684397006351512031659008
  | 11 => 40882973438344530945858366210049
  | 12 => 60847847790419386928835235807233
  | 13 => 40882041356537391616892671688964
  | _ => 0

def C014_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 237689332727842040385001029892
  | 1 => 20283339272366215171807740166145
  | 2 => 60847851417196989890101269103105
  | 3 => 40882043764962816400613091574528
  | 4 => 81209180907352710178968000791553
  | 5 => 79229371440084238100070400260
  | 6 => 60926456973469276172402431295490
  | 7 => 40882354454212912022121737355265
  | 8 => 288230376151711744
  | 9 => 61164764072013452172200698380803
  | 10 => 40723589862563562456601724125184
  | 11 => 81129952735356819106012820931073
  | 12 => 81446865399544083539445556707332
  | 13 => 40644978252198853988098762736386
  | _ => 0

def C014_digit (i j : Fin 14) : ℕ := packedDigit 3 (C014_lowColumnCode j) i.val

private theorem C014_bound_00 : ∀ j : Fin 14, C014_digit 0 j < 5 := by decide +kernel

private theorem C014_bound_01 : ∀ j : Fin 14, C014_digit 1 j < 5 := by decide +kernel

private theorem C014_bound_02 : ∀ j : Fin 14, C014_digit 2 j < 5 := by decide +kernel

private theorem C014_bound_03 : ∀ j : Fin 14, C014_digit 3 j < 5 := by decide +kernel

private theorem C014_bound_04 : ∀ j : Fin 14, C014_digit 4 j < 5 := by decide +kernel

private theorem C014_bound_05 : ∀ j : Fin 14, C014_digit 5 j < 5 := by decide +kernel

private theorem C014_bound_06 : ∀ j : Fin 14, C014_digit 6 j < 5 := by decide +kernel

private theorem C014_bound_07 : ∀ j : Fin 14, C014_digit 7 j < 5 := by decide +kernel

private theorem C014_bound_08 : ∀ j : Fin 14, C014_digit 8 j < 5 := by decide +kernel

private theorem C014_bound_09 : ∀ j : Fin 14, C014_digit 9 j < 5 := by decide +kernel

private theorem C014_bound_10 : ∀ j : Fin 14, C014_digit 10 j < 5 := by decide +kernel

private theorem C014_bound_11 : ∀ j : Fin 14, C014_digit 11 j < 5 := by decide +kernel

private theorem C014_bound_12 : ∀ j : Fin 14, C014_digit 12 j < 5 := by decide +kernel

private theorem C014_bound_13 : ∀ j : Fin 14, C014_digit 13 j < 5 := by decide +kernel

theorem C014_bound : ∀ i j : Fin 14, C014_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C014_bound_00 j
  · exact C014_bound_01 j
  · exact C014_bound_02 j
  · exact C014_bound_03 j
  · exact C014_bound_04 j
  · exact C014_bound_05 j
  · exact C014_bound_06 j
  · exact C014_bound_07 j
  · exact C014_bound_08 j
  · exact C014_bound_09 j
  · exact C014_bound_10 j
  · exact C014_bound_11 j
  · exact C014_bound_12 j
  · exact C014_bound_13 j

private theorem C014_row_00 : pack 256 (C014_digit 0)=C014_rowCode 0 := by decide +kernel

private theorem C014_row_01 : pack 256 (C014_digit 1)=C014_rowCode 1 := by decide +kernel

private theorem C014_row_02 : pack 256 (C014_digit 2)=C014_rowCode 2 := by decide +kernel

private theorem C014_row_03 : pack 256 (C014_digit 3)=C014_rowCode 3 := by decide +kernel

private theorem C014_row_04 : pack 256 (C014_digit 4)=C014_rowCode 4 := by decide +kernel

private theorem C014_row_05 : pack 256 (C014_digit 5)=C014_rowCode 5 := by decide +kernel

private theorem C014_row_06 : pack 256 (C014_digit 6)=C014_rowCode 6 := by decide +kernel

private theorem C014_row_07 : pack 256 (C014_digit 7)=C014_rowCode 7 := by decide +kernel

private theorem C014_row_08 : pack 256 (C014_digit 8)=C014_rowCode 8 := by decide +kernel

private theorem C014_row_09 : pack 256 (C014_digit 9)=C014_rowCode 9 := by decide +kernel

private theorem C014_row_10 : pack 256 (C014_digit 10)=C014_rowCode 10 := by decide +kernel

private theorem C014_row_11 : pack 256 (C014_digit 11)=C014_rowCode 11 := by decide +kernel

private theorem C014_row_12 : pack 256 (C014_digit 12)=C014_rowCode 12 := by decide +kernel

private theorem C014_row_13 : pack 256 (C014_digit 13)=C014_rowCode 13 := by decide +kernel

theorem C014_row_binding : ∀ i : Fin 14, pack 256 (C014_digit i)=C014_rowCode i := by
  intro i
  fin_cases i
  · exact C014_row_00
  · exact C014_row_01
  · exact C014_row_02
  · exact C014_row_03
  · exact C014_row_04
  · exact C014_row_05
  · exact C014_row_06
  · exact C014_row_07
  · exact C014_row_08
  · exact C014_row_09
  · exact C014_row_10
  · exact C014_row_11
  · exact C014_row_12
  · exact C014_row_13

private theorem C014_column_00 : reversePack 256 (fun j : Fin 14 => C014_digit j 0)=C014_columnCode 0 := by decide +kernel

private theorem C014_column_01 : reversePack 256 (fun j : Fin 14 => C014_digit j 1)=C014_columnCode 1 := by decide +kernel

private theorem C014_column_02 : reversePack 256 (fun j : Fin 14 => C014_digit j 2)=C014_columnCode 2 := by decide +kernel

private theorem C014_column_03 : reversePack 256 (fun j : Fin 14 => C014_digit j 3)=C014_columnCode 3 := by decide +kernel

private theorem C014_column_04 : reversePack 256 (fun j : Fin 14 => C014_digit j 4)=C014_columnCode 4 := by decide +kernel

private theorem C014_column_05 : reversePack 256 (fun j : Fin 14 => C014_digit j 5)=C014_columnCode 5 := by decide +kernel

private theorem C014_column_06 : reversePack 256 (fun j : Fin 14 => C014_digit j 6)=C014_columnCode 6 := by decide +kernel

private theorem C014_column_07 : reversePack 256 (fun j : Fin 14 => C014_digit j 7)=C014_columnCode 7 := by decide +kernel

private theorem C014_column_08 : reversePack 256 (fun j : Fin 14 => C014_digit j 8)=C014_columnCode 8 := by decide +kernel

private theorem C014_column_09 : reversePack 256 (fun j : Fin 14 => C014_digit j 9)=C014_columnCode 9 := by decide +kernel

private theorem C014_column_10 : reversePack 256 (fun j : Fin 14 => C014_digit j 10)=C014_columnCode 10 := by decide +kernel

private theorem C014_column_11 : reversePack 256 (fun j : Fin 14 => C014_digit j 11)=C014_columnCode 11 := by decide +kernel

private theorem C014_column_12 : reversePack 256 (fun j : Fin 14 => C014_digit j 12)=C014_columnCode 12 := by decide +kernel

private theorem C014_column_13 : reversePack 256 (fun j : Fin 14 => C014_digit j 13)=C014_columnCode 13 := by decide +kernel

theorem C014_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C014_digit j i)=C014_columnCode i := by
  intro i
  fin_cases i
  · exact C014_column_00
  · exact C014_column_01
  · exact C014_column_02
  · exact C014_column_03
  · exact C014_column_04
  · exact C014_column_05
  · exact C014_column_06
  · exact C014_column_07
  · exact C014_column_08
  · exact C014_column_09
  · exact C014_column_10
  · exact C014_column_11
  · exact C014_column_12
  · exact C014_column_13

def C014_data : PackedData 14 5 256 where
  raw := C014_digit
  digit_lt := C014_bound
  rowCode := C014_rowCode
  columnCode := C014_columnCode
  row_binding := C014_row_binding
  column_binding := C014_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches01

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches02
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C015_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1791295557905
  | 1 => 285003819097
  | 2 => 2225405961954
  | 3 => 206597275787
  | 4 => 1128979302596
  | 5 => 1135152992864
  | 6 => 1788065399812
  | 7 => 141101727828
  | 8 => 1661486088204
  | 9 => 13422827169
  | 10 => 577673447586
  | 11 => 724111229473
  | 12 => 851905480396
  | 13 => 2235539404900
  | _ => 0

def C015_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81446862972321642435948027445505
  | 1 => 81210109371771566667312576856834
  | 2 => 20520096518490907690431991185668
  | 3 => 81367637237029674524830641357824
  | 4 => 60847233651454444316522421813761
  | 5 => 317224552974074611188059079170
  | 6 => 40644358082679893796296232928002
  | 7 => 81447479519730240688016287073284
  | 8 => 79228162514408738671856714497
  | 9 => 238612961517279948531030033154
  | 10 => 40644668776633909723953042030852
  | 11 => 81368564473707032164086346612992
  | 12 => 317531620076844718649704973314
  | 13 => 81209177271111928071934120820739
  | _ => 0

def C015_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20442103873478889692622453998083
  | 1 => 20520408421389406996193473528832
  | 2 => 40882663948612199288604876537860
  | 3 => 60927075962378528629926288950016
  | 4 => 81130571705376462641683285344258
  | 5 => 317223348715137699363047079938
  | 6 => 81129640851366233601707763302915
  | 7 => 81288404224700660743804010103296
  | 8 => 81208866596065896875233223180291
  | 9 => 20599944855228484021609444737024
  | 10 => 40882355682009750824142898397185
  | 11 => 20599323462653067035056198124033
  | 12 => 81209798659001729073377444037633
  | 13 => 81446865399544083539445556707332
  | _ => 0

def C015_digit (i j : Fin 14) : ℕ := packedDigit 3 (C015_lowColumnCode j) i.val

private theorem C015_bound_00 : ∀ j : Fin 14, C015_digit 0 j < 5 := by decide +kernel

private theorem C015_bound_01 : ∀ j : Fin 14, C015_digit 1 j < 5 := by decide +kernel

private theorem C015_bound_02 : ∀ j : Fin 14, C015_digit 2 j < 5 := by decide +kernel

private theorem C015_bound_03 : ∀ j : Fin 14, C015_digit 3 j < 5 := by decide +kernel

private theorem C015_bound_04 : ∀ j : Fin 14, C015_digit 4 j < 5 := by decide +kernel

private theorem C015_bound_05 : ∀ j : Fin 14, C015_digit 5 j < 5 := by decide +kernel

private theorem C015_bound_06 : ∀ j : Fin 14, C015_digit 6 j < 5 := by decide +kernel

private theorem C015_bound_07 : ∀ j : Fin 14, C015_digit 7 j < 5 := by decide +kernel

private theorem C015_bound_08 : ∀ j : Fin 14, C015_digit 8 j < 5 := by decide +kernel

private theorem C015_bound_09 : ∀ j : Fin 14, C015_digit 9 j < 5 := by decide +kernel

private theorem C015_bound_10 : ∀ j : Fin 14, C015_digit 10 j < 5 := by decide +kernel

private theorem C015_bound_11 : ∀ j : Fin 14, C015_digit 11 j < 5 := by decide +kernel

private theorem C015_bound_12 : ∀ j : Fin 14, C015_digit 12 j < 5 := by decide +kernel

private theorem C015_bound_13 : ∀ j : Fin 14, C015_digit 13 j < 5 := by decide +kernel

theorem C015_bound : ∀ i j : Fin 14, C015_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C015_bound_00 j
  · exact C015_bound_01 j
  · exact C015_bound_02 j
  · exact C015_bound_03 j
  · exact C015_bound_04 j
  · exact C015_bound_05 j
  · exact C015_bound_06 j
  · exact C015_bound_07 j
  · exact C015_bound_08 j
  · exact C015_bound_09 j
  · exact C015_bound_10 j
  · exact C015_bound_11 j
  · exact C015_bound_12 j
  · exact C015_bound_13 j

private theorem C015_row_00 : pack 256 (C015_digit 0)=C015_rowCode 0 := by decide +kernel

private theorem C015_row_01 : pack 256 (C015_digit 1)=C015_rowCode 1 := by decide +kernel

private theorem C015_row_02 : pack 256 (C015_digit 2)=C015_rowCode 2 := by decide +kernel

private theorem C015_row_03 : pack 256 (C015_digit 3)=C015_rowCode 3 := by decide +kernel

private theorem C015_row_04 : pack 256 (C015_digit 4)=C015_rowCode 4 := by decide +kernel

private theorem C015_row_05 : pack 256 (C015_digit 5)=C015_rowCode 5 := by decide +kernel

private theorem C015_row_06 : pack 256 (C015_digit 6)=C015_rowCode 6 := by decide +kernel

private theorem C015_row_07 : pack 256 (C015_digit 7)=C015_rowCode 7 := by decide +kernel

private theorem C015_row_08 : pack 256 (C015_digit 8)=C015_rowCode 8 := by decide +kernel

private theorem C015_row_09 : pack 256 (C015_digit 9)=C015_rowCode 9 := by decide +kernel

private theorem C015_row_10 : pack 256 (C015_digit 10)=C015_rowCode 10 := by decide +kernel

private theorem C015_row_11 : pack 256 (C015_digit 11)=C015_rowCode 11 := by decide +kernel

private theorem C015_row_12 : pack 256 (C015_digit 12)=C015_rowCode 12 := by decide +kernel

private theorem C015_row_13 : pack 256 (C015_digit 13)=C015_rowCode 13 := by decide +kernel

theorem C015_row_binding : ∀ i : Fin 14, pack 256 (C015_digit i)=C015_rowCode i := by
  intro i
  fin_cases i
  · exact C015_row_00
  · exact C015_row_01
  · exact C015_row_02
  · exact C015_row_03
  · exact C015_row_04
  · exact C015_row_05
  · exact C015_row_06
  · exact C015_row_07
  · exact C015_row_08
  · exact C015_row_09
  · exact C015_row_10
  · exact C015_row_11
  · exact C015_row_12
  · exact C015_row_13

private theorem C015_column_00 : reversePack 256 (fun j : Fin 14 => C015_digit j 0)=C015_columnCode 0 := by decide +kernel

private theorem C015_column_01 : reversePack 256 (fun j : Fin 14 => C015_digit j 1)=C015_columnCode 1 := by decide +kernel

private theorem C015_column_02 : reversePack 256 (fun j : Fin 14 => C015_digit j 2)=C015_columnCode 2 := by decide +kernel

private theorem C015_column_03 : reversePack 256 (fun j : Fin 14 => C015_digit j 3)=C015_columnCode 3 := by decide +kernel

private theorem C015_column_04 : reversePack 256 (fun j : Fin 14 => C015_digit j 4)=C015_columnCode 4 := by decide +kernel

private theorem C015_column_05 : reversePack 256 (fun j : Fin 14 => C015_digit j 5)=C015_columnCode 5 := by decide +kernel

private theorem C015_column_06 : reversePack 256 (fun j : Fin 14 => C015_digit j 6)=C015_columnCode 6 := by decide +kernel

private theorem C015_column_07 : reversePack 256 (fun j : Fin 14 => C015_digit j 7)=C015_columnCode 7 := by decide +kernel

private theorem C015_column_08 : reversePack 256 (fun j : Fin 14 => C015_digit j 8)=C015_columnCode 8 := by decide +kernel

private theorem C015_column_09 : reversePack 256 (fun j : Fin 14 => C015_digit j 9)=C015_columnCode 9 := by decide +kernel

private theorem C015_column_10 : reversePack 256 (fun j : Fin 14 => C015_digit j 10)=C015_columnCode 10 := by decide +kernel

private theorem C015_column_11 : reversePack 256 (fun j : Fin 14 => C015_digit j 11)=C015_columnCode 11 := by decide +kernel

private theorem C015_column_12 : reversePack 256 (fun j : Fin 14 => C015_digit j 12)=C015_columnCode 12 := by decide +kernel

private theorem C015_column_13 : reversePack 256 (fun j : Fin 14 => C015_digit j 13)=C015_columnCode 13 := by decide +kernel

theorem C015_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C015_digit j i)=C015_columnCode i := by
  intro i
  fin_cases i
  · exact C015_column_00
  · exact C015_column_01
  · exact C015_column_02
  · exact C015_column_03
  · exact C015_column_04
  · exact C015_column_05
  · exact C015_column_06
  · exact C015_column_07
  · exact C015_column_08
  · exact C015_column_09
  · exact C015_column_10
  · exact C015_column_11
  · exact C015_column_12
  · exact C015_column_13

def C015_data : PackedData 14 5 256 where
  raw := C015_digit
  digit_lt := C015_bound
  rowCode := C015_rowCode
  columnCode := C015_columnCode
  row_binding := C015_row_binding
  column_binding := C015_column_binding

def C016_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1127735935203
  | 1 => 2410072781843
  | 2 => 2340894291730
  | 3 => 233447765644
  | 4 => 98792912011
  | 5 => 2218558589024
  | 6 => 137975963852
  | 7 => 88607631634
  | 8 => 1813701563156
  | 9 => 164421441289
  | 10 => 1670880797699
  | 11 => 28513181778
  | 12 => 218173608530
  | 13 => 106703500938
  | _ => 0

def C016_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40723898133925269757371982414595
  | 1 => 20441484903459246161354264019460
  | 2 => 40644356873790968514239407587331
  | 3 => 60926459405506749266159131099648
  | 4 => 60927078366081515433925416256260
  | 5 => 81288407851477976036540055289857
  | 6 => 20441175423171863071975761183235
  | 7 => 80468529850138088963978626050
  | 8 => 317841105105040191646177690370
  | 9 => 60927696127175483188658346984450
  | 10 => 61085537108961682777624184882178
  | 11 => 81209797464224633096077171490819
  | 12 => 20520094100676162511162929447680
  | 13 => 3626832799080506699547650
  | _ => 0

def C016_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61165069934949662070914108555266
  | 1 => 61005687568002423869299891372804
  | 2 => 40724517113315929650114401927684
  | 3 => 81209489188159223350799280308992
  | 4 => 60927078375507730160934044500224
  | 5 => 317226970825570292602071285764
  | 6 => 81209795041668930010640031941120
  | 7 => 40724518317556276834083667050752
  | 8 => 81289333893378166197262840168963
  | 9 => 20362879337705190146715204911616
  | 10 => 60847231238306724262014837981187
  | 11 => 40723585026804943764773008506880
  | 12 => 40723586231026914854861998719744
  | 13 => 40644669980855665202023767474432
  | _ => 0

def C016_digit (i j : Fin 14) : ℕ := packedDigit 3 (C016_lowColumnCode j) i.val

private theorem C016_bound_00 : ∀ j : Fin 14, C016_digit 0 j < 5 := by decide +kernel

private theorem C016_bound_01 : ∀ j : Fin 14, C016_digit 1 j < 5 := by decide +kernel

private theorem C016_bound_02 : ∀ j : Fin 14, C016_digit 2 j < 5 := by decide +kernel

private theorem C016_bound_03 : ∀ j : Fin 14, C016_digit 3 j < 5 := by decide +kernel

private theorem C016_bound_04 : ∀ j : Fin 14, C016_digit 4 j < 5 := by decide +kernel

private theorem C016_bound_05 : ∀ j : Fin 14, C016_digit 5 j < 5 := by decide +kernel

private theorem C016_bound_06 : ∀ j : Fin 14, C016_digit 6 j < 5 := by decide +kernel

private theorem C016_bound_07 : ∀ j : Fin 14, C016_digit 7 j < 5 := by decide +kernel

private theorem C016_bound_08 : ∀ j : Fin 14, C016_digit 8 j < 5 := by decide +kernel

private theorem C016_bound_09 : ∀ j : Fin 14, C016_digit 9 j < 5 := by decide +kernel

private theorem C016_bound_10 : ∀ j : Fin 14, C016_digit 10 j < 5 := by decide +kernel

private theorem C016_bound_11 : ∀ j : Fin 14, C016_digit 11 j < 5 := by decide +kernel

private theorem C016_bound_12 : ∀ j : Fin 14, C016_digit 12 j < 5 := by decide +kernel

private theorem C016_bound_13 : ∀ j : Fin 14, C016_digit 13 j < 5 := by decide +kernel

theorem C016_bound : ∀ i j : Fin 14, C016_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C016_bound_00 j
  · exact C016_bound_01 j
  · exact C016_bound_02 j
  · exact C016_bound_03 j
  · exact C016_bound_04 j
  · exact C016_bound_05 j
  · exact C016_bound_06 j
  · exact C016_bound_07 j
  · exact C016_bound_08 j
  · exact C016_bound_09 j
  · exact C016_bound_10 j
  · exact C016_bound_11 j
  · exact C016_bound_12 j
  · exact C016_bound_13 j

private theorem C016_row_00 : pack 256 (C016_digit 0)=C016_rowCode 0 := by decide +kernel

private theorem C016_row_01 : pack 256 (C016_digit 1)=C016_rowCode 1 := by decide +kernel

private theorem C016_row_02 : pack 256 (C016_digit 2)=C016_rowCode 2 := by decide +kernel

private theorem C016_row_03 : pack 256 (C016_digit 3)=C016_rowCode 3 := by decide +kernel

private theorem C016_row_04 : pack 256 (C016_digit 4)=C016_rowCode 4 := by decide +kernel

private theorem C016_row_05 : pack 256 (C016_digit 5)=C016_rowCode 5 := by decide +kernel

private theorem C016_row_06 : pack 256 (C016_digit 6)=C016_rowCode 6 := by decide +kernel

private theorem C016_row_07 : pack 256 (C016_digit 7)=C016_rowCode 7 := by decide +kernel

private theorem C016_row_08 : pack 256 (C016_digit 8)=C016_rowCode 8 := by decide +kernel

private theorem C016_row_09 : pack 256 (C016_digit 9)=C016_rowCode 9 := by decide +kernel

private theorem C016_row_10 : pack 256 (C016_digit 10)=C016_rowCode 10 := by decide +kernel

private theorem C016_row_11 : pack 256 (C016_digit 11)=C016_rowCode 11 := by decide +kernel

private theorem C016_row_12 : pack 256 (C016_digit 12)=C016_rowCode 12 := by decide +kernel

private theorem C016_row_13 : pack 256 (C016_digit 13)=C016_rowCode 13 := by decide +kernel

theorem C016_row_binding : ∀ i : Fin 14, pack 256 (C016_digit i)=C016_rowCode i := by
  intro i
  fin_cases i
  · exact C016_row_00
  · exact C016_row_01
  · exact C016_row_02
  · exact C016_row_03
  · exact C016_row_04
  · exact C016_row_05
  · exact C016_row_06
  · exact C016_row_07
  · exact C016_row_08
  · exact C016_row_09
  · exact C016_row_10
  · exact C016_row_11
  · exact C016_row_12
  · exact C016_row_13

private theorem C016_column_00 : reversePack 256 (fun j : Fin 14 => C016_digit j 0)=C016_columnCode 0 := by decide +kernel

private theorem C016_column_01 : reversePack 256 (fun j : Fin 14 => C016_digit j 1)=C016_columnCode 1 := by decide +kernel

private theorem C016_column_02 : reversePack 256 (fun j : Fin 14 => C016_digit j 2)=C016_columnCode 2 := by decide +kernel

private theorem C016_column_03 : reversePack 256 (fun j : Fin 14 => C016_digit j 3)=C016_columnCode 3 := by decide +kernel

private theorem C016_column_04 : reversePack 256 (fun j : Fin 14 => C016_digit j 4)=C016_columnCode 4 := by decide +kernel

private theorem C016_column_05 : reversePack 256 (fun j : Fin 14 => C016_digit j 5)=C016_columnCode 5 := by decide +kernel

private theorem C016_column_06 : reversePack 256 (fun j : Fin 14 => C016_digit j 6)=C016_columnCode 6 := by decide +kernel

private theorem C016_column_07 : reversePack 256 (fun j : Fin 14 => C016_digit j 7)=C016_columnCode 7 := by decide +kernel

private theorem C016_column_08 : reversePack 256 (fun j : Fin 14 => C016_digit j 8)=C016_columnCode 8 := by decide +kernel

private theorem C016_column_09 : reversePack 256 (fun j : Fin 14 => C016_digit j 9)=C016_columnCode 9 := by decide +kernel

private theorem C016_column_10 : reversePack 256 (fun j : Fin 14 => C016_digit j 10)=C016_columnCode 10 := by decide +kernel

private theorem C016_column_11 : reversePack 256 (fun j : Fin 14 => C016_digit j 11)=C016_columnCode 11 := by decide +kernel

private theorem C016_column_12 : reversePack 256 (fun j : Fin 14 => C016_digit j 12)=C016_columnCode 12 := by decide +kernel

private theorem C016_column_13 : reversePack 256 (fun j : Fin 14 => C016_digit j 13)=C016_columnCode 13 := by decide +kernel

theorem C016_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C016_digit j i)=C016_columnCode i := by
  intro i
  fin_cases i
  · exact C016_column_00
  · exact C016_column_01
  · exact C016_column_02
  · exact C016_column_03
  · exact C016_column_04
  · exact C016_column_05
  · exact C016_column_06
  · exact C016_column_07
  · exact C016_column_08
  · exact C016_column_09
  · exact C016_column_10
  · exact C016_column_11
  · exact C016_column_12
  · exact C016_column_13

def C016_data : PackedData 14 5 256 where
  raw := C016_digit
  digit_lt := C016_bound
  rowCode := C016_rowCode
  columnCode := C016_columnCode
  row_binding := C016_row_binding
  column_binding := C016_column_binding

def C017_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2441085601292
  | 1 => 1925544289292
  | 2 => 2364849826018
  | 3 => 2207948744928
  | 4 => 2293917885065
  | 5 => 39250593371
  | 6 => 1666454455825
  | 7 => 1378200650332
  | 8 => 1825420429404
  | 9 => 1812798181571
  | 10 => 1112684136483
  | 11 => 1856017309762
  | 12 => 577992168145
  | 13 => 2293714465540
  | _ => 0

def C017_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81209489188159222507465255027716
  | 1 => 158461160787364104959879807233
  | 2 => 81367632401344914305023196987392
  | 3 => 20361642601943073101674197549571
  | 4 => 60927075948285071758745854411268
  | 5 => 40644358073235017278318786446340
  | 6 => 40644048597669929180464328867842
  | 7 => 620183741688670352417227520
  | 8 => 81368252580327414215315766379268
  | 9 => 20442106296016144909193995026947
  | 10 => 158461160805810287178785358081
  | 11 => 61084914521664510891516236070916
  | 12 => 20283338068163049143420581970947
  | 13 => 81209797464224633938307390374660
  | _ => 0

def C017_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81208870222861801904642516583172
  | 1 => 81208869004491106052407098868739
  | 2 => 40882665157556464521403592540676
  | 3 => 317845950234532814242975907844
  | 4 => 20362257954593167916870066700548
  | 5 => 61085226410303604404462071054336
  | 6 => 20440869555494768448376326455299
  | 7 => 81367633596122153556393773237250
  | 8 => 81367637241789079176167645512195
  | 9 => 60848157270744023793223245955587
  | 10 => 61164146296733866164983521411074
  | 11 => 40565128701776342469041895506691
  | 12 => 20441795597376368036814239498241
  | 13 => 81130877577775923747039851249924
  | _ => 0

def C017_digit (i j : Fin 14) : ℕ := packedDigit 3 (C017_lowColumnCode j) i.val

private theorem C017_bound_00 : ∀ j : Fin 14, C017_digit 0 j < 5 := by decide +kernel

private theorem C017_bound_01 : ∀ j : Fin 14, C017_digit 1 j < 5 := by decide +kernel

private theorem C017_bound_02 : ∀ j : Fin 14, C017_digit 2 j < 5 := by decide +kernel

private theorem C017_bound_03 : ∀ j : Fin 14, C017_digit 3 j < 5 := by decide +kernel

private theorem C017_bound_04 : ∀ j : Fin 14, C017_digit 4 j < 5 := by decide +kernel

private theorem C017_bound_05 : ∀ j : Fin 14, C017_digit 5 j < 5 := by decide +kernel

private theorem C017_bound_06 : ∀ j : Fin 14, C017_digit 6 j < 5 := by decide +kernel

private theorem C017_bound_07 : ∀ j : Fin 14, C017_digit 7 j < 5 := by decide +kernel

private theorem C017_bound_08 : ∀ j : Fin 14, C017_digit 8 j < 5 := by decide +kernel

private theorem C017_bound_09 : ∀ j : Fin 14, C017_digit 9 j < 5 := by decide +kernel

private theorem C017_bound_10 : ∀ j : Fin 14, C017_digit 10 j < 5 := by decide +kernel

private theorem C017_bound_11 : ∀ j : Fin 14, C017_digit 11 j < 5 := by decide +kernel

private theorem C017_bound_12 : ∀ j : Fin 14, C017_digit 12 j < 5 := by decide +kernel

private theorem C017_bound_13 : ∀ j : Fin 14, C017_digit 13 j < 5 := by decide +kernel

theorem C017_bound : ∀ i j : Fin 14, C017_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C017_bound_00 j
  · exact C017_bound_01 j
  · exact C017_bound_02 j
  · exact C017_bound_03 j
  · exact C017_bound_04 j
  · exact C017_bound_05 j
  · exact C017_bound_06 j
  · exact C017_bound_07 j
  · exact C017_bound_08 j
  · exact C017_bound_09 j
  · exact C017_bound_10 j
  · exact C017_bound_11 j
  · exact C017_bound_12 j
  · exact C017_bound_13 j

private theorem C017_row_00 : pack 256 (C017_digit 0)=C017_rowCode 0 := by decide +kernel

private theorem C017_row_01 : pack 256 (C017_digit 1)=C017_rowCode 1 := by decide +kernel

private theorem C017_row_02 : pack 256 (C017_digit 2)=C017_rowCode 2 := by decide +kernel

private theorem C017_row_03 : pack 256 (C017_digit 3)=C017_rowCode 3 := by decide +kernel

private theorem C017_row_04 : pack 256 (C017_digit 4)=C017_rowCode 4 := by decide +kernel

private theorem C017_row_05 : pack 256 (C017_digit 5)=C017_rowCode 5 := by decide +kernel

private theorem C017_row_06 : pack 256 (C017_digit 6)=C017_rowCode 6 := by decide +kernel

private theorem C017_row_07 : pack 256 (C017_digit 7)=C017_rowCode 7 := by decide +kernel

private theorem C017_row_08 : pack 256 (C017_digit 8)=C017_rowCode 8 := by decide +kernel

private theorem C017_row_09 : pack 256 (C017_digit 9)=C017_rowCode 9 := by decide +kernel

private theorem C017_row_10 : pack 256 (C017_digit 10)=C017_rowCode 10 := by decide +kernel

private theorem C017_row_11 : pack 256 (C017_digit 11)=C017_rowCode 11 := by decide +kernel

private theorem C017_row_12 : pack 256 (C017_digit 12)=C017_rowCode 12 := by decide +kernel

private theorem C017_row_13 : pack 256 (C017_digit 13)=C017_rowCode 13 := by decide +kernel

theorem C017_row_binding : ∀ i : Fin 14, pack 256 (C017_digit i)=C017_rowCode i := by
  intro i
  fin_cases i
  · exact C017_row_00
  · exact C017_row_01
  · exact C017_row_02
  · exact C017_row_03
  · exact C017_row_04
  · exact C017_row_05
  · exact C017_row_06
  · exact C017_row_07
  · exact C017_row_08
  · exact C017_row_09
  · exact C017_row_10
  · exact C017_row_11
  · exact C017_row_12
  · exact C017_row_13

private theorem C017_column_00 : reversePack 256 (fun j : Fin 14 => C017_digit j 0)=C017_columnCode 0 := by decide +kernel

private theorem C017_column_01 : reversePack 256 (fun j : Fin 14 => C017_digit j 1)=C017_columnCode 1 := by decide +kernel

private theorem C017_column_02 : reversePack 256 (fun j : Fin 14 => C017_digit j 2)=C017_columnCode 2 := by decide +kernel

private theorem C017_column_03 : reversePack 256 (fun j : Fin 14 => C017_digit j 3)=C017_columnCode 3 := by decide +kernel

private theorem C017_column_04 : reversePack 256 (fun j : Fin 14 => C017_digit j 4)=C017_columnCode 4 := by decide +kernel

private theorem C017_column_05 : reversePack 256 (fun j : Fin 14 => C017_digit j 5)=C017_columnCode 5 := by decide +kernel

private theorem C017_column_06 : reversePack 256 (fun j : Fin 14 => C017_digit j 6)=C017_columnCode 6 := by decide +kernel

private theorem C017_column_07 : reversePack 256 (fun j : Fin 14 => C017_digit j 7)=C017_columnCode 7 := by decide +kernel

private theorem C017_column_08 : reversePack 256 (fun j : Fin 14 => C017_digit j 8)=C017_columnCode 8 := by decide +kernel

private theorem C017_column_09 : reversePack 256 (fun j : Fin 14 => C017_digit j 9)=C017_columnCode 9 := by decide +kernel

private theorem C017_column_10 : reversePack 256 (fun j : Fin 14 => C017_digit j 10)=C017_columnCode 10 := by decide +kernel

private theorem C017_column_11 : reversePack 256 (fun j : Fin 14 => C017_digit j 11)=C017_columnCode 11 := by decide +kernel

private theorem C017_column_12 : reversePack 256 (fun j : Fin 14 => C017_digit j 12)=C017_columnCode 12 := by decide +kernel

private theorem C017_column_13 : reversePack 256 (fun j : Fin 14 => C017_digit j 13)=C017_columnCode 13 := by decide +kernel

theorem C017_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C017_digit j i)=C017_columnCode i := by
  intro i
  fin_cases i
  · exact C017_column_00
  · exact C017_column_01
  · exact C017_column_02
  · exact C017_column_03
  · exact C017_column_04
  · exact C017_column_05
  · exact C017_column_06
  · exact C017_column_07
  · exact C017_column_08
  · exact C017_column_09
  · exact C017_column_10
  · exact C017_column_11
  · exact C017_column_12
  · exact C017_column_13

def C017_data : PackedData 14 5 256 where
  raw := C017_digit
  digit_lt := C017_bound
  rowCode := C017_rowCode
  columnCode := C017_columnCode
  row_binding := C017_row_binding
  column_binding := C017_column_binding

def C018_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1343843254946
  | 1 => 775378765348
  | 2 => 1378707707931
  | 3 => 292079599905
  | 4 => 2442923218706
  | 5 => 233173029650
  | 6 => 313568278562
  | 7 => 30624849995
  | 8 => 25778258944
  | 9 => 18524743316
  | 10 => 1935156319442
  | 11 => 1377143985363
  | 12 => 577992168145
  | 13 => 2293714465540
  | _ => 0

def C018_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81209797468891731967265351074818
  | 1 => 159077722344616746023802569732
  | 2 => 81368254993401202615411957301250
  | 3 => 20362259168241210744705252590337
  | 4 => 60926767676849794495589300371460
  | 5 => 40644980670032262367889041129985
  | 6 => 40644979461069261034736312124163
  | 7 => 311907657830488865373356290
  | 8 => 81368560842188832711591862534147
  | 9 => 20442106296016144905886836457732
  | 10 => 159077717622466434840987435523
  | 11 => 61084914516923914399209748431364
  | 12 => 20283652379394235391950243234563
  | 13 => 81209489173918047567424702775554
  | _ => 0

def C018_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40882352055213989917635425600258
  | 1 => 81446554691478307832459543315201
  | 2 => 61084918138997237047828076823554
  | 3 => 20600560193785123379575324279808
  | 4 => 40724517103945056563788412879620
  | 5 => 40724514686093416491204611343104
  | 6 => 40881736707230776389068380177408
  | 7 => 60926766467997617742079840157696
  | 8 => 2417888533843305675554816
  | 9 => 81288717345914082755559435665408
  | 10 => 40724206410009342982451288409091
  | 11 => 61006616013642566385256489812994
  | 12 => 20441795597376368036814239498241
  | 13 => 81130877577775923747039851249924
  | _ => 0

def C018_digit (i j : Fin 14) : ℕ := packedDigit 3 (C018_lowColumnCode j) i.val

private theorem C018_bound_00 : ∀ j : Fin 14, C018_digit 0 j < 5 := by decide +kernel

private theorem C018_bound_01 : ∀ j : Fin 14, C018_digit 1 j < 5 := by decide +kernel

private theorem C018_bound_02 : ∀ j : Fin 14, C018_digit 2 j < 5 := by decide +kernel

private theorem C018_bound_03 : ∀ j : Fin 14, C018_digit 3 j < 5 := by decide +kernel

private theorem C018_bound_04 : ∀ j : Fin 14, C018_digit 4 j < 5 := by decide +kernel

private theorem C018_bound_05 : ∀ j : Fin 14, C018_digit 5 j < 5 := by decide +kernel

private theorem C018_bound_06 : ∀ j : Fin 14, C018_digit 6 j < 5 := by decide +kernel

private theorem C018_bound_07 : ∀ j : Fin 14, C018_digit 7 j < 5 := by decide +kernel

private theorem C018_bound_08 : ∀ j : Fin 14, C018_digit 8 j < 5 := by decide +kernel

private theorem C018_bound_09 : ∀ j : Fin 14, C018_digit 9 j < 5 := by decide +kernel

private theorem C018_bound_10 : ∀ j : Fin 14, C018_digit 10 j < 5 := by decide +kernel

private theorem C018_bound_11 : ∀ j : Fin 14, C018_digit 11 j < 5 := by decide +kernel

private theorem C018_bound_12 : ∀ j : Fin 14, C018_digit 12 j < 5 := by decide +kernel

private theorem C018_bound_13 : ∀ j : Fin 14, C018_digit 13 j < 5 := by decide +kernel

theorem C018_bound : ∀ i j : Fin 14, C018_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C018_bound_00 j
  · exact C018_bound_01 j
  · exact C018_bound_02 j
  · exact C018_bound_03 j
  · exact C018_bound_04 j
  · exact C018_bound_05 j
  · exact C018_bound_06 j
  · exact C018_bound_07 j
  · exact C018_bound_08 j
  · exact C018_bound_09 j
  · exact C018_bound_10 j
  · exact C018_bound_11 j
  · exact C018_bound_12 j
  · exact C018_bound_13 j

private theorem C018_row_00 : pack 256 (C018_digit 0)=C018_rowCode 0 := by decide +kernel

private theorem C018_row_01 : pack 256 (C018_digit 1)=C018_rowCode 1 := by decide +kernel

private theorem C018_row_02 : pack 256 (C018_digit 2)=C018_rowCode 2 := by decide +kernel

private theorem C018_row_03 : pack 256 (C018_digit 3)=C018_rowCode 3 := by decide +kernel

private theorem C018_row_04 : pack 256 (C018_digit 4)=C018_rowCode 4 := by decide +kernel

private theorem C018_row_05 : pack 256 (C018_digit 5)=C018_rowCode 5 := by decide +kernel

private theorem C018_row_06 : pack 256 (C018_digit 6)=C018_rowCode 6 := by decide +kernel

private theorem C018_row_07 : pack 256 (C018_digit 7)=C018_rowCode 7 := by decide +kernel

private theorem C018_row_08 : pack 256 (C018_digit 8)=C018_rowCode 8 := by decide +kernel

private theorem C018_row_09 : pack 256 (C018_digit 9)=C018_rowCode 9 := by decide +kernel

private theorem C018_row_10 : pack 256 (C018_digit 10)=C018_rowCode 10 := by decide +kernel

private theorem C018_row_11 : pack 256 (C018_digit 11)=C018_rowCode 11 := by decide +kernel

private theorem C018_row_12 : pack 256 (C018_digit 12)=C018_rowCode 12 := by decide +kernel

private theorem C018_row_13 : pack 256 (C018_digit 13)=C018_rowCode 13 := by decide +kernel

theorem C018_row_binding : ∀ i : Fin 14, pack 256 (C018_digit i)=C018_rowCode i := by
  intro i
  fin_cases i
  · exact C018_row_00
  · exact C018_row_01
  · exact C018_row_02
  · exact C018_row_03
  · exact C018_row_04
  · exact C018_row_05
  · exact C018_row_06
  · exact C018_row_07
  · exact C018_row_08
  · exact C018_row_09
  · exact C018_row_10
  · exact C018_row_11
  · exact C018_row_12
  · exact C018_row_13

private theorem C018_column_00 : reversePack 256 (fun j : Fin 14 => C018_digit j 0)=C018_columnCode 0 := by decide +kernel

private theorem C018_column_01 : reversePack 256 (fun j : Fin 14 => C018_digit j 1)=C018_columnCode 1 := by decide +kernel

private theorem C018_column_02 : reversePack 256 (fun j : Fin 14 => C018_digit j 2)=C018_columnCode 2 := by decide +kernel

private theorem C018_column_03 : reversePack 256 (fun j : Fin 14 => C018_digit j 3)=C018_columnCode 3 := by decide +kernel

private theorem C018_column_04 : reversePack 256 (fun j : Fin 14 => C018_digit j 4)=C018_columnCode 4 := by decide +kernel

private theorem C018_column_05 : reversePack 256 (fun j : Fin 14 => C018_digit j 5)=C018_columnCode 5 := by decide +kernel

private theorem C018_column_06 : reversePack 256 (fun j : Fin 14 => C018_digit j 6)=C018_columnCode 6 := by decide +kernel

private theorem C018_column_07 : reversePack 256 (fun j : Fin 14 => C018_digit j 7)=C018_columnCode 7 := by decide +kernel

private theorem C018_column_08 : reversePack 256 (fun j : Fin 14 => C018_digit j 8)=C018_columnCode 8 := by decide +kernel

private theorem C018_column_09 : reversePack 256 (fun j : Fin 14 => C018_digit j 9)=C018_columnCode 9 := by decide +kernel

private theorem C018_column_10 : reversePack 256 (fun j : Fin 14 => C018_digit j 10)=C018_columnCode 10 := by decide +kernel

private theorem C018_column_11 : reversePack 256 (fun j : Fin 14 => C018_digit j 11)=C018_columnCode 11 := by decide +kernel

private theorem C018_column_12 : reversePack 256 (fun j : Fin 14 => C018_digit j 12)=C018_columnCode 12 := by decide +kernel

private theorem C018_column_13 : reversePack 256 (fun j : Fin 14 => C018_digit j 13)=C018_columnCode 13 := by decide +kernel

theorem C018_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C018_digit j i)=C018_columnCode i := by
  intro i
  fin_cases i
  · exact C018_column_00
  · exact C018_column_01
  · exact C018_column_02
  · exact C018_column_03
  · exact C018_column_04
  · exact C018_column_05
  · exact C018_column_06
  · exact C018_column_07
  · exact C018_column_08
  · exact C018_column_09
  · exact C018_column_10
  · exact C018_column_11
  · exact C018_column_12
  · exact C018_column_13

def C018_data : PackedData 14 5 256 where
  raw := C018_digit
  digit_lt := C018_bound
  rowCode := C018_rowCode
  columnCode := C018_columnCode
  row_binding := C018_row_binding
  column_binding := C018_column_binding

def C019_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1204251935900
  | 1 => 2512833098899
  | 2 => 2355258982467
  | 3 => 19797672137
  | 4 => 1135081526435
  | 5 => 2502390989412
  | 6 => 708188087396
  | 7 => 1941332076756
  | 8 => 1856703701212
  | 9 => 1926855271524
  | 10 => 2199080280785
  | 11 => 638104704129
  | 12 => 1258567078690
  | 13 => 855106397960
  | _ => 0

def C019_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 158767037927711903345413391108
  | 1 => 20599324690505318412782711865859
  | 2 => 81447173666238763750644170949122
  | 3 => 60927077161859759674375419200002
  | 4 => 40644359282160836896242201002756
  | 5 => 238308312229039408290115617796
  | 6 => 81446552278348963591422459511040
  | 7 => 40802507340531722116950822945792
  | 8 => 622601593255839813477597187
  | 9 => 60927075962396832105427336692228
  | 10 => 81447170044146562292741912462337
  | 11 => 61006304106003327318620069037060
  | 12 => 81288404243590126677468679111681
  | 13 => 20441180263615955042213554291714
  | _ => 0

def C019_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81367944308984009539054586822914
  | 1 => 61006306538095781474831016657924
  | 2 => 60847538295964833461352605549060
  | 3 => 20362566221213989660419720085504
  | 4 => 61164762853661057538181791219714
  | 5 => 81446861777488846221030874874884
  | 6 => 81446862976988596069351087538689
  | 7 => 81289028039831277534124972311555
  | 8 => 81368251366697603086875350795011
  | 9 => 81446862977043792747135053595651
  | 10 => 20441795602154075596321319813124
  | 11 => 20283030996282212316567761453313
  | 12 => 40882971011103498983068970123778
  | 13 => 80469738776030320834314961921
  | _ => 0

def C019_digit (i j : Fin 14) : ℕ := packedDigit 3 (C019_lowColumnCode j) i.val

private theorem C019_bound_00 : ∀ j : Fin 14, C019_digit 0 j < 5 := by decide +kernel

private theorem C019_bound_01 : ∀ j : Fin 14, C019_digit 1 j < 5 := by decide +kernel

private theorem C019_bound_02 : ∀ j : Fin 14, C019_digit 2 j < 5 := by decide +kernel

private theorem C019_bound_03 : ∀ j : Fin 14, C019_digit 3 j < 5 := by decide +kernel

private theorem C019_bound_04 : ∀ j : Fin 14, C019_digit 4 j < 5 := by decide +kernel

private theorem C019_bound_05 : ∀ j : Fin 14, C019_digit 5 j < 5 := by decide +kernel

private theorem C019_bound_06 : ∀ j : Fin 14, C019_digit 6 j < 5 := by decide +kernel

private theorem C019_bound_07 : ∀ j : Fin 14, C019_digit 7 j < 5 := by decide +kernel

private theorem C019_bound_08 : ∀ j : Fin 14, C019_digit 8 j < 5 := by decide +kernel

private theorem C019_bound_09 : ∀ j : Fin 14, C019_digit 9 j < 5 := by decide +kernel

private theorem C019_bound_10 : ∀ j : Fin 14, C019_digit 10 j < 5 := by decide +kernel

private theorem C019_bound_11 : ∀ j : Fin 14, C019_digit 11 j < 5 := by decide +kernel

private theorem C019_bound_12 : ∀ j : Fin 14, C019_digit 12 j < 5 := by decide +kernel

private theorem C019_bound_13 : ∀ j : Fin 14, C019_digit 13 j < 5 := by decide +kernel

theorem C019_bound : ∀ i j : Fin 14, C019_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C019_bound_00 j
  · exact C019_bound_01 j
  · exact C019_bound_02 j
  · exact C019_bound_03 j
  · exact C019_bound_04 j
  · exact C019_bound_05 j
  · exact C019_bound_06 j
  · exact C019_bound_07 j
  · exact C019_bound_08 j
  · exact C019_bound_09 j
  · exact C019_bound_10 j
  · exact C019_bound_11 j
  · exact C019_bound_12 j
  · exact C019_bound_13 j

private theorem C019_row_00 : pack 256 (C019_digit 0)=C019_rowCode 0 := by decide +kernel

private theorem C019_row_01 : pack 256 (C019_digit 1)=C019_rowCode 1 := by decide +kernel

private theorem C019_row_02 : pack 256 (C019_digit 2)=C019_rowCode 2 := by decide +kernel

private theorem C019_row_03 : pack 256 (C019_digit 3)=C019_rowCode 3 := by decide +kernel

private theorem C019_row_04 : pack 256 (C019_digit 4)=C019_rowCode 4 := by decide +kernel

private theorem C019_row_05 : pack 256 (C019_digit 5)=C019_rowCode 5 := by decide +kernel

private theorem C019_row_06 : pack 256 (C019_digit 6)=C019_rowCode 6 := by decide +kernel

private theorem C019_row_07 : pack 256 (C019_digit 7)=C019_rowCode 7 := by decide +kernel

private theorem C019_row_08 : pack 256 (C019_digit 8)=C019_rowCode 8 := by decide +kernel

private theorem C019_row_09 : pack 256 (C019_digit 9)=C019_rowCode 9 := by decide +kernel

private theorem C019_row_10 : pack 256 (C019_digit 10)=C019_rowCode 10 := by decide +kernel

private theorem C019_row_11 : pack 256 (C019_digit 11)=C019_rowCode 11 := by decide +kernel

private theorem C019_row_12 : pack 256 (C019_digit 12)=C019_rowCode 12 := by decide +kernel

private theorem C019_row_13 : pack 256 (C019_digit 13)=C019_rowCode 13 := by decide +kernel

theorem C019_row_binding : ∀ i : Fin 14, pack 256 (C019_digit i)=C019_rowCode i := by
  intro i
  fin_cases i
  · exact C019_row_00
  · exact C019_row_01
  · exact C019_row_02
  · exact C019_row_03
  · exact C019_row_04
  · exact C019_row_05
  · exact C019_row_06
  · exact C019_row_07
  · exact C019_row_08
  · exact C019_row_09
  · exact C019_row_10
  · exact C019_row_11
  · exact C019_row_12
  · exact C019_row_13

private theorem C019_column_00 : reversePack 256 (fun j : Fin 14 => C019_digit j 0)=C019_columnCode 0 := by decide +kernel

private theorem C019_column_01 : reversePack 256 (fun j : Fin 14 => C019_digit j 1)=C019_columnCode 1 := by decide +kernel

private theorem C019_column_02 : reversePack 256 (fun j : Fin 14 => C019_digit j 2)=C019_columnCode 2 := by decide +kernel

private theorem C019_column_03 : reversePack 256 (fun j : Fin 14 => C019_digit j 3)=C019_columnCode 3 := by decide +kernel

private theorem C019_column_04 : reversePack 256 (fun j : Fin 14 => C019_digit j 4)=C019_columnCode 4 := by decide +kernel

private theorem C019_column_05 : reversePack 256 (fun j : Fin 14 => C019_digit j 5)=C019_columnCode 5 := by decide +kernel

private theorem C019_column_06 : reversePack 256 (fun j : Fin 14 => C019_digit j 6)=C019_columnCode 6 := by decide +kernel

private theorem C019_column_07 : reversePack 256 (fun j : Fin 14 => C019_digit j 7)=C019_columnCode 7 := by decide +kernel

private theorem C019_column_08 : reversePack 256 (fun j : Fin 14 => C019_digit j 8)=C019_columnCode 8 := by decide +kernel

private theorem C019_column_09 : reversePack 256 (fun j : Fin 14 => C019_digit j 9)=C019_columnCode 9 := by decide +kernel

private theorem C019_column_10 : reversePack 256 (fun j : Fin 14 => C019_digit j 10)=C019_columnCode 10 := by decide +kernel

private theorem C019_column_11 : reversePack 256 (fun j : Fin 14 => C019_digit j 11)=C019_columnCode 11 := by decide +kernel

private theorem C019_column_12 : reversePack 256 (fun j : Fin 14 => C019_digit j 12)=C019_columnCode 12 := by decide +kernel

private theorem C019_column_13 : reversePack 256 (fun j : Fin 14 => C019_digit j 13)=C019_columnCode 13 := by decide +kernel

theorem C019_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C019_digit j i)=C019_columnCode i := by
  intro i
  fin_cases i
  · exact C019_column_00
  · exact C019_column_01
  · exact C019_column_02
  · exact C019_column_03
  · exact C019_column_04
  · exact C019_column_05
  · exact C019_column_06
  · exact C019_column_07
  · exact C019_column_08
  · exact C019_column_09
  · exact C019_column_10
  · exact C019_column_11
  · exact C019_column_12
  · exact C019_column_13

def C019_data : PackedData 14 5 256 where
  raw := C019_digit
  digit_lt := C019_bound
  rowCode := C019_rowCode
  columnCode := C019_columnCode
  row_binding := C019_row_binding
  column_binding := C019_column_binding

def C020_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 825918259994
  | 1 => 1937504837777
  | 2 => 759311778914
  | 3 => 77750374993
  | 4 => 560533120067
  | 5 => 284550050460
  | 6 => 2227348440096
  | 7 => 78574340371
  | 8 => 2483900950681
  | 9 => 2209784046113
  | 10 => 2353810653699
  | 11 => 826972881940
  | 12 => 1258567078690
  | 13 => 855106397960
  | _ => 0

def C020_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 159697896586302303485928014082
  | 1 => 20599941242673321872545137558019
  | 2 => 81446551064700920766890086826500
  | 3 => 60927077157211180167800629100545
  | 4 => 40645290155042083711849647571456
  | 5 => 237993977293571702184122516225
  | 6 => 81447483151229995079767922049540
  | 7 => 40803432164042914084633276842500
  | 8 => 930877677472896419744580612
  | 9 => 60926767667441882959299634856705
  | 10 => 81447170044146634067765723595777
  | 11 => 61005687558576065306353337368832
  | 12 => 81289335097599994018796281201668
  | 13 => 20441180268356552936397383729921
  | _ => 0

def C020_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40803742843829974960331334616065
  | 1 => 20441484908200059669781235696643
  | 2 => 40882043779185112808472447025921
  | 3 => 20441176627356797966125530939648
  | 4 => 60847540723279652402605815037953
  | 5 => 81367943095298931075992539694080
  | 6 => 316915067908985372971548999684
  | 7 => 61006927930652536110768254419200
  | 8 => 20520717906380708414789760648196
  | 9 => 20599323472097800001882115080196
  | 10 => 60847230038770512992934941557252
  | 11 => 81288097176394979296296640185345
  | 12 => 40882971011103498983068970123778
  | 13 => 80469738776030320834314961921
  | _ => 0

def C020_digit (i j : Fin 14) : ℕ := packedDigit 3 (C020_lowColumnCode j) i.val

private theorem C020_bound_00 : ∀ j : Fin 14, C020_digit 0 j < 5 := by decide +kernel

private theorem C020_bound_01 : ∀ j : Fin 14, C020_digit 1 j < 5 := by decide +kernel

private theorem C020_bound_02 : ∀ j : Fin 14, C020_digit 2 j < 5 := by decide +kernel

private theorem C020_bound_03 : ∀ j : Fin 14, C020_digit 3 j < 5 := by decide +kernel

private theorem C020_bound_04 : ∀ j : Fin 14, C020_digit 4 j < 5 := by decide +kernel

private theorem C020_bound_05 : ∀ j : Fin 14, C020_digit 5 j < 5 := by decide +kernel

private theorem C020_bound_06 : ∀ j : Fin 14, C020_digit 6 j < 5 := by decide +kernel

private theorem C020_bound_07 : ∀ j : Fin 14, C020_digit 7 j < 5 := by decide +kernel

private theorem C020_bound_08 : ∀ j : Fin 14, C020_digit 8 j < 5 := by decide +kernel

private theorem C020_bound_09 : ∀ j : Fin 14, C020_digit 9 j < 5 := by decide +kernel

private theorem C020_bound_10 : ∀ j : Fin 14, C020_digit 10 j < 5 := by decide +kernel

private theorem C020_bound_11 : ∀ j : Fin 14, C020_digit 11 j < 5 := by decide +kernel

private theorem C020_bound_12 : ∀ j : Fin 14, C020_digit 12 j < 5 := by decide +kernel

private theorem C020_bound_13 : ∀ j : Fin 14, C020_digit 13 j < 5 := by decide +kernel

theorem C020_bound : ∀ i j : Fin 14, C020_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C020_bound_00 j
  · exact C020_bound_01 j
  · exact C020_bound_02 j
  · exact C020_bound_03 j
  · exact C020_bound_04 j
  · exact C020_bound_05 j
  · exact C020_bound_06 j
  · exact C020_bound_07 j
  · exact C020_bound_08 j
  · exact C020_bound_09 j
  · exact C020_bound_10 j
  · exact C020_bound_11 j
  · exact C020_bound_12 j
  · exact C020_bound_13 j

private theorem C020_row_00 : pack 256 (C020_digit 0)=C020_rowCode 0 := by decide +kernel

private theorem C020_row_01 : pack 256 (C020_digit 1)=C020_rowCode 1 := by decide +kernel

private theorem C020_row_02 : pack 256 (C020_digit 2)=C020_rowCode 2 := by decide +kernel

private theorem C020_row_03 : pack 256 (C020_digit 3)=C020_rowCode 3 := by decide +kernel

private theorem C020_row_04 : pack 256 (C020_digit 4)=C020_rowCode 4 := by decide +kernel

private theorem C020_row_05 : pack 256 (C020_digit 5)=C020_rowCode 5 := by decide +kernel

private theorem C020_row_06 : pack 256 (C020_digit 6)=C020_rowCode 6 := by decide +kernel

private theorem C020_row_07 : pack 256 (C020_digit 7)=C020_rowCode 7 := by decide +kernel

private theorem C020_row_08 : pack 256 (C020_digit 8)=C020_rowCode 8 := by decide +kernel

private theorem C020_row_09 : pack 256 (C020_digit 9)=C020_rowCode 9 := by decide +kernel

private theorem C020_row_10 : pack 256 (C020_digit 10)=C020_rowCode 10 := by decide +kernel

private theorem C020_row_11 : pack 256 (C020_digit 11)=C020_rowCode 11 := by decide +kernel

private theorem C020_row_12 : pack 256 (C020_digit 12)=C020_rowCode 12 := by decide +kernel

private theorem C020_row_13 : pack 256 (C020_digit 13)=C020_rowCode 13 := by decide +kernel

theorem C020_row_binding : ∀ i : Fin 14, pack 256 (C020_digit i)=C020_rowCode i := by
  intro i
  fin_cases i
  · exact C020_row_00
  · exact C020_row_01
  · exact C020_row_02
  · exact C020_row_03
  · exact C020_row_04
  · exact C020_row_05
  · exact C020_row_06
  · exact C020_row_07
  · exact C020_row_08
  · exact C020_row_09
  · exact C020_row_10
  · exact C020_row_11
  · exact C020_row_12
  · exact C020_row_13

private theorem C020_column_00 : reversePack 256 (fun j : Fin 14 => C020_digit j 0)=C020_columnCode 0 := by decide +kernel

private theorem C020_column_01 : reversePack 256 (fun j : Fin 14 => C020_digit j 1)=C020_columnCode 1 := by decide +kernel

private theorem C020_column_02 : reversePack 256 (fun j : Fin 14 => C020_digit j 2)=C020_columnCode 2 := by decide +kernel

private theorem C020_column_03 : reversePack 256 (fun j : Fin 14 => C020_digit j 3)=C020_columnCode 3 := by decide +kernel

private theorem C020_column_04 : reversePack 256 (fun j : Fin 14 => C020_digit j 4)=C020_columnCode 4 := by decide +kernel

private theorem C020_column_05 : reversePack 256 (fun j : Fin 14 => C020_digit j 5)=C020_columnCode 5 := by decide +kernel

private theorem C020_column_06 : reversePack 256 (fun j : Fin 14 => C020_digit j 6)=C020_columnCode 6 := by decide +kernel

private theorem C020_column_07 : reversePack 256 (fun j : Fin 14 => C020_digit j 7)=C020_columnCode 7 := by decide +kernel

private theorem C020_column_08 : reversePack 256 (fun j : Fin 14 => C020_digit j 8)=C020_columnCode 8 := by decide +kernel

private theorem C020_column_09 : reversePack 256 (fun j : Fin 14 => C020_digit j 9)=C020_columnCode 9 := by decide +kernel

private theorem C020_column_10 : reversePack 256 (fun j : Fin 14 => C020_digit j 10)=C020_columnCode 10 := by decide +kernel

private theorem C020_column_11 : reversePack 256 (fun j : Fin 14 => C020_digit j 11)=C020_columnCode 11 := by decide +kernel

private theorem C020_column_12 : reversePack 256 (fun j : Fin 14 => C020_digit j 12)=C020_columnCode 12 := by decide +kernel

private theorem C020_column_13 : reversePack 256 (fun j : Fin 14 => C020_digit j 13)=C020_columnCode 13 := by decide +kernel

theorem C020_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C020_digit j i)=C020_columnCode i := by
  intro i
  fin_cases i
  · exact C020_column_00
  · exact C020_column_01
  · exact C020_column_02
  · exact C020_column_03
  · exact C020_column_04
  · exact C020_column_05
  · exact C020_column_06
  · exact C020_column_07
  · exact C020_column_08
  · exact C020_column_09
  · exact C020_column_10
  · exact C020_column_11
  · exact C020_column_12
  · exact C020_column_13

def C020_data : PackedData 14 5 256 where
  raw := C020_digit
  digit_lt := C020_bound
  rowCode := C020_rowCode
  columnCode := C020_columnCode
  row_binding := C020_row_binding
  column_binding := C020_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches02

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches03
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C021_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 42271514
  | 1 => 2212098021459
  | 2 => 2440955430162
  | 3 => 575930442336
  | 4 => 1379006424338
  | 5 => 313935540312
  | 6 => 2295182476578
  | 7 => 1101024035484
  | 8 => 295422132356
  | 9 => 1687408656930
  | 10 => 72494433312
  | 11 => 1256698421328
  | 12 => 1305743771153
  | 13 => 1864207827555
  | _ => 0

def C021_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60926456982988084344804121641730
  | 1 => 81288718564247814753098034971139
  | 2 => 20282719088698530499368086405380
  | 3 => 20520096513768541769408475956225
  | 4 => 317536474669445559713970258176
  | 5 => 81208868999695168481242644480514
  | 6 => 81210104521919564006335195513857
  | 7 => 61084913312738763893024416203268
  | 8 => 61164452159670221024409365512962
  | 9 => 20283342913292542895211610767616
  | 10 => 622611019613558339279062016
  | 11 => 20283028592597673382533728043264
  | 12 => 61085533477517053851574051471360
  | 13 => 61006304120170427326871816635392
  | _ => 0

def C021_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40803742843848205529419595382784
  | 1 => 61005999461456188518260331839492
  | 2 => 40724515890222938815159521772292
  | 3 => 317223353474325045446646628353
  | 4 => 40724515899667815613512449786882
  | 5 => 237993986719785864065282475008
  | 6 => 40882972234177827471831641293060
  | 7 => 81367943081150349586838329491458
  | 8 => 81130257384626469627018782835712
  | 9 => 40881733085194203391585853636611
  | 10 => 316915086835056000375267000576
  | 11 => 158765819483371217483685036546
  | 12 => 20440869574365643524991168283394
  | 13 => 61164452155021785636312579113731
  | _ => 0

def C021_digit (i j : Fin 14) : ℕ := packedDigit 3 (C021_lowColumnCode j) i.val

private theorem C021_bound_00 : ∀ j : Fin 14, C021_digit 0 j < 5 := by decide +kernel

private theorem C021_bound_01 : ∀ j : Fin 14, C021_digit 1 j < 5 := by decide +kernel

private theorem C021_bound_02 : ∀ j : Fin 14, C021_digit 2 j < 5 := by decide +kernel

private theorem C021_bound_03 : ∀ j : Fin 14, C021_digit 3 j < 5 := by decide +kernel

private theorem C021_bound_04 : ∀ j : Fin 14, C021_digit 4 j < 5 := by decide +kernel

private theorem C021_bound_05 : ∀ j : Fin 14, C021_digit 5 j < 5 := by decide +kernel

private theorem C021_bound_06 : ∀ j : Fin 14, C021_digit 6 j < 5 := by decide +kernel

private theorem C021_bound_07 : ∀ j : Fin 14, C021_digit 7 j < 5 := by decide +kernel

private theorem C021_bound_08 : ∀ j : Fin 14, C021_digit 8 j < 5 := by decide +kernel

private theorem C021_bound_09 : ∀ j : Fin 14, C021_digit 9 j < 5 := by decide +kernel

private theorem C021_bound_10 : ∀ j : Fin 14, C021_digit 10 j < 5 := by decide +kernel

private theorem C021_bound_11 : ∀ j : Fin 14, C021_digit 11 j < 5 := by decide +kernel

private theorem C021_bound_12 : ∀ j : Fin 14, C021_digit 12 j < 5 := by decide +kernel

private theorem C021_bound_13 : ∀ j : Fin 14, C021_digit 13 j < 5 := by decide +kernel

theorem C021_bound : ∀ i j : Fin 14, C021_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C021_bound_00 j
  · exact C021_bound_01 j
  · exact C021_bound_02 j
  · exact C021_bound_03 j
  · exact C021_bound_04 j
  · exact C021_bound_05 j
  · exact C021_bound_06 j
  · exact C021_bound_07 j
  · exact C021_bound_08 j
  · exact C021_bound_09 j
  · exact C021_bound_10 j
  · exact C021_bound_11 j
  · exact C021_bound_12 j
  · exact C021_bound_13 j

private theorem C021_row_00 : pack 256 (C021_digit 0)=C021_rowCode 0 := by decide +kernel

private theorem C021_row_01 : pack 256 (C021_digit 1)=C021_rowCode 1 := by decide +kernel

private theorem C021_row_02 : pack 256 (C021_digit 2)=C021_rowCode 2 := by decide +kernel

private theorem C021_row_03 : pack 256 (C021_digit 3)=C021_rowCode 3 := by decide +kernel

private theorem C021_row_04 : pack 256 (C021_digit 4)=C021_rowCode 4 := by decide +kernel

private theorem C021_row_05 : pack 256 (C021_digit 5)=C021_rowCode 5 := by decide +kernel

private theorem C021_row_06 : pack 256 (C021_digit 6)=C021_rowCode 6 := by decide +kernel

private theorem C021_row_07 : pack 256 (C021_digit 7)=C021_rowCode 7 := by decide +kernel

private theorem C021_row_08 : pack 256 (C021_digit 8)=C021_rowCode 8 := by decide +kernel

private theorem C021_row_09 : pack 256 (C021_digit 9)=C021_rowCode 9 := by decide +kernel

private theorem C021_row_10 : pack 256 (C021_digit 10)=C021_rowCode 10 := by decide +kernel

private theorem C021_row_11 : pack 256 (C021_digit 11)=C021_rowCode 11 := by decide +kernel

private theorem C021_row_12 : pack 256 (C021_digit 12)=C021_rowCode 12 := by decide +kernel

private theorem C021_row_13 : pack 256 (C021_digit 13)=C021_rowCode 13 := by decide +kernel

theorem C021_row_binding : ∀ i : Fin 14, pack 256 (C021_digit i)=C021_rowCode i := by
  intro i
  fin_cases i
  · exact C021_row_00
  · exact C021_row_01
  · exact C021_row_02
  · exact C021_row_03
  · exact C021_row_04
  · exact C021_row_05
  · exact C021_row_06
  · exact C021_row_07
  · exact C021_row_08
  · exact C021_row_09
  · exact C021_row_10
  · exact C021_row_11
  · exact C021_row_12
  · exact C021_row_13

private theorem C021_column_00 : reversePack 256 (fun j : Fin 14 => C021_digit j 0)=C021_columnCode 0 := by decide +kernel

private theorem C021_column_01 : reversePack 256 (fun j : Fin 14 => C021_digit j 1)=C021_columnCode 1 := by decide +kernel

private theorem C021_column_02 : reversePack 256 (fun j : Fin 14 => C021_digit j 2)=C021_columnCode 2 := by decide +kernel

private theorem C021_column_03 : reversePack 256 (fun j : Fin 14 => C021_digit j 3)=C021_columnCode 3 := by decide +kernel

private theorem C021_column_04 : reversePack 256 (fun j : Fin 14 => C021_digit j 4)=C021_columnCode 4 := by decide +kernel

private theorem C021_column_05 : reversePack 256 (fun j : Fin 14 => C021_digit j 5)=C021_columnCode 5 := by decide +kernel

private theorem C021_column_06 : reversePack 256 (fun j : Fin 14 => C021_digit j 6)=C021_columnCode 6 := by decide +kernel

private theorem C021_column_07 : reversePack 256 (fun j : Fin 14 => C021_digit j 7)=C021_columnCode 7 := by decide +kernel

private theorem C021_column_08 : reversePack 256 (fun j : Fin 14 => C021_digit j 8)=C021_columnCode 8 := by decide +kernel

private theorem C021_column_09 : reversePack 256 (fun j : Fin 14 => C021_digit j 9)=C021_columnCode 9 := by decide +kernel

private theorem C021_column_10 : reversePack 256 (fun j : Fin 14 => C021_digit j 10)=C021_columnCode 10 := by decide +kernel

private theorem C021_column_11 : reversePack 256 (fun j : Fin 14 => C021_digit j 11)=C021_columnCode 11 := by decide +kernel

private theorem C021_column_12 : reversePack 256 (fun j : Fin 14 => C021_digit j 12)=C021_columnCode 12 := by decide +kernel

private theorem C021_column_13 : reversePack 256 (fun j : Fin 14 => C021_digit j 13)=C021_columnCode 13 := by decide +kernel

theorem C021_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C021_digit j i)=C021_columnCode i := by
  intro i
  fin_cases i
  · exact C021_column_00
  · exact C021_column_01
  · exact C021_column_02
  · exact C021_column_03
  · exact C021_column_04
  · exact C021_column_05
  · exact C021_column_06
  · exact C021_column_07
  · exact C021_column_08
  · exact C021_column_09
  · exact C021_column_10
  · exact C021_column_11
  · exact C021_column_12
  · exact C021_column_13

def C021_data : PackedData 14 5 256 where
  raw := C021_digit
  digit_lt := C021_bound
  rowCode := C021_rowCode
  columnCode := C021_columnCode
  row_binding := C021_row_binding
  column_binding := C021_column_binding

def C022_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2439865477130
  | 1 => 1384094180107
  | 2 => 2477396133588
  | 3 => 2474207740953
  | 4 => 1884690327328
  | 5 => 81674404420
  | 6 => 695919055008
  | 7 => 2431161741858
  | 8 => 233157832737
  | 9 => 1203689784524
  | 10 => 89559016724
  | 11 => 1190262476876
  | 12 => 1936496543457
  | 13 => 1258564977444
  | _ => 0

def C022_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81210109371771566667312576856834
  | 1 => 81446862972321642435948027445505
  | 2 => 81367637237029674524830641357824
  | 3 => 20520096518490907690431991185668
  | 4 => 317224552974074611188059079170
  | 5 => 60847233651454444316522421813761
  | 6 => 81447479519730240688016287073284
  | 7 => 40644358082679893796296232928002
  | 8 => 311907602562036044660736515
  | 9 => 20600563820543991081635198140418
  | 10 => 81368564473707032164086346612992
  | 11 => 40644668776633909723953042030852
  | 12 => 40882042556073962609901882835971
  | 13 => 40803122674310798028415955108356
  | _ => 0

def C022_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40644052214984352150450975539972
  | 1 => 60927696131916296135226203112450
  | 2 => 81289026821479315531551956009988
  | 3 => 20520096509119962265032675296260
  | 4 => 318154226318751276016597140227
  | 5 => 81129949108560985858215818363136
  | 6 => 317531624872853499680403816961
  | 7 => 40881733080453462506997113094916
  | 8 => 20599322267949758878467053781760
  | 9 => 81209797450020497168920217911554
  | 10 => 81289335107044655206230405546240
  | 11 => 81209176066853350316694768320770
  | 12 => 20600254354405405096762065093635
  | 13 => 81447790213684473066618850771458
  | _ => 0

def C022_digit (i j : Fin 14) : ℕ := packedDigit 3 (C022_lowColumnCode j) i.val

private theorem C022_bound_00 : ∀ j : Fin 14, C022_digit 0 j < 5 := by decide +kernel

private theorem C022_bound_01 : ∀ j : Fin 14, C022_digit 1 j < 5 := by decide +kernel

private theorem C022_bound_02 : ∀ j : Fin 14, C022_digit 2 j < 5 := by decide +kernel

private theorem C022_bound_03 : ∀ j : Fin 14, C022_digit 3 j < 5 := by decide +kernel

private theorem C022_bound_04 : ∀ j : Fin 14, C022_digit 4 j < 5 := by decide +kernel

private theorem C022_bound_05 : ∀ j : Fin 14, C022_digit 5 j < 5 := by decide +kernel

private theorem C022_bound_06 : ∀ j : Fin 14, C022_digit 6 j < 5 := by decide +kernel

private theorem C022_bound_07 : ∀ j : Fin 14, C022_digit 7 j < 5 := by decide +kernel

private theorem C022_bound_08 : ∀ j : Fin 14, C022_digit 8 j < 5 := by decide +kernel

private theorem C022_bound_09 : ∀ j : Fin 14, C022_digit 9 j < 5 := by decide +kernel

private theorem C022_bound_10 : ∀ j : Fin 14, C022_digit 10 j < 5 := by decide +kernel

private theorem C022_bound_11 : ∀ j : Fin 14, C022_digit 11 j < 5 := by decide +kernel

private theorem C022_bound_12 : ∀ j : Fin 14, C022_digit 12 j < 5 := by decide +kernel

private theorem C022_bound_13 : ∀ j : Fin 14, C022_digit 13 j < 5 := by decide +kernel

theorem C022_bound : ∀ i j : Fin 14, C022_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C022_bound_00 j
  · exact C022_bound_01 j
  · exact C022_bound_02 j
  · exact C022_bound_03 j
  · exact C022_bound_04 j
  · exact C022_bound_05 j
  · exact C022_bound_06 j
  · exact C022_bound_07 j
  · exact C022_bound_08 j
  · exact C022_bound_09 j
  · exact C022_bound_10 j
  · exact C022_bound_11 j
  · exact C022_bound_12 j
  · exact C022_bound_13 j

private theorem C022_row_00 : pack 256 (C022_digit 0)=C022_rowCode 0 := by decide +kernel

private theorem C022_row_01 : pack 256 (C022_digit 1)=C022_rowCode 1 := by decide +kernel

private theorem C022_row_02 : pack 256 (C022_digit 2)=C022_rowCode 2 := by decide +kernel

private theorem C022_row_03 : pack 256 (C022_digit 3)=C022_rowCode 3 := by decide +kernel

private theorem C022_row_04 : pack 256 (C022_digit 4)=C022_rowCode 4 := by decide +kernel

private theorem C022_row_05 : pack 256 (C022_digit 5)=C022_rowCode 5 := by decide +kernel

private theorem C022_row_06 : pack 256 (C022_digit 6)=C022_rowCode 6 := by decide +kernel

private theorem C022_row_07 : pack 256 (C022_digit 7)=C022_rowCode 7 := by decide +kernel

private theorem C022_row_08 : pack 256 (C022_digit 8)=C022_rowCode 8 := by decide +kernel

private theorem C022_row_09 : pack 256 (C022_digit 9)=C022_rowCode 9 := by decide +kernel

private theorem C022_row_10 : pack 256 (C022_digit 10)=C022_rowCode 10 := by decide +kernel

private theorem C022_row_11 : pack 256 (C022_digit 11)=C022_rowCode 11 := by decide +kernel

private theorem C022_row_12 : pack 256 (C022_digit 12)=C022_rowCode 12 := by decide +kernel

private theorem C022_row_13 : pack 256 (C022_digit 13)=C022_rowCode 13 := by decide +kernel

theorem C022_row_binding : ∀ i : Fin 14, pack 256 (C022_digit i)=C022_rowCode i := by
  intro i
  fin_cases i
  · exact C022_row_00
  · exact C022_row_01
  · exact C022_row_02
  · exact C022_row_03
  · exact C022_row_04
  · exact C022_row_05
  · exact C022_row_06
  · exact C022_row_07
  · exact C022_row_08
  · exact C022_row_09
  · exact C022_row_10
  · exact C022_row_11
  · exact C022_row_12
  · exact C022_row_13

private theorem C022_column_00 : reversePack 256 (fun j : Fin 14 => C022_digit j 0)=C022_columnCode 0 := by decide +kernel

private theorem C022_column_01 : reversePack 256 (fun j : Fin 14 => C022_digit j 1)=C022_columnCode 1 := by decide +kernel

private theorem C022_column_02 : reversePack 256 (fun j : Fin 14 => C022_digit j 2)=C022_columnCode 2 := by decide +kernel

private theorem C022_column_03 : reversePack 256 (fun j : Fin 14 => C022_digit j 3)=C022_columnCode 3 := by decide +kernel

private theorem C022_column_04 : reversePack 256 (fun j : Fin 14 => C022_digit j 4)=C022_columnCode 4 := by decide +kernel

private theorem C022_column_05 : reversePack 256 (fun j : Fin 14 => C022_digit j 5)=C022_columnCode 5 := by decide +kernel

private theorem C022_column_06 : reversePack 256 (fun j : Fin 14 => C022_digit j 6)=C022_columnCode 6 := by decide +kernel

private theorem C022_column_07 : reversePack 256 (fun j : Fin 14 => C022_digit j 7)=C022_columnCode 7 := by decide +kernel

private theorem C022_column_08 : reversePack 256 (fun j : Fin 14 => C022_digit j 8)=C022_columnCode 8 := by decide +kernel

private theorem C022_column_09 : reversePack 256 (fun j : Fin 14 => C022_digit j 9)=C022_columnCode 9 := by decide +kernel

private theorem C022_column_10 : reversePack 256 (fun j : Fin 14 => C022_digit j 10)=C022_columnCode 10 := by decide +kernel

private theorem C022_column_11 : reversePack 256 (fun j : Fin 14 => C022_digit j 11)=C022_columnCode 11 := by decide +kernel

private theorem C022_column_12 : reversePack 256 (fun j : Fin 14 => C022_digit j 12)=C022_columnCode 12 := by decide +kernel

private theorem C022_column_13 : reversePack 256 (fun j : Fin 14 => C022_digit j 13)=C022_columnCode 13 := by decide +kernel

theorem C022_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C022_digit j i)=C022_columnCode i := by
  intro i
  fin_cases i
  · exact C022_column_00
  · exact C022_column_01
  · exact C022_column_02
  · exact C022_column_03
  · exact C022_column_04
  · exact C022_column_05
  · exact C022_column_06
  · exact C022_column_07
  · exact C022_column_08
  · exact C022_column_09
  · exact C022_column_10
  · exact C022_column_11
  · exact C022_column_12
  · exact C022_column_13

def C022_data : PackedData 14 5 256 where
  raw := C022_digit
  digit_lt := C022_bound
  rowCode := C022_rowCode
  columnCode := C022_columnCode
  row_binding := C022_row_binding
  column_binding := C022_column_binding

def C023_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1196352901778
  | 1 => 97180469410
  | 2 => 1169712002186
  | 3 => 176553268804
  | 4 => 1136229363971
  | 5 => 824777164897
  | 6 => 1662627348744
  | 7 => 1126897173202
  | 8 => 1308153872404
  | 9 => 2278686008546
  | 10 => 1238586722532
  | 11 => 35876550308
  | 12 => 1936496543457
  | 13 => 1258564977444
  | _ => 0

def C023_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81210109362382173930508815303170
  | 1 => 81447793859332806705641877996546
  | 2 => 81367945513113892991002275348994
  | 3 => 20521027391372010958182181635073
  | 4 => 317841114531542586106740671489
  | 5 => 60847541932187312658012990144513
  | 6 => 81447171248387125368014036337156
  | 7 => 40644980669995225327503516238593
  | 8 => 620197908716338457180372996
  | 9 => 20600255549201019314966303540225
  | 10 => 81367633605566815305656847892994
  | 11 => 40645285314579473502906928333571
  | 12 => 40881734279989744147015881785601
  | 13 => 40802506131624277470280591474690
  | _ => 0

def C023_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40723895716018433571045073158402
  | 1 => 40882355681972930238031627223296
  | 2 => 40644668771874505918123383718146
  | 3 => 81129951531153294761092773577216
  | 4 => 60848466765161613403809984544770
  | 5 => 20599636593329957552145456694273
  | 6 => 80466102553838515605546795011
  | 7 => 40724205215250622816439622631426
  | 8 => 81288094739635426548164876829442
  | 9 => 40882662739723200541566278107396
  | 10 => 81447484355451894956717835813378
  | 11 => 81447173675646531734695731003392
  | 12 => 20600254354405405096762065093635
  | 13 => 81447790213684473066618850771458
  | _ => 0

def C023_digit (i j : Fin 14) : ℕ := packedDigit 3 (C023_lowColumnCode j) i.val

private theorem C023_bound_00 : ∀ j : Fin 14, C023_digit 0 j < 5 := by decide +kernel

private theorem C023_bound_01 : ∀ j : Fin 14, C023_digit 1 j < 5 := by decide +kernel

private theorem C023_bound_02 : ∀ j : Fin 14, C023_digit 2 j < 5 := by decide +kernel

private theorem C023_bound_03 : ∀ j : Fin 14, C023_digit 3 j < 5 := by decide +kernel

private theorem C023_bound_04 : ∀ j : Fin 14, C023_digit 4 j < 5 := by decide +kernel

private theorem C023_bound_05 : ∀ j : Fin 14, C023_digit 5 j < 5 := by decide +kernel

private theorem C023_bound_06 : ∀ j : Fin 14, C023_digit 6 j < 5 := by decide +kernel

private theorem C023_bound_07 : ∀ j : Fin 14, C023_digit 7 j < 5 := by decide +kernel

private theorem C023_bound_08 : ∀ j : Fin 14, C023_digit 8 j < 5 := by decide +kernel

private theorem C023_bound_09 : ∀ j : Fin 14, C023_digit 9 j < 5 := by decide +kernel

private theorem C023_bound_10 : ∀ j : Fin 14, C023_digit 10 j < 5 := by decide +kernel

private theorem C023_bound_11 : ∀ j : Fin 14, C023_digit 11 j < 5 := by decide +kernel

private theorem C023_bound_12 : ∀ j : Fin 14, C023_digit 12 j < 5 := by decide +kernel

private theorem C023_bound_13 : ∀ j : Fin 14, C023_digit 13 j < 5 := by decide +kernel

theorem C023_bound : ∀ i j : Fin 14, C023_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C023_bound_00 j
  · exact C023_bound_01 j
  · exact C023_bound_02 j
  · exact C023_bound_03 j
  · exact C023_bound_04 j
  · exact C023_bound_05 j
  · exact C023_bound_06 j
  · exact C023_bound_07 j
  · exact C023_bound_08 j
  · exact C023_bound_09 j
  · exact C023_bound_10 j
  · exact C023_bound_11 j
  · exact C023_bound_12 j
  · exact C023_bound_13 j

private theorem C023_row_00 : pack 256 (C023_digit 0)=C023_rowCode 0 := by decide +kernel

private theorem C023_row_01 : pack 256 (C023_digit 1)=C023_rowCode 1 := by decide +kernel

private theorem C023_row_02 : pack 256 (C023_digit 2)=C023_rowCode 2 := by decide +kernel

private theorem C023_row_03 : pack 256 (C023_digit 3)=C023_rowCode 3 := by decide +kernel

private theorem C023_row_04 : pack 256 (C023_digit 4)=C023_rowCode 4 := by decide +kernel

private theorem C023_row_05 : pack 256 (C023_digit 5)=C023_rowCode 5 := by decide +kernel

private theorem C023_row_06 : pack 256 (C023_digit 6)=C023_rowCode 6 := by decide +kernel

private theorem C023_row_07 : pack 256 (C023_digit 7)=C023_rowCode 7 := by decide +kernel

private theorem C023_row_08 : pack 256 (C023_digit 8)=C023_rowCode 8 := by decide +kernel

private theorem C023_row_09 : pack 256 (C023_digit 9)=C023_rowCode 9 := by decide +kernel

private theorem C023_row_10 : pack 256 (C023_digit 10)=C023_rowCode 10 := by decide +kernel

private theorem C023_row_11 : pack 256 (C023_digit 11)=C023_rowCode 11 := by decide +kernel

private theorem C023_row_12 : pack 256 (C023_digit 12)=C023_rowCode 12 := by decide +kernel

private theorem C023_row_13 : pack 256 (C023_digit 13)=C023_rowCode 13 := by decide +kernel

theorem C023_row_binding : ∀ i : Fin 14, pack 256 (C023_digit i)=C023_rowCode i := by
  intro i
  fin_cases i
  · exact C023_row_00
  · exact C023_row_01
  · exact C023_row_02
  · exact C023_row_03
  · exact C023_row_04
  · exact C023_row_05
  · exact C023_row_06
  · exact C023_row_07
  · exact C023_row_08
  · exact C023_row_09
  · exact C023_row_10
  · exact C023_row_11
  · exact C023_row_12
  · exact C023_row_13

private theorem C023_column_00 : reversePack 256 (fun j : Fin 14 => C023_digit j 0)=C023_columnCode 0 := by decide +kernel

private theorem C023_column_01 : reversePack 256 (fun j : Fin 14 => C023_digit j 1)=C023_columnCode 1 := by decide +kernel

private theorem C023_column_02 : reversePack 256 (fun j : Fin 14 => C023_digit j 2)=C023_columnCode 2 := by decide +kernel

private theorem C023_column_03 : reversePack 256 (fun j : Fin 14 => C023_digit j 3)=C023_columnCode 3 := by decide +kernel

private theorem C023_column_04 : reversePack 256 (fun j : Fin 14 => C023_digit j 4)=C023_columnCode 4 := by decide +kernel

private theorem C023_column_05 : reversePack 256 (fun j : Fin 14 => C023_digit j 5)=C023_columnCode 5 := by decide +kernel

private theorem C023_column_06 : reversePack 256 (fun j : Fin 14 => C023_digit j 6)=C023_columnCode 6 := by decide +kernel

private theorem C023_column_07 : reversePack 256 (fun j : Fin 14 => C023_digit j 7)=C023_columnCode 7 := by decide +kernel

private theorem C023_column_08 : reversePack 256 (fun j : Fin 14 => C023_digit j 8)=C023_columnCode 8 := by decide +kernel

private theorem C023_column_09 : reversePack 256 (fun j : Fin 14 => C023_digit j 9)=C023_columnCode 9 := by decide +kernel

private theorem C023_column_10 : reversePack 256 (fun j : Fin 14 => C023_digit j 10)=C023_columnCode 10 := by decide +kernel

private theorem C023_column_11 : reversePack 256 (fun j : Fin 14 => C023_digit j 11)=C023_columnCode 11 := by decide +kernel

private theorem C023_column_12 : reversePack 256 (fun j : Fin 14 => C023_digit j 12)=C023_columnCode 12 := by decide +kernel

private theorem C023_column_13 : reversePack 256 (fun j : Fin 14 => C023_digit j 13)=C023_columnCode 13 := by decide +kernel

theorem C023_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C023_digit j i)=C023_columnCode i := by
  intro i
  fin_cases i
  · exact C023_column_00
  · exact C023_column_01
  · exact C023_column_02
  · exact C023_column_03
  · exact C023_column_04
  · exact C023_column_05
  · exact C023_column_06
  · exact C023_column_07
  · exact C023_column_08
  · exact C023_column_09
  · exact C023_column_10
  · exact C023_column_11
  · exact C023_column_12
  · exact C023_column_13

def C023_data : PackedData 14 5 256 where
  raw := C023_digit
  digit_lt := C023_bound
  rowCode := C023_rowCode
  columnCode := C023_columnCode
  row_binding := C023_row_binding
  column_binding := C023_column_binding

def C024_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1806340032088
  | 1 => 2286586267914
  | 2 => 286714513089
  | 3 => 722781349027
  | 4 => 1882859611426
  | 5 => 627067602980
  | 6 => 769355957000
  | 7 => 1262723056860
  | 8 => 1803920622083
  | 9 => 2225195975874
  | 10 => 1101038657728
  | 11 => 776775663826
  | 12 => 2277983236292
  | 13 => 1378203256065
  | _ => 0

def C024_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599941233228731897202134286848
  | 1 => 618970019859148809833545987
  | 2 => 81368254998123714334971505345537
  | 3 => 40564819216766664958777225315331
  | 4 => 81367325320075190274805553430528
  | 5 => 20520095300120355108963980673795
  | 6 => 81130877568349638647984232137216
  | 7 => 40803432149875670236054147039490
  | 8 => 61006617217827356595757837779714
  | 9 => 81447483160637762499782918538242
  | 10 => 60927386637424560385174865641730
  | 11 => 79847146738116419856902455810
  | 12 => 81209795032187448517461578875138
  | 13 => 40882043779166809334070927950851
  | _ => 0

def C024_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 237997599385413999115609702915
  | 1 => 40645290145615653656479557353732
  | 2 => 20283341704348132419113037399040
  | 3 => 61164762858328083789929819406849
  | 4 => 40882972224751612463335168213763
  | 5 => 81446555919256555775227475329281
  | 6 => 80467330369123776944085730049
  | 7 => 81368253793938635045249503920642
  | 8 => 60847230038770512992930646589955
  | 9 => 40565750080184516169965949353988
  | 10 => 928464492715805924648812546
  | 11 => 40724203987361622636400316908289
  | 12 => 81130566883858586258466393882884
  | 13 => 20283649980450796505674660447234
  | _ => 0

def C024_digit (i j : Fin 14) : ℕ := packedDigit 3 (C024_lowColumnCode j) i.val

private theorem C024_bound_00 : ∀ j : Fin 14, C024_digit 0 j < 5 := by decide +kernel

private theorem C024_bound_01 : ∀ j : Fin 14, C024_digit 1 j < 5 := by decide +kernel

private theorem C024_bound_02 : ∀ j : Fin 14, C024_digit 2 j < 5 := by decide +kernel

private theorem C024_bound_03 : ∀ j : Fin 14, C024_digit 3 j < 5 := by decide +kernel

private theorem C024_bound_04 : ∀ j : Fin 14, C024_digit 4 j < 5 := by decide +kernel

private theorem C024_bound_05 : ∀ j : Fin 14, C024_digit 5 j < 5 := by decide +kernel

private theorem C024_bound_06 : ∀ j : Fin 14, C024_digit 6 j < 5 := by decide +kernel

private theorem C024_bound_07 : ∀ j : Fin 14, C024_digit 7 j < 5 := by decide +kernel

private theorem C024_bound_08 : ∀ j : Fin 14, C024_digit 8 j < 5 := by decide +kernel

private theorem C024_bound_09 : ∀ j : Fin 14, C024_digit 9 j < 5 := by decide +kernel

private theorem C024_bound_10 : ∀ j : Fin 14, C024_digit 10 j < 5 := by decide +kernel

private theorem C024_bound_11 : ∀ j : Fin 14, C024_digit 11 j < 5 := by decide +kernel

private theorem C024_bound_12 : ∀ j : Fin 14, C024_digit 12 j < 5 := by decide +kernel

private theorem C024_bound_13 : ∀ j : Fin 14, C024_digit 13 j < 5 := by decide +kernel

theorem C024_bound : ∀ i j : Fin 14, C024_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C024_bound_00 j
  · exact C024_bound_01 j
  · exact C024_bound_02 j
  · exact C024_bound_03 j
  · exact C024_bound_04 j
  · exact C024_bound_05 j
  · exact C024_bound_06 j
  · exact C024_bound_07 j
  · exact C024_bound_08 j
  · exact C024_bound_09 j
  · exact C024_bound_10 j
  · exact C024_bound_11 j
  · exact C024_bound_12 j
  · exact C024_bound_13 j

private theorem C024_row_00 : pack 256 (C024_digit 0)=C024_rowCode 0 := by decide +kernel

private theorem C024_row_01 : pack 256 (C024_digit 1)=C024_rowCode 1 := by decide +kernel

private theorem C024_row_02 : pack 256 (C024_digit 2)=C024_rowCode 2 := by decide +kernel

private theorem C024_row_03 : pack 256 (C024_digit 3)=C024_rowCode 3 := by decide +kernel

private theorem C024_row_04 : pack 256 (C024_digit 4)=C024_rowCode 4 := by decide +kernel

private theorem C024_row_05 : pack 256 (C024_digit 5)=C024_rowCode 5 := by decide +kernel

private theorem C024_row_06 : pack 256 (C024_digit 6)=C024_rowCode 6 := by decide +kernel

private theorem C024_row_07 : pack 256 (C024_digit 7)=C024_rowCode 7 := by decide +kernel

private theorem C024_row_08 : pack 256 (C024_digit 8)=C024_rowCode 8 := by decide +kernel

private theorem C024_row_09 : pack 256 (C024_digit 9)=C024_rowCode 9 := by decide +kernel

private theorem C024_row_10 : pack 256 (C024_digit 10)=C024_rowCode 10 := by decide +kernel

private theorem C024_row_11 : pack 256 (C024_digit 11)=C024_rowCode 11 := by decide +kernel

private theorem C024_row_12 : pack 256 (C024_digit 12)=C024_rowCode 12 := by decide +kernel

private theorem C024_row_13 : pack 256 (C024_digit 13)=C024_rowCode 13 := by decide +kernel

theorem C024_row_binding : ∀ i : Fin 14, pack 256 (C024_digit i)=C024_rowCode i := by
  intro i
  fin_cases i
  · exact C024_row_00
  · exact C024_row_01
  · exact C024_row_02
  · exact C024_row_03
  · exact C024_row_04
  · exact C024_row_05
  · exact C024_row_06
  · exact C024_row_07
  · exact C024_row_08
  · exact C024_row_09
  · exact C024_row_10
  · exact C024_row_11
  · exact C024_row_12
  · exact C024_row_13

private theorem C024_column_00 : reversePack 256 (fun j : Fin 14 => C024_digit j 0)=C024_columnCode 0 := by decide +kernel

private theorem C024_column_01 : reversePack 256 (fun j : Fin 14 => C024_digit j 1)=C024_columnCode 1 := by decide +kernel

private theorem C024_column_02 : reversePack 256 (fun j : Fin 14 => C024_digit j 2)=C024_columnCode 2 := by decide +kernel

private theorem C024_column_03 : reversePack 256 (fun j : Fin 14 => C024_digit j 3)=C024_columnCode 3 := by decide +kernel

private theorem C024_column_04 : reversePack 256 (fun j : Fin 14 => C024_digit j 4)=C024_columnCode 4 := by decide +kernel

private theorem C024_column_05 : reversePack 256 (fun j : Fin 14 => C024_digit j 5)=C024_columnCode 5 := by decide +kernel

private theorem C024_column_06 : reversePack 256 (fun j : Fin 14 => C024_digit j 6)=C024_columnCode 6 := by decide +kernel

private theorem C024_column_07 : reversePack 256 (fun j : Fin 14 => C024_digit j 7)=C024_columnCode 7 := by decide +kernel

private theorem C024_column_08 : reversePack 256 (fun j : Fin 14 => C024_digit j 8)=C024_columnCode 8 := by decide +kernel

private theorem C024_column_09 : reversePack 256 (fun j : Fin 14 => C024_digit j 9)=C024_columnCode 9 := by decide +kernel

private theorem C024_column_10 : reversePack 256 (fun j : Fin 14 => C024_digit j 10)=C024_columnCode 10 := by decide +kernel

private theorem C024_column_11 : reversePack 256 (fun j : Fin 14 => C024_digit j 11)=C024_columnCode 11 := by decide +kernel

private theorem C024_column_12 : reversePack 256 (fun j : Fin 14 => C024_digit j 12)=C024_columnCode 12 := by decide +kernel

private theorem C024_column_13 : reversePack 256 (fun j : Fin 14 => C024_digit j 13)=C024_columnCode 13 := by decide +kernel

theorem C024_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C024_digit j i)=C024_columnCode i := by
  intro i
  fin_cases i
  · exact C024_column_00
  · exact C024_column_01
  · exact C024_column_02
  · exact C024_column_03
  · exact C024_column_04
  · exact C024_column_05
  · exact C024_column_06
  · exact C024_column_07
  · exact C024_column_08
  · exact C024_column_09
  · exact C024_column_10
  · exact C024_column_11
  · exact C024_column_12
  · exact C024_column_13

def C024_data : PackedData 14 5 256 where
  raw := C024_digit
  digit_lt := C024_bound
  rowCode := C024_rowCode
  columnCode := C024_columnCode
  row_binding := C024_row_binding
  column_binding := C024_column_binding

def C025_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 158947936394
  | 1 => 1943607452377
  | 2 => 1170452121888
  | 3 => 1791153423939
  | 4 => 26901094624
  | 5 => 2483036766817
  | 6 => 2211120166041
  | 7 => 2226140512779
  | 8 => 224437810176
  | 9 => 645797070532
  | 10 => 1333779112978
  | 11 => 586313958976
  | 12 => 2277983236292
  | 13 => 1378203256065
  | _ => 0

def C025_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599324690450049390415009808642
  | 1 => 2417851712135692544115457
  | 2 => 81367632401326396066309664408322
  | 3 => 40565750094388509670758934642948
  | 4 => 81367325338945920950359329604096
  | 5 => 20520717906399083101278005624834
  | 6 => 81130261011440965512399966700034
  | 7 => 40802507340586989731935085068288
  | 8 => 61006617236698375783162709278722
  | 9 => 81446552287756802791937383858432
  | 10 => 60927078366081443657797781815812
  | 11 => 80469743535217953881808962050
  | 12 => 81208870208676111596758927213570
  | 13 => 40882043764944514616139553309440
  | _ => 0

def C025_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40644671175577563939676780364288
  | 1 => 20521023764594624167494927123459
  | 2 => 318155425873409014283622154498
  | 3 => 60847541941632045623756609028611
  | 4 => 317841114605258348120074551296
  | 5 => 20599632966607694825303870342148
  | 6 => 20520715493232988921028845568004
  | 7 => 60926458182413830761472894107652
  | 8 => 2432055777408202215392000
  | 9 => 81130570515339965124819558793473
  | 10 => 40723277959702245714883976037122
  | 11 => 313111824317795590312558593
  | 12 => 81130566883858586258466393882884
  | 13 => 20283649980450796505674660447234
  | _ => 0

def C025_digit (i j : Fin 14) : ℕ := packedDigit 3 (C025_lowColumnCode j) i.val

private theorem C025_bound_00 : ∀ j : Fin 14, C025_digit 0 j < 5 := by decide +kernel

private theorem C025_bound_01 : ∀ j : Fin 14, C025_digit 1 j < 5 := by decide +kernel

private theorem C025_bound_02 : ∀ j : Fin 14, C025_digit 2 j < 5 := by decide +kernel

private theorem C025_bound_03 : ∀ j : Fin 14, C025_digit 3 j < 5 := by decide +kernel

private theorem C025_bound_04 : ∀ j : Fin 14, C025_digit 4 j < 5 := by decide +kernel

private theorem C025_bound_05 : ∀ j : Fin 14, C025_digit 5 j < 5 := by decide +kernel

private theorem C025_bound_06 : ∀ j : Fin 14, C025_digit 6 j < 5 := by decide +kernel

private theorem C025_bound_07 : ∀ j : Fin 14, C025_digit 7 j < 5 := by decide +kernel

private theorem C025_bound_08 : ∀ j : Fin 14, C025_digit 8 j < 5 := by decide +kernel

private theorem C025_bound_09 : ∀ j : Fin 14, C025_digit 9 j < 5 := by decide +kernel

private theorem C025_bound_10 : ∀ j : Fin 14, C025_digit 10 j < 5 := by decide +kernel

private theorem C025_bound_11 : ∀ j : Fin 14, C025_digit 11 j < 5 := by decide +kernel

private theorem C025_bound_12 : ∀ j : Fin 14, C025_digit 12 j < 5 := by decide +kernel

private theorem C025_bound_13 : ∀ j : Fin 14, C025_digit 13 j < 5 := by decide +kernel

theorem C025_bound : ∀ i j : Fin 14, C025_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C025_bound_00 j
  · exact C025_bound_01 j
  · exact C025_bound_02 j
  · exact C025_bound_03 j
  · exact C025_bound_04 j
  · exact C025_bound_05 j
  · exact C025_bound_06 j
  · exact C025_bound_07 j
  · exact C025_bound_08 j
  · exact C025_bound_09 j
  · exact C025_bound_10 j
  · exact C025_bound_11 j
  · exact C025_bound_12 j
  · exact C025_bound_13 j

private theorem C025_row_00 : pack 256 (C025_digit 0)=C025_rowCode 0 := by decide +kernel

private theorem C025_row_01 : pack 256 (C025_digit 1)=C025_rowCode 1 := by decide +kernel

private theorem C025_row_02 : pack 256 (C025_digit 2)=C025_rowCode 2 := by decide +kernel

private theorem C025_row_03 : pack 256 (C025_digit 3)=C025_rowCode 3 := by decide +kernel

private theorem C025_row_04 : pack 256 (C025_digit 4)=C025_rowCode 4 := by decide +kernel

private theorem C025_row_05 : pack 256 (C025_digit 5)=C025_rowCode 5 := by decide +kernel

private theorem C025_row_06 : pack 256 (C025_digit 6)=C025_rowCode 6 := by decide +kernel

private theorem C025_row_07 : pack 256 (C025_digit 7)=C025_rowCode 7 := by decide +kernel

private theorem C025_row_08 : pack 256 (C025_digit 8)=C025_rowCode 8 := by decide +kernel

private theorem C025_row_09 : pack 256 (C025_digit 9)=C025_rowCode 9 := by decide +kernel

private theorem C025_row_10 : pack 256 (C025_digit 10)=C025_rowCode 10 := by decide +kernel

private theorem C025_row_11 : pack 256 (C025_digit 11)=C025_rowCode 11 := by decide +kernel

private theorem C025_row_12 : pack 256 (C025_digit 12)=C025_rowCode 12 := by decide +kernel

private theorem C025_row_13 : pack 256 (C025_digit 13)=C025_rowCode 13 := by decide +kernel

theorem C025_row_binding : ∀ i : Fin 14, pack 256 (C025_digit i)=C025_rowCode i := by
  intro i
  fin_cases i
  · exact C025_row_00
  · exact C025_row_01
  · exact C025_row_02
  · exact C025_row_03
  · exact C025_row_04
  · exact C025_row_05
  · exact C025_row_06
  · exact C025_row_07
  · exact C025_row_08
  · exact C025_row_09
  · exact C025_row_10
  · exact C025_row_11
  · exact C025_row_12
  · exact C025_row_13

private theorem C025_column_00 : reversePack 256 (fun j : Fin 14 => C025_digit j 0)=C025_columnCode 0 := by decide +kernel

private theorem C025_column_01 : reversePack 256 (fun j : Fin 14 => C025_digit j 1)=C025_columnCode 1 := by decide +kernel

private theorem C025_column_02 : reversePack 256 (fun j : Fin 14 => C025_digit j 2)=C025_columnCode 2 := by decide +kernel

private theorem C025_column_03 : reversePack 256 (fun j : Fin 14 => C025_digit j 3)=C025_columnCode 3 := by decide +kernel

private theorem C025_column_04 : reversePack 256 (fun j : Fin 14 => C025_digit j 4)=C025_columnCode 4 := by decide +kernel

private theorem C025_column_05 : reversePack 256 (fun j : Fin 14 => C025_digit j 5)=C025_columnCode 5 := by decide +kernel

private theorem C025_column_06 : reversePack 256 (fun j : Fin 14 => C025_digit j 6)=C025_columnCode 6 := by decide +kernel

private theorem C025_column_07 : reversePack 256 (fun j : Fin 14 => C025_digit j 7)=C025_columnCode 7 := by decide +kernel

private theorem C025_column_08 : reversePack 256 (fun j : Fin 14 => C025_digit j 8)=C025_columnCode 8 := by decide +kernel

private theorem C025_column_09 : reversePack 256 (fun j : Fin 14 => C025_digit j 9)=C025_columnCode 9 := by decide +kernel

private theorem C025_column_10 : reversePack 256 (fun j : Fin 14 => C025_digit j 10)=C025_columnCode 10 := by decide +kernel

private theorem C025_column_11 : reversePack 256 (fun j : Fin 14 => C025_digit j 11)=C025_columnCode 11 := by decide +kernel

private theorem C025_column_12 : reversePack 256 (fun j : Fin 14 => C025_digit j 12)=C025_columnCode 12 := by decide +kernel

private theorem C025_column_13 : reversePack 256 (fun j : Fin 14 => C025_digit j 13)=C025_columnCode 13 := by decide +kernel

theorem C025_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C025_digit j i)=C025_columnCode i := by
  intro i
  fin_cases i
  · exact C025_column_00
  · exact C025_column_01
  · exact C025_column_02
  · exact C025_column_03
  · exact C025_column_04
  · exact C025_column_05
  · exact C025_column_06
  · exact C025_column_07
  · exact C025_column_08
  · exact C025_column_09
  · exact C025_column_10
  · exact C025_column_11
  · exact C025_column_12
  · exact C025_column_13

def C025_data : PackedData 14 5 256 where
  raw := C025_digit
  digit_lt := C025_bound
  rowCode := C025_rowCode
  columnCode := C025_columnCode
  row_binding := C025_row_binding
  column_binding := C025_column_binding

def C026_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 227939985562
  | 1 => 569141932036
  | 2 => 655307720353
  | 3 => 2485100492881
  | 4 => 1411191156771
  | 5 => 2415978098840
  | 6 => 1894523410569
  | 7 => 863482558732
  | 8 => 1305670103201
  | 9 => 2336617935619
  | 10 => 2406834279003
  | 11 => 861160441936
  | 12 => 294208443425
  | 13 => 563085678153
  | _ => 0

def C026_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20361641407129228309974994715650
  | 1 => 20599944850579688627026002182147
  | 2 => 20282720316513959598796296028162
  | 3 => 61006924289671300781078686662660
  | 4 => 20361638989314410514568595112706
  | 5 => 60927386637443294796670461804800
  | 6 => 20599941233173391943161725583362
  | 7 => 81209180907279067881923638658050
  | 8 => 40565131114887384644126169563906
  | 9 => 60847233651380729115255706353666
  | 10 => 81288714918580962034226422743556
  | 11 => 20442103868719773836802005402114
  | 12 => 318154226374163850613881896963
  | 13 => 20282723943291202553584346530048
  | _ => 0

def C026_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40803127510013932655414282945280
  | 1 => 81129638428792229017670125748225
  | 2 => 20599944869469083063851908595969
  | 3 => 20441180263560543595728134538244
  | 4 => 61164141475179385370615021306882
  | 5 => 238303471729608338319530328836
  | 6 => 20362261576648188785442951529219
  | 7 => 81210109367104685656656876667905
  | 8 => 20599941237913916657141521842946
  | 9 => 60848467974087360394596599202308
  | 10 => 61085223997174259599379766706948
  | 11 => 158770645797113108756238173185
  | 12 => 20599324676301468742374293373952
  | 13 => 20361950882730994851293738106881
  | _ => 0

def C026_digit (i j : Fin 14) : ℕ := packedDigit 3 (C026_lowColumnCode j) i.val

private theorem C026_bound_00 : ∀ j : Fin 14, C026_digit 0 j < 5 := by decide +kernel

private theorem C026_bound_01 : ∀ j : Fin 14, C026_digit 1 j < 5 := by decide +kernel

private theorem C026_bound_02 : ∀ j : Fin 14, C026_digit 2 j < 5 := by decide +kernel

private theorem C026_bound_03 : ∀ j : Fin 14, C026_digit 3 j < 5 := by decide +kernel

private theorem C026_bound_04 : ∀ j : Fin 14, C026_digit 4 j < 5 := by decide +kernel

private theorem C026_bound_05 : ∀ j : Fin 14, C026_digit 5 j < 5 := by decide +kernel

private theorem C026_bound_06 : ∀ j : Fin 14, C026_digit 6 j < 5 := by decide +kernel

private theorem C026_bound_07 : ∀ j : Fin 14, C026_digit 7 j < 5 := by decide +kernel

private theorem C026_bound_08 : ∀ j : Fin 14, C026_digit 8 j < 5 := by decide +kernel

private theorem C026_bound_09 : ∀ j : Fin 14, C026_digit 9 j < 5 := by decide +kernel

private theorem C026_bound_10 : ∀ j : Fin 14, C026_digit 10 j < 5 := by decide +kernel

private theorem C026_bound_11 : ∀ j : Fin 14, C026_digit 11 j < 5 := by decide +kernel

private theorem C026_bound_12 : ∀ j : Fin 14, C026_digit 12 j < 5 := by decide +kernel

private theorem C026_bound_13 : ∀ j : Fin 14, C026_digit 13 j < 5 := by decide +kernel

theorem C026_bound : ∀ i j : Fin 14, C026_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C026_bound_00 j
  · exact C026_bound_01 j
  · exact C026_bound_02 j
  · exact C026_bound_03 j
  · exact C026_bound_04 j
  · exact C026_bound_05 j
  · exact C026_bound_06 j
  · exact C026_bound_07 j
  · exact C026_bound_08 j
  · exact C026_bound_09 j
  · exact C026_bound_10 j
  · exact C026_bound_11 j
  · exact C026_bound_12 j
  · exact C026_bound_13 j

private theorem C026_row_00 : pack 256 (C026_digit 0)=C026_rowCode 0 := by decide +kernel

private theorem C026_row_01 : pack 256 (C026_digit 1)=C026_rowCode 1 := by decide +kernel

private theorem C026_row_02 : pack 256 (C026_digit 2)=C026_rowCode 2 := by decide +kernel

private theorem C026_row_03 : pack 256 (C026_digit 3)=C026_rowCode 3 := by decide +kernel

private theorem C026_row_04 : pack 256 (C026_digit 4)=C026_rowCode 4 := by decide +kernel

private theorem C026_row_05 : pack 256 (C026_digit 5)=C026_rowCode 5 := by decide +kernel

private theorem C026_row_06 : pack 256 (C026_digit 6)=C026_rowCode 6 := by decide +kernel

private theorem C026_row_07 : pack 256 (C026_digit 7)=C026_rowCode 7 := by decide +kernel

private theorem C026_row_08 : pack 256 (C026_digit 8)=C026_rowCode 8 := by decide +kernel

private theorem C026_row_09 : pack 256 (C026_digit 9)=C026_rowCode 9 := by decide +kernel

private theorem C026_row_10 : pack 256 (C026_digit 10)=C026_rowCode 10 := by decide +kernel

private theorem C026_row_11 : pack 256 (C026_digit 11)=C026_rowCode 11 := by decide +kernel

private theorem C026_row_12 : pack 256 (C026_digit 12)=C026_rowCode 12 := by decide +kernel

private theorem C026_row_13 : pack 256 (C026_digit 13)=C026_rowCode 13 := by decide +kernel

theorem C026_row_binding : ∀ i : Fin 14, pack 256 (C026_digit i)=C026_rowCode i := by
  intro i
  fin_cases i
  · exact C026_row_00
  · exact C026_row_01
  · exact C026_row_02
  · exact C026_row_03
  · exact C026_row_04
  · exact C026_row_05
  · exact C026_row_06
  · exact C026_row_07
  · exact C026_row_08
  · exact C026_row_09
  · exact C026_row_10
  · exact C026_row_11
  · exact C026_row_12
  · exact C026_row_13

private theorem C026_column_00 : reversePack 256 (fun j : Fin 14 => C026_digit j 0)=C026_columnCode 0 := by decide +kernel

private theorem C026_column_01 : reversePack 256 (fun j : Fin 14 => C026_digit j 1)=C026_columnCode 1 := by decide +kernel

private theorem C026_column_02 : reversePack 256 (fun j : Fin 14 => C026_digit j 2)=C026_columnCode 2 := by decide +kernel

private theorem C026_column_03 : reversePack 256 (fun j : Fin 14 => C026_digit j 3)=C026_columnCode 3 := by decide +kernel

private theorem C026_column_04 : reversePack 256 (fun j : Fin 14 => C026_digit j 4)=C026_columnCode 4 := by decide +kernel

private theorem C026_column_05 : reversePack 256 (fun j : Fin 14 => C026_digit j 5)=C026_columnCode 5 := by decide +kernel

private theorem C026_column_06 : reversePack 256 (fun j : Fin 14 => C026_digit j 6)=C026_columnCode 6 := by decide +kernel

private theorem C026_column_07 : reversePack 256 (fun j : Fin 14 => C026_digit j 7)=C026_columnCode 7 := by decide +kernel

private theorem C026_column_08 : reversePack 256 (fun j : Fin 14 => C026_digit j 8)=C026_columnCode 8 := by decide +kernel

private theorem C026_column_09 : reversePack 256 (fun j : Fin 14 => C026_digit j 9)=C026_columnCode 9 := by decide +kernel

private theorem C026_column_10 : reversePack 256 (fun j : Fin 14 => C026_digit j 10)=C026_columnCode 10 := by decide +kernel

private theorem C026_column_11 : reversePack 256 (fun j : Fin 14 => C026_digit j 11)=C026_columnCode 11 := by decide +kernel

private theorem C026_column_12 : reversePack 256 (fun j : Fin 14 => C026_digit j 12)=C026_columnCode 12 := by decide +kernel

private theorem C026_column_13 : reversePack 256 (fun j : Fin 14 => C026_digit j 13)=C026_columnCode 13 := by decide +kernel

theorem C026_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C026_digit j i)=C026_columnCode i := by
  intro i
  fin_cases i
  · exact C026_column_00
  · exact C026_column_01
  · exact C026_column_02
  · exact C026_column_03
  · exact C026_column_04
  · exact C026_column_05
  · exact C026_column_06
  · exact C026_column_07
  · exact C026_column_08
  · exact C026_column_09
  · exact C026_column_10
  · exact C026_column_11
  · exact C026_column_12
  · exact C026_column_13

def C026_data : PackedData 14 5 256 where
  raw := C026_digit
  digit_lt := C026_bound
  rowCode := C026_rowCode
  columnCode := C026_columnCode
  row_binding := C026_row_binding
  column_binding := C026_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches03

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches04
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C027_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 579173459992
  | 1 => 1875343675424
  | 2 => 2434215747672
  | 3 => 1797444707619
  | 4 => 1197832975904
  | 5 => 2286399665307
  | 6 => 618664366362
  | 7 => 1747415348899
  | 8 => 1875879444692
  | 9 => 158048207385
  | 10 => 1326526834834
  | 11 => 1941467906585
  | 12 => 294208443425
  | 13 => 563085678153
  | _ => 0

def C027_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20361949673823765534063005270016
  | 1 => 20600253140794113053659169489923
  | 2 => 20282412021558795128713802481664
  | 3 => 61005999461419222408477966073860
  | 4 => 20362878143020328736416006799618
  | 5 => 60927078361359293070633303343875
  | 6 => 20599324681005388483377859134467
  | 7 => 81210105740271597783932106703107
  | 8 => 40564822853025750815111922189057
  | 9 => 60847541927464874401240453219331
  | 10 => 81288098380635325069588225524227
  | 11 => 20441487326033323647410886607363
  | 12 => 318154226373947112669873111808
  | 13 => 20283340476588330379296681231105
  | _ => 0

def C027_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 237689332746361687577240731649
  | 1 => 316912654835052580631826531075
  | 2 => 237993982016083426137488950020
  | 3 => 61165381828403282602491744682499
  | 4 => 316916291020207350972628009218
  | 5 => 61085534700610116744122936197380
  | 6 => 40803741639644751835813919064321
  | 7 => 61164764072050344813732787585283
  | 8 => 81289023213572587366508119851779
  | 9 => 20520095319009893946851036627456
  | 10 => 40723899347536561525596971205378
  | 11 => 20520095319046643596887259743235
  | 12 => 20599324676301468742374293373952
  | 13 => 20361950882730994851293738106881
  | _ => 0

def C027_digit (i j : Fin 14) : ℕ := packedDigit 3 (C027_lowColumnCode j) i.val

private theorem C027_bound_00 : ∀ j : Fin 14, C027_digit 0 j < 5 := by decide +kernel

private theorem C027_bound_01 : ∀ j : Fin 14, C027_digit 1 j < 5 := by decide +kernel

private theorem C027_bound_02 : ∀ j : Fin 14, C027_digit 2 j < 5 := by decide +kernel

private theorem C027_bound_03 : ∀ j : Fin 14, C027_digit 3 j < 5 := by decide +kernel

private theorem C027_bound_04 : ∀ j : Fin 14, C027_digit 4 j < 5 := by decide +kernel

private theorem C027_bound_05 : ∀ j : Fin 14, C027_digit 5 j < 5 := by decide +kernel

private theorem C027_bound_06 : ∀ j : Fin 14, C027_digit 6 j < 5 := by decide +kernel

private theorem C027_bound_07 : ∀ j : Fin 14, C027_digit 7 j < 5 := by decide +kernel

private theorem C027_bound_08 : ∀ j : Fin 14, C027_digit 8 j < 5 := by decide +kernel

private theorem C027_bound_09 : ∀ j : Fin 14, C027_digit 9 j < 5 := by decide +kernel

private theorem C027_bound_10 : ∀ j : Fin 14, C027_digit 10 j < 5 := by decide +kernel

private theorem C027_bound_11 : ∀ j : Fin 14, C027_digit 11 j < 5 := by decide +kernel

private theorem C027_bound_12 : ∀ j : Fin 14, C027_digit 12 j < 5 := by decide +kernel

private theorem C027_bound_13 : ∀ j : Fin 14, C027_digit 13 j < 5 := by decide +kernel

theorem C027_bound : ∀ i j : Fin 14, C027_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C027_bound_00 j
  · exact C027_bound_01 j
  · exact C027_bound_02 j
  · exact C027_bound_03 j
  · exact C027_bound_04 j
  · exact C027_bound_05 j
  · exact C027_bound_06 j
  · exact C027_bound_07 j
  · exact C027_bound_08 j
  · exact C027_bound_09 j
  · exact C027_bound_10 j
  · exact C027_bound_11 j
  · exact C027_bound_12 j
  · exact C027_bound_13 j

private theorem C027_row_00 : pack 256 (C027_digit 0)=C027_rowCode 0 := by decide +kernel

private theorem C027_row_01 : pack 256 (C027_digit 1)=C027_rowCode 1 := by decide +kernel

private theorem C027_row_02 : pack 256 (C027_digit 2)=C027_rowCode 2 := by decide +kernel

private theorem C027_row_03 : pack 256 (C027_digit 3)=C027_rowCode 3 := by decide +kernel

private theorem C027_row_04 : pack 256 (C027_digit 4)=C027_rowCode 4 := by decide +kernel

private theorem C027_row_05 : pack 256 (C027_digit 5)=C027_rowCode 5 := by decide +kernel

private theorem C027_row_06 : pack 256 (C027_digit 6)=C027_rowCode 6 := by decide +kernel

private theorem C027_row_07 : pack 256 (C027_digit 7)=C027_rowCode 7 := by decide +kernel

private theorem C027_row_08 : pack 256 (C027_digit 8)=C027_rowCode 8 := by decide +kernel

private theorem C027_row_09 : pack 256 (C027_digit 9)=C027_rowCode 9 := by decide +kernel

private theorem C027_row_10 : pack 256 (C027_digit 10)=C027_rowCode 10 := by decide +kernel

private theorem C027_row_11 : pack 256 (C027_digit 11)=C027_rowCode 11 := by decide +kernel

private theorem C027_row_12 : pack 256 (C027_digit 12)=C027_rowCode 12 := by decide +kernel

private theorem C027_row_13 : pack 256 (C027_digit 13)=C027_rowCode 13 := by decide +kernel

theorem C027_row_binding : ∀ i : Fin 14, pack 256 (C027_digit i)=C027_rowCode i := by
  intro i
  fin_cases i
  · exact C027_row_00
  · exact C027_row_01
  · exact C027_row_02
  · exact C027_row_03
  · exact C027_row_04
  · exact C027_row_05
  · exact C027_row_06
  · exact C027_row_07
  · exact C027_row_08
  · exact C027_row_09
  · exact C027_row_10
  · exact C027_row_11
  · exact C027_row_12
  · exact C027_row_13

private theorem C027_column_00 : reversePack 256 (fun j : Fin 14 => C027_digit j 0)=C027_columnCode 0 := by decide +kernel

private theorem C027_column_01 : reversePack 256 (fun j : Fin 14 => C027_digit j 1)=C027_columnCode 1 := by decide +kernel

private theorem C027_column_02 : reversePack 256 (fun j : Fin 14 => C027_digit j 2)=C027_columnCode 2 := by decide +kernel

private theorem C027_column_03 : reversePack 256 (fun j : Fin 14 => C027_digit j 3)=C027_columnCode 3 := by decide +kernel

private theorem C027_column_04 : reversePack 256 (fun j : Fin 14 => C027_digit j 4)=C027_columnCode 4 := by decide +kernel

private theorem C027_column_05 : reversePack 256 (fun j : Fin 14 => C027_digit j 5)=C027_columnCode 5 := by decide +kernel

private theorem C027_column_06 : reversePack 256 (fun j : Fin 14 => C027_digit j 6)=C027_columnCode 6 := by decide +kernel

private theorem C027_column_07 : reversePack 256 (fun j : Fin 14 => C027_digit j 7)=C027_columnCode 7 := by decide +kernel

private theorem C027_column_08 : reversePack 256 (fun j : Fin 14 => C027_digit j 8)=C027_columnCode 8 := by decide +kernel

private theorem C027_column_09 : reversePack 256 (fun j : Fin 14 => C027_digit j 9)=C027_columnCode 9 := by decide +kernel

private theorem C027_column_10 : reversePack 256 (fun j : Fin 14 => C027_digit j 10)=C027_columnCode 10 := by decide +kernel

private theorem C027_column_11 : reversePack 256 (fun j : Fin 14 => C027_digit j 11)=C027_columnCode 11 := by decide +kernel

private theorem C027_column_12 : reversePack 256 (fun j : Fin 14 => C027_digit j 12)=C027_columnCode 12 := by decide +kernel

private theorem C027_column_13 : reversePack 256 (fun j : Fin 14 => C027_digit j 13)=C027_columnCode 13 := by decide +kernel

theorem C027_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C027_digit j i)=C027_columnCode i := by
  intro i
  fin_cases i
  · exact C027_column_00
  · exact C027_column_01
  · exact C027_column_02
  · exact C027_column_03
  · exact C027_column_04
  · exact C027_column_05
  · exact C027_column_06
  · exact C027_column_07
  · exact C027_column_08
  · exact C027_column_09
  · exact C027_column_10
  · exact C027_column_11
  · exact C027_column_12
  · exact C027_column_13

def C027_data : PackedData 14 5 256 where
  raw := C027_digit
  digit_lt := C027_bound
  rowCode := C027_rowCode
  columnCode := C027_columnCode
  row_binding := C027_row_binding
  column_binding := C027_column_binding

def C029_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 653445936739
  | 1 => 622288539680
  | 2 => 219316496010
  | 3 => 1868319564866
  | 4 => 2484941492488
  | 5 => 176669467427
  | 6 => 1395754139
  | 7 => 224601949187
  | 8 => 6391307
  | 9 => 1099578736640
  | 10 => 304306264321
  | 11 => 1738675926676
  | 12 => 218173608530
  | 13 => 106703500938
  | _ => 0

def C029_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40724514681352531770712405442563
  | 1 => 20441484898718289382172769977348
  | 2 => 40644671175540526901507391619073
  | 3 => 60927390264257503014616874287107
  | 4 => 60927386637424847491850150478083
  | 5 => 81288716127562049544215358079747
  | 6 => 20441489734403409608475494449666
  | 7 => 79537647579570313745540448771
  | 8 => 317224571808200875594487956228
  | 9 => 60927079570266449768410899416068
  | 10 => 61085845380304799507191802626816
  | 11 => 81209489173918191686997956952068
  | 12 => 20520408411907779415311674179841
  | 13 => 928464474197000962694971649
  | _ => 0

def C029_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61164454587021933456030475485441
  | 1 => 316912654834908746918744031489
  | 2 => 40644669976059584363398997017344
  | 3 => 40565131119683394547749717345027
  | 4 => 80466107349919352022687089668
  | 5 => 61165380619495982354696507752960
  | 6 => 61085534686424714951397583355904
  | 7 => 60847231247751745461428764672768
  | 8 => 60926460600302075529968880713728
  | 9 => 4398046511106
  | 10 => 20283652384153782466344023950336
  | 11 => 81288717350636449239528626061571
  | 12 => 40723586231026914854861998719744
  | 13 => 40644669980855665202023767474432
  | _ => 0

def C029_digit (i j : Fin 14) : ℕ := packedDigit 3 (C029_lowColumnCode j) i.val

private theorem C029_bound_00 : ∀ j : Fin 14, C029_digit 0 j < 5 := by decide +kernel

private theorem C029_bound_01 : ∀ j : Fin 14, C029_digit 1 j < 5 := by decide +kernel

private theorem C029_bound_02 : ∀ j : Fin 14, C029_digit 2 j < 5 := by decide +kernel

private theorem C029_bound_03 : ∀ j : Fin 14, C029_digit 3 j < 5 := by decide +kernel

private theorem C029_bound_04 : ∀ j : Fin 14, C029_digit 4 j < 5 := by decide +kernel

private theorem C029_bound_05 : ∀ j : Fin 14, C029_digit 5 j < 5 := by decide +kernel

private theorem C029_bound_06 : ∀ j : Fin 14, C029_digit 6 j < 5 := by decide +kernel

private theorem C029_bound_07 : ∀ j : Fin 14, C029_digit 7 j < 5 := by decide +kernel

private theorem C029_bound_08 : ∀ j : Fin 14, C029_digit 8 j < 5 := by decide +kernel

private theorem C029_bound_09 : ∀ j : Fin 14, C029_digit 9 j < 5 := by decide +kernel

private theorem C029_bound_10 : ∀ j : Fin 14, C029_digit 10 j < 5 := by decide +kernel

private theorem C029_bound_11 : ∀ j : Fin 14, C029_digit 11 j < 5 := by decide +kernel

private theorem C029_bound_12 : ∀ j : Fin 14, C029_digit 12 j < 5 := by decide +kernel

private theorem C029_bound_13 : ∀ j : Fin 14, C029_digit 13 j < 5 := by decide +kernel

theorem C029_bound : ∀ i j : Fin 14, C029_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C029_bound_00 j
  · exact C029_bound_01 j
  · exact C029_bound_02 j
  · exact C029_bound_03 j
  · exact C029_bound_04 j
  · exact C029_bound_05 j
  · exact C029_bound_06 j
  · exact C029_bound_07 j
  · exact C029_bound_08 j
  · exact C029_bound_09 j
  · exact C029_bound_10 j
  · exact C029_bound_11 j
  · exact C029_bound_12 j
  · exact C029_bound_13 j

private theorem C029_row_00 : pack 256 (C029_digit 0)=C029_rowCode 0 := by decide +kernel

private theorem C029_row_01 : pack 256 (C029_digit 1)=C029_rowCode 1 := by decide +kernel

private theorem C029_row_02 : pack 256 (C029_digit 2)=C029_rowCode 2 := by decide +kernel

private theorem C029_row_03 : pack 256 (C029_digit 3)=C029_rowCode 3 := by decide +kernel

private theorem C029_row_04 : pack 256 (C029_digit 4)=C029_rowCode 4 := by decide +kernel

private theorem C029_row_05 : pack 256 (C029_digit 5)=C029_rowCode 5 := by decide +kernel

private theorem C029_row_06 : pack 256 (C029_digit 6)=C029_rowCode 6 := by decide +kernel

private theorem C029_row_07 : pack 256 (C029_digit 7)=C029_rowCode 7 := by decide +kernel

private theorem C029_row_08 : pack 256 (C029_digit 8)=C029_rowCode 8 := by decide +kernel

private theorem C029_row_09 : pack 256 (C029_digit 9)=C029_rowCode 9 := by decide +kernel

private theorem C029_row_10 : pack 256 (C029_digit 10)=C029_rowCode 10 := by decide +kernel

private theorem C029_row_11 : pack 256 (C029_digit 11)=C029_rowCode 11 := by decide +kernel

private theorem C029_row_12 : pack 256 (C029_digit 12)=C029_rowCode 12 := by decide +kernel

private theorem C029_row_13 : pack 256 (C029_digit 13)=C029_rowCode 13 := by decide +kernel

theorem C029_row_binding : ∀ i : Fin 14, pack 256 (C029_digit i)=C029_rowCode i := by
  intro i
  fin_cases i
  · exact C029_row_00
  · exact C029_row_01
  · exact C029_row_02
  · exact C029_row_03
  · exact C029_row_04
  · exact C029_row_05
  · exact C029_row_06
  · exact C029_row_07
  · exact C029_row_08
  · exact C029_row_09
  · exact C029_row_10
  · exact C029_row_11
  · exact C029_row_12
  · exact C029_row_13

private theorem C029_column_00 : reversePack 256 (fun j : Fin 14 => C029_digit j 0)=C029_columnCode 0 := by decide +kernel

private theorem C029_column_01 : reversePack 256 (fun j : Fin 14 => C029_digit j 1)=C029_columnCode 1 := by decide +kernel

private theorem C029_column_02 : reversePack 256 (fun j : Fin 14 => C029_digit j 2)=C029_columnCode 2 := by decide +kernel

private theorem C029_column_03 : reversePack 256 (fun j : Fin 14 => C029_digit j 3)=C029_columnCode 3 := by decide +kernel

private theorem C029_column_04 : reversePack 256 (fun j : Fin 14 => C029_digit j 4)=C029_columnCode 4 := by decide +kernel

private theorem C029_column_05 : reversePack 256 (fun j : Fin 14 => C029_digit j 5)=C029_columnCode 5 := by decide +kernel

private theorem C029_column_06 : reversePack 256 (fun j : Fin 14 => C029_digit j 6)=C029_columnCode 6 := by decide +kernel

private theorem C029_column_07 : reversePack 256 (fun j : Fin 14 => C029_digit j 7)=C029_columnCode 7 := by decide +kernel

private theorem C029_column_08 : reversePack 256 (fun j : Fin 14 => C029_digit j 8)=C029_columnCode 8 := by decide +kernel

private theorem C029_column_09 : reversePack 256 (fun j : Fin 14 => C029_digit j 9)=C029_columnCode 9 := by decide +kernel

private theorem C029_column_10 : reversePack 256 (fun j : Fin 14 => C029_digit j 10)=C029_columnCode 10 := by decide +kernel

private theorem C029_column_11 : reversePack 256 (fun j : Fin 14 => C029_digit j 11)=C029_columnCode 11 := by decide +kernel

private theorem C029_column_12 : reversePack 256 (fun j : Fin 14 => C029_digit j 12)=C029_columnCode 12 := by decide +kernel

private theorem C029_column_13 : reversePack 256 (fun j : Fin 14 => C029_digit j 13)=C029_columnCode 13 := by decide +kernel

theorem C029_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C029_digit j i)=C029_columnCode i := by
  intro i
  fin_cases i
  · exact C029_column_00
  · exact C029_column_01
  · exact C029_column_02
  · exact C029_column_03
  · exact C029_column_04
  · exact C029_column_05
  · exact C029_column_06
  · exact C029_column_07
  · exact C029_column_08
  · exact C029_column_09
  · exact C029_column_10
  · exact C029_column_11
  · exact C029_column_12
  · exact C029_column_13

def C029_data : PackedData 14 5 256 where
  raw := C029_digit
  digit_lt := C029_bound
  rowCode := C029_rowCode
  columnCode := C029_columnCode
  row_binding := C029_row_binding
  column_binding := C029_column_binding

def C030_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 842225715274
  | 1 => 312650044707
  | 2 => 26072847952
  | 3 => 236813305377
  | 4 => 1875227186336
  | 5 => 549791826068
  | 6 => 155057390744
  | 7 => 1392777773770
  | 8 => 2358110077091
  | 9 => 2226981511428
  | 10 => 288172132419
  | 11 => 166909330515
  | 12 => 717433733712
  | 13 => 1688510014113
  | _ => 0

def C030_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20283341704403543586326798402306
  | 1 => 81288713709728712941643619238913
  | 2 => 40644358082679822302751626429441
  | 3 => 20362261571888928530747575435780
  | 4 => 40566061992564712859100743008512
  | 5 => 81447792640925504469739581211137
  | 6 => 40566058375231771090740572324100
  | 7 => 238926068563530456282504889092
  | 8 => 61006923085504452346356657423104
  | 9 => 81209798658946388558581877309699
  | 10 => 81447484364915073539522877719296
  | 11 => 81368252580308895973308010529794
  | 12 => 159080130788632105327695758340
  | 13 => 60926456992432672633509189255169
  | _ => 0

def C030_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40644361690549441089436123268097
  | 1 => 61165381823662326108088091018240
  | 2 => 158769441538463579596747112448
  | 3 => 20599325899375869007260404613888
  | 4 => 317534042650706320000538510083
  | 5 => 81288713709710265634602709155841
  | 6 => 238305875414147273457353753088
  | 7 => 40644977052736213800695164437506
  | 8 => 61164760449921466039361450672644
  | 9 => 81130876364127882606950752649220
  | 10 => 60847543150612990141158807110656
  | 11 => 61005997057808542789816375509504
  | 12 => 158767019037957457808141255169
  | 13 => 20599942442172854139626037968899
  | _ => 0

def C030_digit (i j : Fin 14) : ℕ := packedDigit 3 (C030_lowColumnCode j) i.val

private theorem C030_bound_00 : ∀ j : Fin 14, C030_digit 0 j < 5 := by decide +kernel

private theorem C030_bound_01 : ∀ j : Fin 14, C030_digit 1 j < 5 := by decide +kernel

private theorem C030_bound_02 : ∀ j : Fin 14, C030_digit 2 j < 5 := by decide +kernel

private theorem C030_bound_03 : ∀ j : Fin 14, C030_digit 3 j < 5 := by decide +kernel

private theorem C030_bound_04 : ∀ j : Fin 14, C030_digit 4 j < 5 := by decide +kernel

private theorem C030_bound_05 : ∀ j : Fin 14, C030_digit 5 j < 5 := by decide +kernel

private theorem C030_bound_06 : ∀ j : Fin 14, C030_digit 6 j < 5 := by decide +kernel

private theorem C030_bound_07 : ∀ j : Fin 14, C030_digit 7 j < 5 := by decide +kernel

private theorem C030_bound_08 : ∀ j : Fin 14, C030_digit 8 j < 5 := by decide +kernel

private theorem C030_bound_09 : ∀ j : Fin 14, C030_digit 9 j < 5 := by decide +kernel

private theorem C030_bound_10 : ∀ j : Fin 14, C030_digit 10 j < 5 := by decide +kernel

private theorem C030_bound_11 : ∀ j : Fin 14, C030_digit 11 j < 5 := by decide +kernel

private theorem C030_bound_12 : ∀ j : Fin 14, C030_digit 12 j < 5 := by decide +kernel

private theorem C030_bound_13 : ∀ j : Fin 14, C030_digit 13 j < 5 := by decide +kernel

theorem C030_bound : ∀ i j : Fin 14, C030_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C030_bound_00 j
  · exact C030_bound_01 j
  · exact C030_bound_02 j
  · exact C030_bound_03 j
  · exact C030_bound_04 j
  · exact C030_bound_05 j
  · exact C030_bound_06 j
  · exact C030_bound_07 j
  · exact C030_bound_08 j
  · exact C030_bound_09 j
  · exact C030_bound_10 j
  · exact C030_bound_11 j
  · exact C030_bound_12 j
  · exact C030_bound_13 j

private theorem C030_row_00 : pack 256 (C030_digit 0)=C030_rowCode 0 := by decide +kernel

private theorem C030_row_01 : pack 256 (C030_digit 1)=C030_rowCode 1 := by decide +kernel

private theorem C030_row_02 : pack 256 (C030_digit 2)=C030_rowCode 2 := by decide +kernel

private theorem C030_row_03 : pack 256 (C030_digit 3)=C030_rowCode 3 := by decide +kernel

private theorem C030_row_04 : pack 256 (C030_digit 4)=C030_rowCode 4 := by decide +kernel

private theorem C030_row_05 : pack 256 (C030_digit 5)=C030_rowCode 5 := by decide +kernel

private theorem C030_row_06 : pack 256 (C030_digit 6)=C030_rowCode 6 := by decide +kernel

private theorem C030_row_07 : pack 256 (C030_digit 7)=C030_rowCode 7 := by decide +kernel

private theorem C030_row_08 : pack 256 (C030_digit 8)=C030_rowCode 8 := by decide +kernel

private theorem C030_row_09 : pack 256 (C030_digit 9)=C030_rowCode 9 := by decide +kernel

private theorem C030_row_10 : pack 256 (C030_digit 10)=C030_rowCode 10 := by decide +kernel

private theorem C030_row_11 : pack 256 (C030_digit 11)=C030_rowCode 11 := by decide +kernel

private theorem C030_row_12 : pack 256 (C030_digit 12)=C030_rowCode 12 := by decide +kernel

private theorem C030_row_13 : pack 256 (C030_digit 13)=C030_rowCode 13 := by decide +kernel

theorem C030_row_binding : ∀ i : Fin 14, pack 256 (C030_digit i)=C030_rowCode i := by
  intro i
  fin_cases i
  · exact C030_row_00
  · exact C030_row_01
  · exact C030_row_02
  · exact C030_row_03
  · exact C030_row_04
  · exact C030_row_05
  · exact C030_row_06
  · exact C030_row_07
  · exact C030_row_08
  · exact C030_row_09
  · exact C030_row_10
  · exact C030_row_11
  · exact C030_row_12
  · exact C030_row_13

private theorem C030_column_00 : reversePack 256 (fun j : Fin 14 => C030_digit j 0)=C030_columnCode 0 := by decide +kernel

private theorem C030_column_01 : reversePack 256 (fun j : Fin 14 => C030_digit j 1)=C030_columnCode 1 := by decide +kernel

private theorem C030_column_02 : reversePack 256 (fun j : Fin 14 => C030_digit j 2)=C030_columnCode 2 := by decide +kernel

private theorem C030_column_03 : reversePack 256 (fun j : Fin 14 => C030_digit j 3)=C030_columnCode 3 := by decide +kernel

private theorem C030_column_04 : reversePack 256 (fun j : Fin 14 => C030_digit j 4)=C030_columnCode 4 := by decide +kernel

private theorem C030_column_05 : reversePack 256 (fun j : Fin 14 => C030_digit j 5)=C030_columnCode 5 := by decide +kernel

private theorem C030_column_06 : reversePack 256 (fun j : Fin 14 => C030_digit j 6)=C030_columnCode 6 := by decide +kernel

private theorem C030_column_07 : reversePack 256 (fun j : Fin 14 => C030_digit j 7)=C030_columnCode 7 := by decide +kernel

private theorem C030_column_08 : reversePack 256 (fun j : Fin 14 => C030_digit j 8)=C030_columnCode 8 := by decide +kernel

private theorem C030_column_09 : reversePack 256 (fun j : Fin 14 => C030_digit j 9)=C030_columnCode 9 := by decide +kernel

private theorem C030_column_10 : reversePack 256 (fun j : Fin 14 => C030_digit j 10)=C030_columnCode 10 := by decide +kernel

private theorem C030_column_11 : reversePack 256 (fun j : Fin 14 => C030_digit j 11)=C030_columnCode 11 := by decide +kernel

private theorem C030_column_12 : reversePack 256 (fun j : Fin 14 => C030_digit j 12)=C030_columnCode 12 := by decide +kernel

private theorem C030_column_13 : reversePack 256 (fun j : Fin 14 => C030_digit j 13)=C030_columnCode 13 := by decide +kernel

theorem C030_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C030_digit j i)=C030_columnCode i := by
  intro i
  fin_cases i
  · exact C030_column_00
  · exact C030_column_01
  · exact C030_column_02
  · exact C030_column_03
  · exact C030_column_04
  · exact C030_column_05
  · exact C030_column_06
  · exact C030_column_07
  · exact C030_column_08
  · exact C030_column_09
  · exact C030_column_10
  · exact C030_column_11
  · exact C030_column_12
  · exact C030_column_13

def C030_data : PackedData 14 5 256 where
  raw := C030_digit
  digit_lt := C030_bound
  rowCode := C030_rowCode
  columnCode := C030_columnCode
  row_binding := C030_row_binding
  column_binding := C030_column_binding

def C031_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1875349483547
  | 1 => 285918380571
  | 2 => 1237392176866
  | 3 => 837688602785
  | 4 => 714613528274
  | 5 => 1403689476740
  | 6 => 2365992485956
  | 7 => 1237241145571
  | 8 => 844284662786
  | 9 => 825225417315
  | 10 => 1745267767051
  | 11 => 137640810753
  | 12 => 1324096178312
  | 13 => 1403701512291
  | _ => 0

def C031_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60847541936946501700643031483139
  | 1 => 81208867804936519809875113673475
  | 2 => 20442108709145345877264614752256
  | 3 => 81447792636240032035781170364672
  | 4 => 81446864181191977705354136060931
  | 5 => 40564820421007083353703740342276
  | 6 => 159080135510998308917042480130
  | 7 => 20440865938161969952991243010052
  | 8 => 61006925508096976297193839395331
  | 9 => 40644360500531390037374498177540
  | 10 => 60926458182431989559939718709762
  | 11 => 61005688762797893126800151675138
  | 12 => 81367943100058334603654413288451
  | 13 => 40723279163850286837203787186179
  | _ => 0

def C031_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61084913312738835953929890693891
  | 1 => 61084914526313378063313939792896
  | 2 => 40882663953408496297804163973634
  | 3 => 20599941237950810428967303054337
  | 4 => 40724207618898197053546602627585
  | 5 => 81130258603052362160336718201858
  | 6 => 81129950336357680540680905228804
  | 7 => 61165074761245173108333428605442
  | 8 => 40564821629932831473688813634561
  | 9 => 61164452159688595432716890014721
  | 10 => 60927698554471854258868443087107
  | 11 => 20283652384116744865198911783424
  | 12 => 79851987126796098067637601026
  | 13 => 61164455800651528130209505281026
  | _ => 0

def C031_digit (i j : Fin 14) : ℕ := packedDigit 3 (C031_lowColumnCode j) i.val

private theorem C031_bound_00 : ∀ j : Fin 14, C031_digit 0 j < 5 := by decide +kernel

private theorem C031_bound_01 : ∀ j : Fin 14, C031_digit 1 j < 5 := by decide +kernel

private theorem C031_bound_02 : ∀ j : Fin 14, C031_digit 2 j < 5 := by decide +kernel

private theorem C031_bound_03 : ∀ j : Fin 14, C031_digit 3 j < 5 := by decide +kernel

private theorem C031_bound_04 : ∀ j : Fin 14, C031_digit 4 j < 5 := by decide +kernel

private theorem C031_bound_05 : ∀ j : Fin 14, C031_digit 5 j < 5 := by decide +kernel

private theorem C031_bound_06 : ∀ j : Fin 14, C031_digit 6 j < 5 := by decide +kernel

private theorem C031_bound_07 : ∀ j : Fin 14, C031_digit 7 j < 5 := by decide +kernel

private theorem C031_bound_08 : ∀ j : Fin 14, C031_digit 8 j < 5 := by decide +kernel

private theorem C031_bound_09 : ∀ j : Fin 14, C031_digit 9 j < 5 := by decide +kernel

private theorem C031_bound_10 : ∀ j : Fin 14, C031_digit 10 j < 5 := by decide +kernel

private theorem C031_bound_11 : ∀ j : Fin 14, C031_digit 11 j < 5 := by decide +kernel

private theorem C031_bound_12 : ∀ j : Fin 14, C031_digit 12 j < 5 := by decide +kernel

private theorem C031_bound_13 : ∀ j : Fin 14, C031_digit 13 j < 5 := by decide +kernel

theorem C031_bound : ∀ i j : Fin 14, C031_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C031_bound_00 j
  · exact C031_bound_01 j
  · exact C031_bound_02 j
  · exact C031_bound_03 j
  · exact C031_bound_04 j
  · exact C031_bound_05 j
  · exact C031_bound_06 j
  · exact C031_bound_07 j
  · exact C031_bound_08 j
  · exact C031_bound_09 j
  · exact C031_bound_10 j
  · exact C031_bound_11 j
  · exact C031_bound_12 j
  · exact C031_bound_13 j

private theorem C031_row_00 : pack 256 (C031_digit 0)=C031_rowCode 0 := by decide +kernel

private theorem C031_row_01 : pack 256 (C031_digit 1)=C031_rowCode 1 := by decide +kernel

private theorem C031_row_02 : pack 256 (C031_digit 2)=C031_rowCode 2 := by decide +kernel

private theorem C031_row_03 : pack 256 (C031_digit 3)=C031_rowCode 3 := by decide +kernel

private theorem C031_row_04 : pack 256 (C031_digit 4)=C031_rowCode 4 := by decide +kernel

private theorem C031_row_05 : pack 256 (C031_digit 5)=C031_rowCode 5 := by decide +kernel

private theorem C031_row_06 : pack 256 (C031_digit 6)=C031_rowCode 6 := by decide +kernel

private theorem C031_row_07 : pack 256 (C031_digit 7)=C031_rowCode 7 := by decide +kernel

private theorem C031_row_08 : pack 256 (C031_digit 8)=C031_rowCode 8 := by decide +kernel

private theorem C031_row_09 : pack 256 (C031_digit 9)=C031_rowCode 9 := by decide +kernel

private theorem C031_row_10 : pack 256 (C031_digit 10)=C031_rowCode 10 := by decide +kernel

private theorem C031_row_11 : pack 256 (C031_digit 11)=C031_rowCode 11 := by decide +kernel

private theorem C031_row_12 : pack 256 (C031_digit 12)=C031_rowCode 12 := by decide +kernel

private theorem C031_row_13 : pack 256 (C031_digit 13)=C031_rowCode 13 := by decide +kernel

theorem C031_row_binding : ∀ i : Fin 14, pack 256 (C031_digit i)=C031_rowCode i := by
  intro i
  fin_cases i
  · exact C031_row_00
  · exact C031_row_01
  · exact C031_row_02
  · exact C031_row_03
  · exact C031_row_04
  · exact C031_row_05
  · exact C031_row_06
  · exact C031_row_07
  · exact C031_row_08
  · exact C031_row_09
  · exact C031_row_10
  · exact C031_row_11
  · exact C031_row_12
  · exact C031_row_13

private theorem C031_column_00 : reversePack 256 (fun j : Fin 14 => C031_digit j 0)=C031_columnCode 0 := by decide +kernel

private theorem C031_column_01 : reversePack 256 (fun j : Fin 14 => C031_digit j 1)=C031_columnCode 1 := by decide +kernel

private theorem C031_column_02 : reversePack 256 (fun j : Fin 14 => C031_digit j 2)=C031_columnCode 2 := by decide +kernel

private theorem C031_column_03 : reversePack 256 (fun j : Fin 14 => C031_digit j 3)=C031_columnCode 3 := by decide +kernel

private theorem C031_column_04 : reversePack 256 (fun j : Fin 14 => C031_digit j 4)=C031_columnCode 4 := by decide +kernel

private theorem C031_column_05 : reversePack 256 (fun j : Fin 14 => C031_digit j 5)=C031_columnCode 5 := by decide +kernel

private theorem C031_column_06 : reversePack 256 (fun j : Fin 14 => C031_digit j 6)=C031_columnCode 6 := by decide +kernel

private theorem C031_column_07 : reversePack 256 (fun j : Fin 14 => C031_digit j 7)=C031_columnCode 7 := by decide +kernel

private theorem C031_column_08 : reversePack 256 (fun j : Fin 14 => C031_digit j 8)=C031_columnCode 8 := by decide +kernel

private theorem C031_column_09 : reversePack 256 (fun j : Fin 14 => C031_digit j 9)=C031_columnCode 9 := by decide +kernel

private theorem C031_column_10 : reversePack 256 (fun j : Fin 14 => C031_digit j 10)=C031_columnCode 10 := by decide +kernel

private theorem C031_column_11 : reversePack 256 (fun j : Fin 14 => C031_digit j 11)=C031_columnCode 11 := by decide +kernel

private theorem C031_column_12 : reversePack 256 (fun j : Fin 14 => C031_digit j 12)=C031_columnCode 12 := by decide +kernel

private theorem C031_column_13 : reversePack 256 (fun j : Fin 14 => C031_digit j 13)=C031_columnCode 13 := by decide +kernel

theorem C031_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C031_digit j i)=C031_columnCode i := by
  intro i
  fin_cases i
  · exact C031_column_00
  · exact C031_column_01
  · exact C031_column_02
  · exact C031_column_03
  · exact C031_column_04
  · exact C031_column_05
  · exact C031_column_06
  · exact C031_column_07
  · exact C031_column_08
  · exact C031_column_09
  · exact C031_column_10
  · exact C031_column_11
  · exact C031_column_12
  · exact C031_column_13

def C031_data : PackedData 14 5 256 where
  raw := C031_digit
  digit_lt := C031_bound
  rowCode := C031_rowCode
  columnCode := C031_columnCode
  row_binding := C031_row_binding
  column_binding := C031_column_binding

def C032_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 842391165060
  | 1 => 1188688892963
  | 2 => 1808525203546
  | 3 => 293476045922
  | 4 => 138836739200
  | 5 => 1752355644939
  | 6 => 768028587737
  | 7 => 172403732744
  | 8 => 2280780763137
  | 9 => 714376037584
  | 10 => 2405773718683
  | 11 => 1926366377232
  | 12 => 4723679770
  | 13 => 2362701914244
  | _ => 0

def C032_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81288098366431116243710871995140
  | 1 => 238307093784700415663442953216
  | 2 => 40566059579361653980846375370754
  | 3 => 79849559830280070460722119172
  | 4 => 40724207633046922097133663355137
  | 5 => 81368564478429399770648318902786
  | 6 => 237686905394721600531276496899
  | 7 => 317843527678973846188758139651
  | 8 => 81210108162845891726436320150274
  | 9 => 61084918143664551246286813265924
  | 10 => 317531624872854344105350923008
  | 11 => 60847228825140845980773607670274
  | 12 => 40566060783583409742591100584196
  | 13 => 81130571710135577933449873523201
  | _ => 0

def C032_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81130262225089079834883465020417
  | 1 => 61164143883622968670214858866946
  | 2 => 40802818020300048021510523322883
  | 3 => 40882043764981263989107452937216
  | 4 => 621387890017460102755254784
  | 5 => 60926460609728506148297514418435
  | 6 => 20521026187242560973309170746113
  | 7 => 80466116720937401268757070336
  | 8 => 20282409608392483933469456531716
  | 9 => 159387216835991645159241744897
  | 10 => 61085534700591670566301993009924
  | 11 => 159696697160340558447120483331
  | 12 => 40802504913272243973059212476416
  | 13 => 81130257394144844332371514950148
  | _ => 0

def C032_digit (i j : Fin 14) : ℕ := packedDigit 3 (C032_lowColumnCode j) i.val

private theorem C032_bound_00 : ∀ j : Fin 14, C032_digit 0 j < 5 := by decide +kernel

private theorem C032_bound_01 : ∀ j : Fin 14, C032_digit 1 j < 5 := by decide +kernel

private theorem C032_bound_02 : ∀ j : Fin 14, C032_digit 2 j < 5 := by decide +kernel

private theorem C032_bound_03 : ∀ j : Fin 14, C032_digit 3 j < 5 := by decide +kernel

private theorem C032_bound_04 : ∀ j : Fin 14, C032_digit 4 j < 5 := by decide +kernel

private theorem C032_bound_05 : ∀ j : Fin 14, C032_digit 5 j < 5 := by decide +kernel

private theorem C032_bound_06 : ∀ j : Fin 14, C032_digit 6 j < 5 := by decide +kernel

private theorem C032_bound_07 : ∀ j : Fin 14, C032_digit 7 j < 5 := by decide +kernel

private theorem C032_bound_08 : ∀ j : Fin 14, C032_digit 8 j < 5 := by decide +kernel

private theorem C032_bound_09 : ∀ j : Fin 14, C032_digit 9 j < 5 := by decide +kernel

private theorem C032_bound_10 : ∀ j : Fin 14, C032_digit 10 j < 5 := by decide +kernel

private theorem C032_bound_11 : ∀ j : Fin 14, C032_digit 11 j < 5 := by decide +kernel

private theorem C032_bound_12 : ∀ j : Fin 14, C032_digit 12 j < 5 := by decide +kernel

private theorem C032_bound_13 : ∀ j : Fin 14, C032_digit 13 j < 5 := by decide +kernel

theorem C032_bound : ∀ i j : Fin 14, C032_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C032_bound_00 j
  · exact C032_bound_01 j
  · exact C032_bound_02 j
  · exact C032_bound_03 j
  · exact C032_bound_04 j
  · exact C032_bound_05 j
  · exact C032_bound_06 j
  · exact C032_bound_07 j
  · exact C032_bound_08 j
  · exact C032_bound_09 j
  · exact C032_bound_10 j
  · exact C032_bound_11 j
  · exact C032_bound_12 j
  · exact C032_bound_13 j

private theorem C032_row_00 : pack 256 (C032_digit 0)=C032_rowCode 0 := by decide +kernel

private theorem C032_row_01 : pack 256 (C032_digit 1)=C032_rowCode 1 := by decide +kernel

private theorem C032_row_02 : pack 256 (C032_digit 2)=C032_rowCode 2 := by decide +kernel

private theorem C032_row_03 : pack 256 (C032_digit 3)=C032_rowCode 3 := by decide +kernel

private theorem C032_row_04 : pack 256 (C032_digit 4)=C032_rowCode 4 := by decide +kernel

private theorem C032_row_05 : pack 256 (C032_digit 5)=C032_rowCode 5 := by decide +kernel

private theorem C032_row_06 : pack 256 (C032_digit 6)=C032_rowCode 6 := by decide +kernel

private theorem C032_row_07 : pack 256 (C032_digit 7)=C032_rowCode 7 := by decide +kernel

private theorem C032_row_08 : pack 256 (C032_digit 8)=C032_rowCode 8 := by decide +kernel

private theorem C032_row_09 : pack 256 (C032_digit 9)=C032_rowCode 9 := by decide +kernel

private theorem C032_row_10 : pack 256 (C032_digit 10)=C032_rowCode 10 := by decide +kernel

private theorem C032_row_11 : pack 256 (C032_digit 11)=C032_rowCode 11 := by decide +kernel

private theorem C032_row_12 : pack 256 (C032_digit 12)=C032_rowCode 12 := by decide +kernel

private theorem C032_row_13 : pack 256 (C032_digit 13)=C032_rowCode 13 := by decide +kernel

theorem C032_row_binding : ∀ i : Fin 14, pack 256 (C032_digit i)=C032_rowCode i := by
  intro i
  fin_cases i
  · exact C032_row_00
  · exact C032_row_01
  · exact C032_row_02
  · exact C032_row_03
  · exact C032_row_04
  · exact C032_row_05
  · exact C032_row_06
  · exact C032_row_07
  · exact C032_row_08
  · exact C032_row_09
  · exact C032_row_10
  · exact C032_row_11
  · exact C032_row_12
  · exact C032_row_13

private theorem C032_column_00 : reversePack 256 (fun j : Fin 14 => C032_digit j 0)=C032_columnCode 0 := by decide +kernel

private theorem C032_column_01 : reversePack 256 (fun j : Fin 14 => C032_digit j 1)=C032_columnCode 1 := by decide +kernel

private theorem C032_column_02 : reversePack 256 (fun j : Fin 14 => C032_digit j 2)=C032_columnCode 2 := by decide +kernel

private theorem C032_column_03 : reversePack 256 (fun j : Fin 14 => C032_digit j 3)=C032_columnCode 3 := by decide +kernel

private theorem C032_column_04 : reversePack 256 (fun j : Fin 14 => C032_digit j 4)=C032_columnCode 4 := by decide +kernel

private theorem C032_column_05 : reversePack 256 (fun j : Fin 14 => C032_digit j 5)=C032_columnCode 5 := by decide +kernel

private theorem C032_column_06 : reversePack 256 (fun j : Fin 14 => C032_digit j 6)=C032_columnCode 6 := by decide +kernel

private theorem C032_column_07 : reversePack 256 (fun j : Fin 14 => C032_digit j 7)=C032_columnCode 7 := by decide +kernel

private theorem C032_column_08 : reversePack 256 (fun j : Fin 14 => C032_digit j 8)=C032_columnCode 8 := by decide +kernel

private theorem C032_column_09 : reversePack 256 (fun j : Fin 14 => C032_digit j 9)=C032_columnCode 9 := by decide +kernel

private theorem C032_column_10 : reversePack 256 (fun j : Fin 14 => C032_digit j 10)=C032_columnCode 10 := by decide +kernel

private theorem C032_column_11 : reversePack 256 (fun j : Fin 14 => C032_digit j 11)=C032_columnCode 11 := by decide +kernel

private theorem C032_column_12 : reversePack 256 (fun j : Fin 14 => C032_digit j 12)=C032_columnCode 12 := by decide +kernel

private theorem C032_column_13 : reversePack 256 (fun j : Fin 14 => C032_digit j 13)=C032_columnCode 13 := by decide +kernel

theorem C032_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C032_digit j i)=C032_columnCode i := by
  intro i
  fin_cases i
  · exact C032_column_00
  · exact C032_column_01
  · exact C032_column_02
  · exact C032_column_03
  · exact C032_column_04
  · exact C032_column_05
  · exact C032_column_06
  · exact C032_column_07
  · exact C032_column_08
  · exact C032_column_09
  · exact C032_column_10
  · exact C032_column_11
  · exact C032_column_12
  · exact C032_column_13

def C032_data : PackedData 14 5 256 where
  raw := C032_digit
  digit_lt := C032_bound
  rowCode := C032_rowCode
  columnCode := C032_columnCode
  row_binding := C032_row_binding
  column_binding := C032_column_binding

def C033_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1393119306320
  | 1 => 1126898434819
  | 2 => 243207022144
  | 3 => 1952669536473
  | 4 => 2348886804563
  | 5 => 850605129994
  | 6 => 69131413196
  | 7 => 73089955905
  | 8 => 1737772316865
  | 9 => 1206902864139
  | 10 => 1788258392066
  | 11 => 688740643466
  | 12 => 1344364986652
  | 13 => 29536917155
  | _ => 0

def C033_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61164762863068969920000243532544
  | 1 => 81367632391881662819091135594498
  | 2 => 40882350846324919958527197381633
  | 3 => 60847543150631653058018858434817
  | 4 => 20600251931886667845134150926338
  | 5 => 61084916925312157461082275906307
  | 6 => 40644356859605134091189217198080
  | 7 => 81367637222899757356595735036675
  | 8 => 159699105549087463860904919044
  | 9 => 81130570496468945652645521261571
  | 10 => 61164452173874357231928899404033
  | 11 => 61164141479938428045144810062594
  | 12 => 238305880154960502595503980548
  | 13 => 158769446315882063220497711618
  | _ => 0

def C033_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 158767028464243681681284924418
  | 1 => 60848467959975457343409083318274
  | 2 => 313121250532519330453914368
  | 3 => 20521022550964957157549762872323
  | 4 => 61005999475586395042784181551620
  | 5 => 40645285328746428559237906105345
  | 6 => 81209798668428159409131572166912
  | 7 => 20282723938531870806439630995712
  | 8 => 20283342908588622593469999874307
  | 9 => 60927699763379010955529448325378
  | 10 => 40564824047784327151812830298627
  | 11 => 40644667562930239282343569261057
  | 12 => 81368560861133639156762304316162
  | 13 => 61164764062587022112436890304512
  | _ => 0

def C033_digit (i j : Fin 14) : ℕ := packedDigit 3 (C033_lowColumnCode j) i.val

private theorem C033_bound_00 : ∀ j : Fin 14, C033_digit 0 j < 5 := by decide +kernel

private theorem C033_bound_01 : ∀ j : Fin 14, C033_digit 1 j < 5 := by decide +kernel

private theorem C033_bound_02 : ∀ j : Fin 14, C033_digit 2 j < 5 := by decide +kernel

private theorem C033_bound_03 : ∀ j : Fin 14, C033_digit 3 j < 5 := by decide +kernel

private theorem C033_bound_04 : ∀ j : Fin 14, C033_digit 4 j < 5 := by decide +kernel

private theorem C033_bound_05 : ∀ j : Fin 14, C033_digit 5 j < 5 := by decide +kernel

private theorem C033_bound_06 : ∀ j : Fin 14, C033_digit 6 j < 5 := by decide +kernel

private theorem C033_bound_07 : ∀ j : Fin 14, C033_digit 7 j < 5 := by decide +kernel

private theorem C033_bound_08 : ∀ j : Fin 14, C033_digit 8 j < 5 := by decide +kernel

private theorem C033_bound_09 : ∀ j : Fin 14, C033_digit 9 j < 5 := by decide +kernel

private theorem C033_bound_10 : ∀ j : Fin 14, C033_digit 10 j < 5 := by decide +kernel

private theorem C033_bound_11 : ∀ j : Fin 14, C033_digit 11 j < 5 := by decide +kernel

private theorem C033_bound_12 : ∀ j : Fin 14, C033_digit 12 j < 5 := by decide +kernel

private theorem C033_bound_13 : ∀ j : Fin 14, C033_digit 13 j < 5 := by decide +kernel

theorem C033_bound : ∀ i j : Fin 14, C033_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C033_bound_00 j
  · exact C033_bound_01 j
  · exact C033_bound_02 j
  · exact C033_bound_03 j
  · exact C033_bound_04 j
  · exact C033_bound_05 j
  · exact C033_bound_06 j
  · exact C033_bound_07 j
  · exact C033_bound_08 j
  · exact C033_bound_09 j
  · exact C033_bound_10 j
  · exact C033_bound_11 j
  · exact C033_bound_12 j
  · exact C033_bound_13 j

private theorem C033_row_00 : pack 256 (C033_digit 0)=C033_rowCode 0 := by decide +kernel

private theorem C033_row_01 : pack 256 (C033_digit 1)=C033_rowCode 1 := by decide +kernel

private theorem C033_row_02 : pack 256 (C033_digit 2)=C033_rowCode 2 := by decide +kernel

private theorem C033_row_03 : pack 256 (C033_digit 3)=C033_rowCode 3 := by decide +kernel

private theorem C033_row_04 : pack 256 (C033_digit 4)=C033_rowCode 4 := by decide +kernel

private theorem C033_row_05 : pack 256 (C033_digit 5)=C033_rowCode 5 := by decide +kernel

private theorem C033_row_06 : pack 256 (C033_digit 6)=C033_rowCode 6 := by decide +kernel

private theorem C033_row_07 : pack 256 (C033_digit 7)=C033_rowCode 7 := by decide +kernel

private theorem C033_row_08 : pack 256 (C033_digit 8)=C033_rowCode 8 := by decide +kernel

private theorem C033_row_09 : pack 256 (C033_digit 9)=C033_rowCode 9 := by decide +kernel

private theorem C033_row_10 : pack 256 (C033_digit 10)=C033_rowCode 10 := by decide +kernel

private theorem C033_row_11 : pack 256 (C033_digit 11)=C033_rowCode 11 := by decide +kernel

private theorem C033_row_12 : pack 256 (C033_digit 12)=C033_rowCode 12 := by decide +kernel

private theorem C033_row_13 : pack 256 (C033_digit 13)=C033_rowCode 13 := by decide +kernel

theorem C033_row_binding : ∀ i : Fin 14, pack 256 (C033_digit i)=C033_rowCode i := by
  intro i
  fin_cases i
  · exact C033_row_00
  · exact C033_row_01
  · exact C033_row_02
  · exact C033_row_03
  · exact C033_row_04
  · exact C033_row_05
  · exact C033_row_06
  · exact C033_row_07
  · exact C033_row_08
  · exact C033_row_09
  · exact C033_row_10
  · exact C033_row_11
  · exact C033_row_12
  · exact C033_row_13

private theorem C033_column_00 : reversePack 256 (fun j : Fin 14 => C033_digit j 0)=C033_columnCode 0 := by decide +kernel

private theorem C033_column_01 : reversePack 256 (fun j : Fin 14 => C033_digit j 1)=C033_columnCode 1 := by decide +kernel

private theorem C033_column_02 : reversePack 256 (fun j : Fin 14 => C033_digit j 2)=C033_columnCode 2 := by decide +kernel

private theorem C033_column_03 : reversePack 256 (fun j : Fin 14 => C033_digit j 3)=C033_columnCode 3 := by decide +kernel

private theorem C033_column_04 : reversePack 256 (fun j : Fin 14 => C033_digit j 4)=C033_columnCode 4 := by decide +kernel

private theorem C033_column_05 : reversePack 256 (fun j : Fin 14 => C033_digit j 5)=C033_columnCode 5 := by decide +kernel

private theorem C033_column_06 : reversePack 256 (fun j : Fin 14 => C033_digit j 6)=C033_columnCode 6 := by decide +kernel

private theorem C033_column_07 : reversePack 256 (fun j : Fin 14 => C033_digit j 7)=C033_columnCode 7 := by decide +kernel

private theorem C033_column_08 : reversePack 256 (fun j : Fin 14 => C033_digit j 8)=C033_columnCode 8 := by decide +kernel

private theorem C033_column_09 : reversePack 256 (fun j : Fin 14 => C033_digit j 9)=C033_columnCode 9 := by decide +kernel

private theorem C033_column_10 : reversePack 256 (fun j : Fin 14 => C033_digit j 10)=C033_columnCode 10 := by decide +kernel

private theorem C033_column_11 : reversePack 256 (fun j : Fin 14 => C033_digit j 11)=C033_columnCode 11 := by decide +kernel

private theorem C033_column_12 : reversePack 256 (fun j : Fin 14 => C033_digit j 12)=C033_columnCode 12 := by decide +kernel

private theorem C033_column_13 : reversePack 256 (fun j : Fin 14 => C033_digit j 13)=C033_columnCode 13 := by decide +kernel

theorem C033_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C033_digit j i)=C033_columnCode i := by
  intro i
  fin_cases i
  · exact C033_column_00
  · exact C033_column_01
  · exact C033_column_02
  · exact C033_column_03
  · exact C033_column_04
  · exact C033_column_05
  · exact C033_column_06
  · exact C033_column_07
  · exact C033_column_08
  · exact C033_column_09
  · exact C033_column_10
  · exact C033_column_11
  · exact C033_column_12
  · exact C033_column_13

def C033_data : PackedData 14 5 256 where
  raw := C033_digit
  digit_lt := C033_bound
  rowCode := C033_rowCode
  columnCode := C033_columnCode
  row_binding := C033_row_binding
  column_binding := C033_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches04

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches05
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C034_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2503045694530
  | 1 => 551235471435
  | 2 => 1873077667552
  | 3 => 2487092615202
  | 4 => 1342450180236
  | 5 => 1137537529473
  | 6 => 2503182403219
  | 7 => 1877178729474
  | 8 => 854967756498
  | 9 => 1240763544155
  | 10 => 103251718864
  | 11 => 696072308416
  | 12 => 2364782756371
  | 13 => 1237427569369
  | _ => 0

def C034_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20520094105398601334213968921346
  | 1 => 61005687568039172675997861675264
  | 2 => 60848160897539641431183792996609
  | 3 => 20362567434899070089378526331906
  | 4 => 81446554705645480186390259958788
  | 5 => 81288404234108499658433043235588
  | 6 => 61005997043622996312351595037697
  | 7 => 60847540723261493609640893677825
  | 8 => 81129950331635242002399048761345
  | 9 => 61085533496369770690460197782273
  | 10 => 158456339269704178199135518979
  | 11 => 237998808311378012615433388035
  | 12 => 40723895720796069068577316208644
  | 13 => 40882041351833616554040104255748
  | _ => 0

def C034_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40565131129128126670167867589636
  | 1 => 60926771313127470088584461025281
  | 2 => 317844731900874003501201621763
  | 3 => 40881736697841455994627822781444
  | 4 => 81209485556585394309811904185090
  | 5 => 20283032214652838080434483232770
  | 6 => 61006307751670324149372615590916
  | 7 => 40564821644118522341210986775299
  | 8 => 40724207623602188284779059938305
  | 9 => 61085224006637510804936396374530
  | 10 => 159386003151056453972720353536
  | 11 => 932081825441963344524280321
  | 12 => 61005686363835863096485010932228
  | 13 => 20521023774113217015954626576898
  | _ => 0

def C034_digit (i j : Fin 14) : ℕ := packedDigit 3 (C034_lowColumnCode j) i.val

private theorem C034_bound_00 : ∀ j : Fin 14, C034_digit 0 j < 5 := by decide +kernel

private theorem C034_bound_01 : ∀ j : Fin 14, C034_digit 1 j < 5 := by decide +kernel

private theorem C034_bound_02 : ∀ j : Fin 14, C034_digit 2 j < 5 := by decide +kernel

private theorem C034_bound_03 : ∀ j : Fin 14, C034_digit 3 j < 5 := by decide +kernel

private theorem C034_bound_04 : ∀ j : Fin 14, C034_digit 4 j < 5 := by decide +kernel

private theorem C034_bound_05 : ∀ j : Fin 14, C034_digit 5 j < 5 := by decide +kernel

private theorem C034_bound_06 : ∀ j : Fin 14, C034_digit 6 j < 5 := by decide +kernel

private theorem C034_bound_07 : ∀ j : Fin 14, C034_digit 7 j < 5 := by decide +kernel

private theorem C034_bound_08 : ∀ j : Fin 14, C034_digit 8 j < 5 := by decide +kernel

private theorem C034_bound_09 : ∀ j : Fin 14, C034_digit 9 j < 5 := by decide +kernel

private theorem C034_bound_10 : ∀ j : Fin 14, C034_digit 10 j < 5 := by decide +kernel

private theorem C034_bound_11 : ∀ j : Fin 14, C034_digit 11 j < 5 := by decide +kernel

private theorem C034_bound_12 : ∀ j : Fin 14, C034_digit 12 j < 5 := by decide +kernel

private theorem C034_bound_13 : ∀ j : Fin 14, C034_digit 13 j < 5 := by decide +kernel

theorem C034_bound : ∀ i j : Fin 14, C034_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C034_bound_00 j
  · exact C034_bound_01 j
  · exact C034_bound_02 j
  · exact C034_bound_03 j
  · exact C034_bound_04 j
  · exact C034_bound_05 j
  · exact C034_bound_06 j
  · exact C034_bound_07 j
  · exact C034_bound_08 j
  · exact C034_bound_09 j
  · exact C034_bound_10 j
  · exact C034_bound_11 j
  · exact C034_bound_12 j
  · exact C034_bound_13 j

private theorem C034_row_00 : pack 256 (C034_digit 0)=C034_rowCode 0 := by decide +kernel

private theorem C034_row_01 : pack 256 (C034_digit 1)=C034_rowCode 1 := by decide +kernel

private theorem C034_row_02 : pack 256 (C034_digit 2)=C034_rowCode 2 := by decide +kernel

private theorem C034_row_03 : pack 256 (C034_digit 3)=C034_rowCode 3 := by decide +kernel

private theorem C034_row_04 : pack 256 (C034_digit 4)=C034_rowCode 4 := by decide +kernel

private theorem C034_row_05 : pack 256 (C034_digit 5)=C034_rowCode 5 := by decide +kernel

private theorem C034_row_06 : pack 256 (C034_digit 6)=C034_rowCode 6 := by decide +kernel

private theorem C034_row_07 : pack 256 (C034_digit 7)=C034_rowCode 7 := by decide +kernel

private theorem C034_row_08 : pack 256 (C034_digit 8)=C034_rowCode 8 := by decide +kernel

private theorem C034_row_09 : pack 256 (C034_digit 9)=C034_rowCode 9 := by decide +kernel

private theorem C034_row_10 : pack 256 (C034_digit 10)=C034_rowCode 10 := by decide +kernel

private theorem C034_row_11 : pack 256 (C034_digit 11)=C034_rowCode 11 := by decide +kernel

private theorem C034_row_12 : pack 256 (C034_digit 12)=C034_rowCode 12 := by decide +kernel

private theorem C034_row_13 : pack 256 (C034_digit 13)=C034_rowCode 13 := by decide +kernel

theorem C034_row_binding : ∀ i : Fin 14, pack 256 (C034_digit i)=C034_rowCode i := by
  intro i
  fin_cases i
  · exact C034_row_00
  · exact C034_row_01
  · exact C034_row_02
  · exact C034_row_03
  · exact C034_row_04
  · exact C034_row_05
  · exact C034_row_06
  · exact C034_row_07
  · exact C034_row_08
  · exact C034_row_09
  · exact C034_row_10
  · exact C034_row_11
  · exact C034_row_12
  · exact C034_row_13

private theorem C034_column_00 : reversePack 256 (fun j : Fin 14 => C034_digit j 0)=C034_columnCode 0 := by decide +kernel

private theorem C034_column_01 : reversePack 256 (fun j : Fin 14 => C034_digit j 1)=C034_columnCode 1 := by decide +kernel

private theorem C034_column_02 : reversePack 256 (fun j : Fin 14 => C034_digit j 2)=C034_columnCode 2 := by decide +kernel

private theorem C034_column_03 : reversePack 256 (fun j : Fin 14 => C034_digit j 3)=C034_columnCode 3 := by decide +kernel

private theorem C034_column_04 : reversePack 256 (fun j : Fin 14 => C034_digit j 4)=C034_columnCode 4 := by decide +kernel

private theorem C034_column_05 : reversePack 256 (fun j : Fin 14 => C034_digit j 5)=C034_columnCode 5 := by decide +kernel

private theorem C034_column_06 : reversePack 256 (fun j : Fin 14 => C034_digit j 6)=C034_columnCode 6 := by decide +kernel

private theorem C034_column_07 : reversePack 256 (fun j : Fin 14 => C034_digit j 7)=C034_columnCode 7 := by decide +kernel

private theorem C034_column_08 : reversePack 256 (fun j : Fin 14 => C034_digit j 8)=C034_columnCode 8 := by decide +kernel

private theorem C034_column_09 : reversePack 256 (fun j : Fin 14 => C034_digit j 9)=C034_columnCode 9 := by decide +kernel

private theorem C034_column_10 : reversePack 256 (fun j : Fin 14 => C034_digit j 10)=C034_columnCode 10 := by decide +kernel

private theorem C034_column_11 : reversePack 256 (fun j : Fin 14 => C034_digit j 11)=C034_columnCode 11 := by decide +kernel

private theorem C034_column_12 : reversePack 256 (fun j : Fin 14 => C034_digit j 12)=C034_columnCode 12 := by decide +kernel

private theorem C034_column_13 : reversePack 256 (fun j : Fin 14 => C034_digit j 13)=C034_columnCode 13 := by decide +kernel

theorem C034_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C034_digit j i)=C034_columnCode i := by
  intro i
  fin_cases i
  · exact C034_column_00
  · exact C034_column_01
  · exact C034_column_02
  · exact C034_column_03
  · exact C034_column_04
  · exact C034_column_05
  · exact C034_column_06
  · exact C034_column_07
  · exact C034_column_08
  · exact C034_column_09
  · exact C034_column_10
  · exact C034_column_11
  · exact C034_column_12
  · exact C034_column_13

def C034_data : PackedData 14 5 256 where
  raw := C034_digit
  digit_lt := C034_bound
  rowCode := C034_rowCode
  columnCode := C034_columnCode
  row_binding := C034_row_binding
  column_binding := C034_column_binding

def C035_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1392945775268
  | 1 => 1729800844496
  | 2 => 1256551089281
  | 3 => 1194192863308
  | 4 => 704518140611
  | 5 => 2297177130499
  | 6 => 207518466057
  | 7 => 2220653888545
  | 8 => 2285477302371
  | 9 => 285890356996
  | 10 => 1189759525408
  | 11 => 851918733578
  | 12 => 1807430590554
  | 13 => 2199080814155
  | _ => 0

def C035_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61006304124948061143246502428676
  | 1 => 20520408411981638728459290149380
  | 2 => 20362875725113132817380886577922
  | 3 => 60847230034048074453570770043393
  | 4 => 81289335106989602925109424685828
  | 5 => 81446554696163708771795344557059
  | 6 => 60848471591493873814197304951298
  | 7 => 61006305329096245818908242739456
  | 8 => 61085535895313424903989157167106
  | 9 => 159384789576585276274228985858
  | 10 => 237998817700914297255009321729
  | 11 => 159387202669036029163927109890
  | 12 => 159695492901547191176500740356
  | 13 => 81367634805085010493970076271362
  | _ => 0

def C035_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81447171262554151632025220678658
  | 1 => 159387212150662761218488467715
  | 2 => 20283030991523097021489703158274
  | 3 => 81209176062167949944702604869890
  | 4 => 60848158489132951901193482928641
  | 5 => 60847232456659046554774280536324
  | 6 => 20361637766184669737098774840064
  | 7 => 20599324690486871102447679569924
  | 8 => 61164450950744544681647142994180
  | 9 => 81130879990886678531792019981312
  | 10 => 316913868483238678113500135682
  | 11 => 40645285328746645292779556766721
  | 12 => 40802813189374475714035116540419
  | 13 => 60926770104220025726670544568324
  | _ => 0

def C035_digit (i j : Fin 14) : ℕ := packedDigit 3 (C035_lowColumnCode j) i.val

private theorem C035_bound_00 : ∀ j : Fin 14, C035_digit 0 j < 5 := by decide +kernel

private theorem C035_bound_01 : ∀ j : Fin 14, C035_digit 1 j < 5 := by decide +kernel

private theorem C035_bound_02 : ∀ j : Fin 14, C035_digit 2 j < 5 := by decide +kernel

private theorem C035_bound_03 : ∀ j : Fin 14, C035_digit 3 j < 5 := by decide +kernel

private theorem C035_bound_04 : ∀ j : Fin 14, C035_digit 4 j < 5 := by decide +kernel

private theorem C035_bound_05 : ∀ j : Fin 14, C035_digit 5 j < 5 := by decide +kernel

private theorem C035_bound_06 : ∀ j : Fin 14, C035_digit 6 j < 5 := by decide +kernel

private theorem C035_bound_07 : ∀ j : Fin 14, C035_digit 7 j < 5 := by decide +kernel

private theorem C035_bound_08 : ∀ j : Fin 14, C035_digit 8 j < 5 := by decide +kernel

private theorem C035_bound_09 : ∀ j : Fin 14, C035_digit 9 j < 5 := by decide +kernel

private theorem C035_bound_10 : ∀ j : Fin 14, C035_digit 10 j < 5 := by decide +kernel

private theorem C035_bound_11 : ∀ j : Fin 14, C035_digit 11 j < 5 := by decide +kernel

private theorem C035_bound_12 : ∀ j : Fin 14, C035_digit 12 j < 5 := by decide +kernel

private theorem C035_bound_13 : ∀ j : Fin 14, C035_digit 13 j < 5 := by decide +kernel

theorem C035_bound : ∀ i j : Fin 14, C035_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C035_bound_00 j
  · exact C035_bound_01 j
  · exact C035_bound_02 j
  · exact C035_bound_03 j
  · exact C035_bound_04 j
  · exact C035_bound_05 j
  · exact C035_bound_06 j
  · exact C035_bound_07 j
  · exact C035_bound_08 j
  · exact C035_bound_09 j
  · exact C035_bound_10 j
  · exact C035_bound_11 j
  · exact C035_bound_12 j
  · exact C035_bound_13 j

private theorem C035_row_00 : pack 256 (C035_digit 0)=C035_rowCode 0 := by decide +kernel

private theorem C035_row_01 : pack 256 (C035_digit 1)=C035_rowCode 1 := by decide +kernel

private theorem C035_row_02 : pack 256 (C035_digit 2)=C035_rowCode 2 := by decide +kernel

private theorem C035_row_03 : pack 256 (C035_digit 3)=C035_rowCode 3 := by decide +kernel

private theorem C035_row_04 : pack 256 (C035_digit 4)=C035_rowCode 4 := by decide +kernel

private theorem C035_row_05 : pack 256 (C035_digit 5)=C035_rowCode 5 := by decide +kernel

private theorem C035_row_06 : pack 256 (C035_digit 6)=C035_rowCode 6 := by decide +kernel

private theorem C035_row_07 : pack 256 (C035_digit 7)=C035_rowCode 7 := by decide +kernel

private theorem C035_row_08 : pack 256 (C035_digit 8)=C035_rowCode 8 := by decide +kernel

private theorem C035_row_09 : pack 256 (C035_digit 9)=C035_rowCode 9 := by decide +kernel

private theorem C035_row_10 : pack 256 (C035_digit 10)=C035_rowCode 10 := by decide +kernel

private theorem C035_row_11 : pack 256 (C035_digit 11)=C035_rowCode 11 := by decide +kernel

private theorem C035_row_12 : pack 256 (C035_digit 12)=C035_rowCode 12 := by decide +kernel

private theorem C035_row_13 : pack 256 (C035_digit 13)=C035_rowCode 13 := by decide +kernel

theorem C035_row_binding : ∀ i : Fin 14, pack 256 (C035_digit i)=C035_rowCode i := by
  intro i
  fin_cases i
  · exact C035_row_00
  · exact C035_row_01
  · exact C035_row_02
  · exact C035_row_03
  · exact C035_row_04
  · exact C035_row_05
  · exact C035_row_06
  · exact C035_row_07
  · exact C035_row_08
  · exact C035_row_09
  · exact C035_row_10
  · exact C035_row_11
  · exact C035_row_12
  · exact C035_row_13

private theorem C035_column_00 : reversePack 256 (fun j : Fin 14 => C035_digit j 0)=C035_columnCode 0 := by decide +kernel

private theorem C035_column_01 : reversePack 256 (fun j : Fin 14 => C035_digit j 1)=C035_columnCode 1 := by decide +kernel

private theorem C035_column_02 : reversePack 256 (fun j : Fin 14 => C035_digit j 2)=C035_columnCode 2 := by decide +kernel

private theorem C035_column_03 : reversePack 256 (fun j : Fin 14 => C035_digit j 3)=C035_columnCode 3 := by decide +kernel

private theorem C035_column_04 : reversePack 256 (fun j : Fin 14 => C035_digit j 4)=C035_columnCode 4 := by decide +kernel

private theorem C035_column_05 : reversePack 256 (fun j : Fin 14 => C035_digit j 5)=C035_columnCode 5 := by decide +kernel

private theorem C035_column_06 : reversePack 256 (fun j : Fin 14 => C035_digit j 6)=C035_columnCode 6 := by decide +kernel

private theorem C035_column_07 : reversePack 256 (fun j : Fin 14 => C035_digit j 7)=C035_columnCode 7 := by decide +kernel

private theorem C035_column_08 : reversePack 256 (fun j : Fin 14 => C035_digit j 8)=C035_columnCode 8 := by decide +kernel

private theorem C035_column_09 : reversePack 256 (fun j : Fin 14 => C035_digit j 9)=C035_columnCode 9 := by decide +kernel

private theorem C035_column_10 : reversePack 256 (fun j : Fin 14 => C035_digit j 10)=C035_columnCode 10 := by decide +kernel

private theorem C035_column_11 : reversePack 256 (fun j : Fin 14 => C035_digit j 11)=C035_columnCode 11 := by decide +kernel

private theorem C035_column_12 : reversePack 256 (fun j : Fin 14 => C035_digit j 12)=C035_columnCode 12 := by decide +kernel

private theorem C035_column_13 : reversePack 256 (fun j : Fin 14 => C035_digit j 13)=C035_columnCode 13 := by decide +kernel

theorem C035_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C035_digit j i)=C035_columnCode i := by
  intro i
  fin_cases i
  · exact C035_column_00
  · exact C035_column_01
  · exact C035_column_02
  · exact C035_column_03
  · exact C035_column_04
  · exact C035_column_05
  · exact C035_column_06
  · exact C035_column_07
  · exact C035_column_08
  · exact C035_column_09
  · exact C035_column_10
  · exact C035_column_11
  · exact C035_column_12
  · exact C035_column_13

def C035_data : PackedData 14 5 256 where
  raw := C035_digit
  digit_lt := C035_bound
  rowCode := C035_rowCode
  columnCode := C035_columnCode
  row_binding := C035_row_binding
  column_binding := C035_column_binding

def C043_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 148636545283
  | 1 => 639046912065
  | 2 => 1205147599880
  | 3 => 1266250228820
  | 4 => 1925807442146
  | 5 => 1941780666532
  | 6 => 1258864132884
  | 7 => 1126897173202
  | 8 => 1937232729280
  | 9 => 2289360442394
  | 10 => 782951892770
  | 11 => 2358243864832
  | 12 => 1205298370700
  | 13 => 2373007197905
  | _ => 0

def C043_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599324681005245214813753180419
  | 1 => 40644052219688127775166970265600
  | 2 => 61006927911781661318935513923844
  | 3 => 61164145097271226263474438013952
  | 4 => 81209799872594791111424380764163
  | 5 => 238616569405345483682970993667
  | 6 => 623810519291063192430641667
  | 7 => 40803127519458665338570478387459
  | 8 => 40644669966688494262069265170947
  | 9 => 317532833743621960200985182467
  | 10 => 40724514700260300609257373565698
  | 11 => 81447173670924237027932295660033
  | 12 => 40644669971410860746042717044994
  | 13 => 81289333907545266211029359132928
  | _ => 0

def C043_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60848466765216953353465214599680
  | 1 => 20282723924438701602693934350593
  | 2 => 79230580402869957031199244546
  | 3 => 81288406651978370303416508547586
  | 4 => 40882665148148769157904563438595
  | 5 => 81447174875164439252288537756675
  | 6 => 81289333907563640614934575972866
  | 7 => 40724205215250622816439622631426
  | 8 => 930877659098214333857989635
  | 9 => 40802506117420212756301436027140
  | 10 => 40882973443122237945709716505345
  | 11 => 1237954261869741450673127940
  | 12 => 81209490387621574742669126795522
  | 13 => 20441798029376588474855628997124
  | _ => 0

def C043_digit (i j : Fin 14) : ℕ := packedDigit 3 (C043_lowColumnCode j) i.val

private theorem C043_bound_00 : ∀ j : Fin 14, C043_digit 0 j < 5 := by decide +kernel

private theorem C043_bound_01 : ∀ j : Fin 14, C043_digit 1 j < 5 := by decide +kernel

private theorem C043_bound_02 : ∀ j : Fin 14, C043_digit 2 j < 5 := by decide +kernel

private theorem C043_bound_03 : ∀ j : Fin 14, C043_digit 3 j < 5 := by decide +kernel

private theorem C043_bound_04 : ∀ j : Fin 14, C043_digit 4 j < 5 := by decide +kernel

private theorem C043_bound_05 : ∀ j : Fin 14, C043_digit 5 j < 5 := by decide +kernel

private theorem C043_bound_06 : ∀ j : Fin 14, C043_digit 6 j < 5 := by decide +kernel

private theorem C043_bound_07 : ∀ j : Fin 14, C043_digit 7 j < 5 := by decide +kernel

private theorem C043_bound_08 : ∀ j : Fin 14, C043_digit 8 j < 5 := by decide +kernel

private theorem C043_bound_09 : ∀ j : Fin 14, C043_digit 9 j < 5 := by decide +kernel

private theorem C043_bound_10 : ∀ j : Fin 14, C043_digit 10 j < 5 := by decide +kernel

private theorem C043_bound_11 : ∀ j : Fin 14, C043_digit 11 j < 5 := by decide +kernel

private theorem C043_bound_12 : ∀ j : Fin 14, C043_digit 12 j < 5 := by decide +kernel

private theorem C043_bound_13 : ∀ j : Fin 14, C043_digit 13 j < 5 := by decide +kernel

theorem C043_bound : ∀ i j : Fin 14, C043_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C043_bound_00 j
  · exact C043_bound_01 j
  · exact C043_bound_02 j
  · exact C043_bound_03 j
  · exact C043_bound_04 j
  · exact C043_bound_05 j
  · exact C043_bound_06 j
  · exact C043_bound_07 j
  · exact C043_bound_08 j
  · exact C043_bound_09 j
  · exact C043_bound_10 j
  · exact C043_bound_11 j
  · exact C043_bound_12 j
  · exact C043_bound_13 j

private theorem C043_row_00 : pack 256 (C043_digit 0)=C043_rowCode 0 := by decide +kernel

private theorem C043_row_01 : pack 256 (C043_digit 1)=C043_rowCode 1 := by decide +kernel

private theorem C043_row_02 : pack 256 (C043_digit 2)=C043_rowCode 2 := by decide +kernel

private theorem C043_row_03 : pack 256 (C043_digit 3)=C043_rowCode 3 := by decide +kernel

private theorem C043_row_04 : pack 256 (C043_digit 4)=C043_rowCode 4 := by decide +kernel

private theorem C043_row_05 : pack 256 (C043_digit 5)=C043_rowCode 5 := by decide +kernel

private theorem C043_row_06 : pack 256 (C043_digit 6)=C043_rowCode 6 := by decide +kernel

private theorem C043_row_07 : pack 256 (C043_digit 7)=C043_rowCode 7 := by decide +kernel

private theorem C043_row_08 : pack 256 (C043_digit 8)=C043_rowCode 8 := by decide +kernel

private theorem C043_row_09 : pack 256 (C043_digit 9)=C043_rowCode 9 := by decide +kernel

private theorem C043_row_10 : pack 256 (C043_digit 10)=C043_rowCode 10 := by decide +kernel

private theorem C043_row_11 : pack 256 (C043_digit 11)=C043_rowCode 11 := by decide +kernel

private theorem C043_row_12 : pack 256 (C043_digit 12)=C043_rowCode 12 := by decide +kernel

private theorem C043_row_13 : pack 256 (C043_digit 13)=C043_rowCode 13 := by decide +kernel

theorem C043_row_binding : ∀ i : Fin 14, pack 256 (C043_digit i)=C043_rowCode i := by
  intro i
  fin_cases i
  · exact C043_row_00
  · exact C043_row_01
  · exact C043_row_02
  · exact C043_row_03
  · exact C043_row_04
  · exact C043_row_05
  · exact C043_row_06
  · exact C043_row_07
  · exact C043_row_08
  · exact C043_row_09
  · exact C043_row_10
  · exact C043_row_11
  · exact C043_row_12
  · exact C043_row_13

private theorem C043_column_00 : reversePack 256 (fun j : Fin 14 => C043_digit j 0)=C043_columnCode 0 := by decide +kernel

private theorem C043_column_01 : reversePack 256 (fun j : Fin 14 => C043_digit j 1)=C043_columnCode 1 := by decide +kernel

private theorem C043_column_02 : reversePack 256 (fun j : Fin 14 => C043_digit j 2)=C043_columnCode 2 := by decide +kernel

private theorem C043_column_03 : reversePack 256 (fun j : Fin 14 => C043_digit j 3)=C043_columnCode 3 := by decide +kernel

private theorem C043_column_04 : reversePack 256 (fun j : Fin 14 => C043_digit j 4)=C043_columnCode 4 := by decide +kernel

private theorem C043_column_05 : reversePack 256 (fun j : Fin 14 => C043_digit j 5)=C043_columnCode 5 := by decide +kernel

private theorem C043_column_06 : reversePack 256 (fun j : Fin 14 => C043_digit j 6)=C043_columnCode 6 := by decide +kernel

private theorem C043_column_07 : reversePack 256 (fun j : Fin 14 => C043_digit j 7)=C043_columnCode 7 := by decide +kernel

private theorem C043_column_08 : reversePack 256 (fun j : Fin 14 => C043_digit j 8)=C043_columnCode 8 := by decide +kernel

private theorem C043_column_09 : reversePack 256 (fun j : Fin 14 => C043_digit j 9)=C043_columnCode 9 := by decide +kernel

private theorem C043_column_10 : reversePack 256 (fun j : Fin 14 => C043_digit j 10)=C043_columnCode 10 := by decide +kernel

private theorem C043_column_11 : reversePack 256 (fun j : Fin 14 => C043_digit j 11)=C043_columnCode 11 := by decide +kernel

private theorem C043_column_12 : reversePack 256 (fun j : Fin 14 => C043_digit j 12)=C043_columnCode 12 := by decide +kernel

private theorem C043_column_13 : reversePack 256 (fun j : Fin 14 => C043_digit j 13)=C043_columnCode 13 := by decide +kernel

theorem C043_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C043_digit j i)=C043_columnCode i := by
  intro i
  fin_cases i
  · exact C043_column_00
  · exact C043_column_01
  · exact C043_column_02
  · exact C043_column_03
  · exact C043_column_04
  · exact C043_column_05
  · exact C043_column_06
  · exact C043_column_07
  · exact C043_column_08
  · exact C043_column_09
  · exact C043_column_10
  · exact C043_column_11
  · exact C043_column_12
  · exact C043_column_13

def C043_data : PackedData 14 5 256 where
  raw := C043_digit
  digit_lt := C043_bound
  rowCode := C043_rowCode
  columnCode := C043_columnCode
  row_binding := C043_row_binding
  column_binding := C043_column_binding

def C045_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 107836683777
  | 1 => 1745003488961
  | 2 => 3542229715
  | 3 => 1262792479450
  | 4 => 1804094186249
  | 5 => 67108864
  | 6 => 1112940095202
  | 7 => 2272188973833
  | 8 => 1882406134035
  | 9 => 2217599833740
  | 10 => 1798589236899
  | 11 => 1309344548064
  | 12 => 224586933344
  | 13 => 1657876523154
  | _ => 0

def C045_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40564822853025678476030056268033
  | 1 => 40882974637862295191575630839808
  | 2 => 40644978252217517466805011153664
  | 3 => 81288717350599484255633282237187
  | 4 => 40724518312833982126224964715011
  | 5 => 79231789365511283680108347394
  | 6 => 20520404785148623479572852114436
  | 7 => 20520096518509283220237081182724
  | 8 => 20441799233580113103475479609859
  | 9 => 80156627006981266110958141699
  | 10 => 80160249062289799906655928580
  | 11 => 20440867147106092193207549952772
  | 12 => 238615360479308567068945678593
  | 13 => 60847851426697207762905460638464
  | _ => 0

def C045_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20282413244633411564178675859712
  | 1 => 20283341694903615064309680505091
  | 2 => 61006614809457343823680471302144
  | 3 => 40803433363524000733510242599426
  | 4 => 20362876924594292372679178715651
  | 5 => 4398046511104
  | 6 => 40882663948685913921432720572418
  | 7 => 20362876934020577746621361553668
  | 8 => 61006923085541417608411196097283
  | 9 => 81209489178640414616534263136260
  | 10 => 61164764076754048944882701107715
  | 11 => 317843541827698607222788457218
  | 12 => 317224562381914653924629021440
  | 13 => 40723899347499595977643555618819
  | _ => 0

def C045_digit (i j : Fin 14) : ℕ := packedDigit 3 (C045_lowColumnCode j) i.val

private theorem C045_bound_00 : ∀ j : Fin 14, C045_digit 0 j < 5 := by decide +kernel

private theorem C045_bound_01 : ∀ j : Fin 14, C045_digit 1 j < 5 := by decide +kernel

private theorem C045_bound_02 : ∀ j : Fin 14, C045_digit 2 j < 5 := by decide +kernel

private theorem C045_bound_03 : ∀ j : Fin 14, C045_digit 3 j < 5 := by decide +kernel

private theorem C045_bound_04 : ∀ j : Fin 14, C045_digit 4 j < 5 := by decide +kernel

private theorem C045_bound_05 : ∀ j : Fin 14, C045_digit 5 j < 5 := by decide +kernel

private theorem C045_bound_06 : ∀ j : Fin 14, C045_digit 6 j < 5 := by decide +kernel

private theorem C045_bound_07 : ∀ j : Fin 14, C045_digit 7 j < 5 := by decide +kernel

private theorem C045_bound_08 : ∀ j : Fin 14, C045_digit 8 j < 5 := by decide +kernel

private theorem C045_bound_09 : ∀ j : Fin 14, C045_digit 9 j < 5 := by decide +kernel

private theorem C045_bound_10 : ∀ j : Fin 14, C045_digit 10 j < 5 := by decide +kernel

private theorem C045_bound_11 : ∀ j : Fin 14, C045_digit 11 j < 5 := by decide +kernel

private theorem C045_bound_12 : ∀ j : Fin 14, C045_digit 12 j < 5 := by decide +kernel

private theorem C045_bound_13 : ∀ j : Fin 14, C045_digit 13 j < 5 := by decide +kernel

theorem C045_bound : ∀ i j : Fin 14, C045_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C045_bound_00 j
  · exact C045_bound_01 j
  · exact C045_bound_02 j
  · exact C045_bound_03 j
  · exact C045_bound_04 j
  · exact C045_bound_05 j
  · exact C045_bound_06 j
  · exact C045_bound_07 j
  · exact C045_bound_08 j
  · exact C045_bound_09 j
  · exact C045_bound_10 j
  · exact C045_bound_11 j
  · exact C045_bound_12 j
  · exact C045_bound_13 j

private theorem C045_row_00 : pack 256 (C045_digit 0)=C045_rowCode 0 := by decide +kernel

private theorem C045_row_01 : pack 256 (C045_digit 1)=C045_rowCode 1 := by decide +kernel

private theorem C045_row_02 : pack 256 (C045_digit 2)=C045_rowCode 2 := by decide +kernel

private theorem C045_row_03 : pack 256 (C045_digit 3)=C045_rowCode 3 := by decide +kernel

private theorem C045_row_04 : pack 256 (C045_digit 4)=C045_rowCode 4 := by decide +kernel

private theorem C045_row_05 : pack 256 (C045_digit 5)=C045_rowCode 5 := by decide +kernel

private theorem C045_row_06 : pack 256 (C045_digit 6)=C045_rowCode 6 := by decide +kernel

private theorem C045_row_07 : pack 256 (C045_digit 7)=C045_rowCode 7 := by decide +kernel

private theorem C045_row_08 : pack 256 (C045_digit 8)=C045_rowCode 8 := by decide +kernel

private theorem C045_row_09 : pack 256 (C045_digit 9)=C045_rowCode 9 := by decide +kernel

private theorem C045_row_10 : pack 256 (C045_digit 10)=C045_rowCode 10 := by decide +kernel

private theorem C045_row_11 : pack 256 (C045_digit 11)=C045_rowCode 11 := by decide +kernel

private theorem C045_row_12 : pack 256 (C045_digit 12)=C045_rowCode 12 := by decide +kernel

private theorem C045_row_13 : pack 256 (C045_digit 13)=C045_rowCode 13 := by decide +kernel

theorem C045_row_binding : ∀ i : Fin 14, pack 256 (C045_digit i)=C045_rowCode i := by
  intro i
  fin_cases i
  · exact C045_row_00
  · exact C045_row_01
  · exact C045_row_02
  · exact C045_row_03
  · exact C045_row_04
  · exact C045_row_05
  · exact C045_row_06
  · exact C045_row_07
  · exact C045_row_08
  · exact C045_row_09
  · exact C045_row_10
  · exact C045_row_11
  · exact C045_row_12
  · exact C045_row_13

private theorem C045_column_00 : reversePack 256 (fun j : Fin 14 => C045_digit j 0)=C045_columnCode 0 := by decide +kernel

private theorem C045_column_01 : reversePack 256 (fun j : Fin 14 => C045_digit j 1)=C045_columnCode 1 := by decide +kernel

private theorem C045_column_02 : reversePack 256 (fun j : Fin 14 => C045_digit j 2)=C045_columnCode 2 := by decide +kernel

private theorem C045_column_03 : reversePack 256 (fun j : Fin 14 => C045_digit j 3)=C045_columnCode 3 := by decide +kernel

private theorem C045_column_04 : reversePack 256 (fun j : Fin 14 => C045_digit j 4)=C045_columnCode 4 := by decide +kernel

private theorem C045_column_05 : reversePack 256 (fun j : Fin 14 => C045_digit j 5)=C045_columnCode 5 := by decide +kernel

private theorem C045_column_06 : reversePack 256 (fun j : Fin 14 => C045_digit j 6)=C045_columnCode 6 := by decide +kernel

private theorem C045_column_07 : reversePack 256 (fun j : Fin 14 => C045_digit j 7)=C045_columnCode 7 := by decide +kernel

private theorem C045_column_08 : reversePack 256 (fun j : Fin 14 => C045_digit j 8)=C045_columnCode 8 := by decide +kernel

private theorem C045_column_09 : reversePack 256 (fun j : Fin 14 => C045_digit j 9)=C045_columnCode 9 := by decide +kernel

private theorem C045_column_10 : reversePack 256 (fun j : Fin 14 => C045_digit j 10)=C045_columnCode 10 := by decide +kernel

private theorem C045_column_11 : reversePack 256 (fun j : Fin 14 => C045_digit j 11)=C045_columnCode 11 := by decide +kernel

private theorem C045_column_12 : reversePack 256 (fun j : Fin 14 => C045_digit j 12)=C045_columnCode 12 := by decide +kernel

private theorem C045_column_13 : reversePack 256 (fun j : Fin 14 => C045_digit j 13)=C045_columnCode 13 := by decide +kernel

theorem C045_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C045_digit j i)=C045_columnCode i := by
  intro i
  fin_cases i
  · exact C045_column_00
  · exact C045_column_01
  · exact C045_column_02
  · exact C045_column_03
  · exact C045_column_04
  · exact C045_column_05
  · exact C045_column_06
  · exact C045_column_07
  · exact C045_column_08
  · exact C045_column_09
  · exact C045_column_10
  · exact C045_column_11
  · exact C045_column_12
  · exact C045_column_13

def C045_data : PackedData 14 5 256 where
  raw := C045_digit
  digit_lt := C045_bound
  rowCode := C045_rowCode
  columnCode := C045_columnCode
  row_binding := C045_row_binding
  column_binding := C045_column_binding

def C047_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1169599250969
  | 1 => 2405653661315
  | 2 => 1873051222674
  | 3 => 2227268368516
  | 4 => 12371953416
  | 5 => 97176518849
  | 6 => 106355638428
  | 7 => 167000817874
  | 8 => 1787113878284
  | 9 => 1928765441219
  | 10 => 1754652063298
  | 11 => 1721527048272
  | 12 => 1135138672868
  | 13 => 567137896066
  | _ => 0

def C047_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40881734289453069094618363200257
  | 1 => 317531620095291744202636001283
  | 2 => 40802814403022877984324623401472
  | 3 => 60848470387234935205830129156865
  | 4 => 79541274357174115047030391812
  | 5 => 61086154874814911063029943829248
  | 6 => 61005687553872145288290055159811
  | 7 => 316916291038509695080471986436
  | 8 => 81368252580272002766631273104385
  | 9 => 20362257954611758499059250430722
  | 10 => 80159054285050552955634188289
  | 11 => 40881736693063893958770278137856
  | 12 => 310712862144777086463836929
  | 13 => 20441798024709561659058169250818
  | _ => 0

def C047_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20520095319009966282625777664258
  | 1 => 60847851426696919255452345172740
  | 2 => 40723895711332889360963272311555
  | 3 => 81130262234570634513742068645892
  | 4 => 80469729368119068227172106240
  | 5 => 20283338058681350913427729744128
  | 6 => 81367941891132514987917120372992
  | 7 => 40724204006324658525871475458560
  | 8 => 81210105740308635387267601400323
  | 9 => 60848159683873008872185818776579
  | 10 => 40565132333313205678397662167299
  | 11 => 158770650537781941244170076419
  | 12 => 81447479524471055040850958745602
  | 13 => 40565441804155998791325060300801
  | _ => 0

def C047_digit (i j : Fin 14) : ℕ := packedDigit 3 (C047_lowColumnCode j) i.val

private theorem C047_bound_00 : ∀ j : Fin 14, C047_digit 0 j < 5 := by decide +kernel

private theorem C047_bound_01 : ∀ j : Fin 14, C047_digit 1 j < 5 := by decide +kernel

private theorem C047_bound_02 : ∀ j : Fin 14, C047_digit 2 j < 5 := by decide +kernel

private theorem C047_bound_03 : ∀ j : Fin 14, C047_digit 3 j < 5 := by decide +kernel

private theorem C047_bound_04 : ∀ j : Fin 14, C047_digit 4 j < 5 := by decide +kernel

private theorem C047_bound_05 : ∀ j : Fin 14, C047_digit 5 j < 5 := by decide +kernel

private theorem C047_bound_06 : ∀ j : Fin 14, C047_digit 6 j < 5 := by decide +kernel

private theorem C047_bound_07 : ∀ j : Fin 14, C047_digit 7 j < 5 := by decide +kernel

private theorem C047_bound_08 : ∀ j : Fin 14, C047_digit 8 j < 5 := by decide +kernel

private theorem C047_bound_09 : ∀ j : Fin 14, C047_digit 9 j < 5 := by decide +kernel

private theorem C047_bound_10 : ∀ j : Fin 14, C047_digit 10 j < 5 := by decide +kernel

private theorem C047_bound_11 : ∀ j : Fin 14, C047_digit 11 j < 5 := by decide +kernel

private theorem C047_bound_12 : ∀ j : Fin 14, C047_digit 12 j < 5 := by decide +kernel

private theorem C047_bound_13 : ∀ j : Fin 14, C047_digit 13 j < 5 := by decide +kernel

theorem C047_bound : ∀ i j : Fin 14, C047_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C047_bound_00 j
  · exact C047_bound_01 j
  · exact C047_bound_02 j
  · exact C047_bound_03 j
  · exact C047_bound_04 j
  · exact C047_bound_05 j
  · exact C047_bound_06 j
  · exact C047_bound_07 j
  · exact C047_bound_08 j
  · exact C047_bound_09 j
  · exact C047_bound_10 j
  · exact C047_bound_11 j
  · exact C047_bound_12 j
  · exact C047_bound_13 j

private theorem C047_row_00 : pack 256 (C047_digit 0)=C047_rowCode 0 := by decide +kernel

private theorem C047_row_01 : pack 256 (C047_digit 1)=C047_rowCode 1 := by decide +kernel

private theorem C047_row_02 : pack 256 (C047_digit 2)=C047_rowCode 2 := by decide +kernel

private theorem C047_row_03 : pack 256 (C047_digit 3)=C047_rowCode 3 := by decide +kernel

private theorem C047_row_04 : pack 256 (C047_digit 4)=C047_rowCode 4 := by decide +kernel

private theorem C047_row_05 : pack 256 (C047_digit 5)=C047_rowCode 5 := by decide +kernel

private theorem C047_row_06 : pack 256 (C047_digit 6)=C047_rowCode 6 := by decide +kernel

private theorem C047_row_07 : pack 256 (C047_digit 7)=C047_rowCode 7 := by decide +kernel

private theorem C047_row_08 : pack 256 (C047_digit 8)=C047_rowCode 8 := by decide +kernel

private theorem C047_row_09 : pack 256 (C047_digit 9)=C047_rowCode 9 := by decide +kernel

private theorem C047_row_10 : pack 256 (C047_digit 10)=C047_rowCode 10 := by decide +kernel

private theorem C047_row_11 : pack 256 (C047_digit 11)=C047_rowCode 11 := by decide +kernel

private theorem C047_row_12 : pack 256 (C047_digit 12)=C047_rowCode 12 := by decide +kernel

private theorem C047_row_13 : pack 256 (C047_digit 13)=C047_rowCode 13 := by decide +kernel

theorem C047_row_binding : ∀ i : Fin 14, pack 256 (C047_digit i)=C047_rowCode i := by
  intro i
  fin_cases i
  · exact C047_row_00
  · exact C047_row_01
  · exact C047_row_02
  · exact C047_row_03
  · exact C047_row_04
  · exact C047_row_05
  · exact C047_row_06
  · exact C047_row_07
  · exact C047_row_08
  · exact C047_row_09
  · exact C047_row_10
  · exact C047_row_11
  · exact C047_row_12
  · exact C047_row_13

private theorem C047_column_00 : reversePack 256 (fun j : Fin 14 => C047_digit j 0)=C047_columnCode 0 := by decide +kernel

private theorem C047_column_01 : reversePack 256 (fun j : Fin 14 => C047_digit j 1)=C047_columnCode 1 := by decide +kernel

private theorem C047_column_02 : reversePack 256 (fun j : Fin 14 => C047_digit j 2)=C047_columnCode 2 := by decide +kernel

private theorem C047_column_03 : reversePack 256 (fun j : Fin 14 => C047_digit j 3)=C047_columnCode 3 := by decide +kernel

private theorem C047_column_04 : reversePack 256 (fun j : Fin 14 => C047_digit j 4)=C047_columnCode 4 := by decide +kernel

private theorem C047_column_05 : reversePack 256 (fun j : Fin 14 => C047_digit j 5)=C047_columnCode 5 := by decide +kernel

private theorem C047_column_06 : reversePack 256 (fun j : Fin 14 => C047_digit j 6)=C047_columnCode 6 := by decide +kernel

private theorem C047_column_07 : reversePack 256 (fun j : Fin 14 => C047_digit j 7)=C047_columnCode 7 := by decide +kernel

private theorem C047_column_08 : reversePack 256 (fun j : Fin 14 => C047_digit j 8)=C047_columnCode 8 := by decide +kernel

private theorem C047_column_09 : reversePack 256 (fun j : Fin 14 => C047_digit j 9)=C047_columnCode 9 := by decide +kernel

private theorem C047_column_10 : reversePack 256 (fun j : Fin 14 => C047_digit j 10)=C047_columnCode 10 := by decide +kernel

private theorem C047_column_11 : reversePack 256 (fun j : Fin 14 => C047_digit j 11)=C047_columnCode 11 := by decide +kernel

private theorem C047_column_12 : reversePack 256 (fun j : Fin 14 => C047_digit j 12)=C047_columnCode 12 := by decide +kernel

private theorem C047_column_13 : reversePack 256 (fun j : Fin 14 => C047_digit j 13)=C047_columnCode 13 := by decide +kernel

theorem C047_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C047_digit j i)=C047_columnCode i := by
  intro i
  fin_cases i
  · exact C047_column_00
  · exact C047_column_01
  · exact C047_column_02
  · exact C047_column_03
  · exact C047_column_04
  · exact C047_column_05
  · exact C047_column_06
  · exact C047_column_07
  · exact C047_column_08
  · exact C047_column_09
  · exact C047_column_10
  · exact C047_column_11
  · exact C047_column_12
  · exact C047_column_13

def C047_data : PackedData 14 5 256 where
  raw := C047_digit
  digit_lt := C047_bound
  rowCode := C047_rowCode
  columnCode := C047_columnCode
  row_binding := C047_row_binding
  column_binding := C047_column_binding

def C050_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1754786285139
  | 1 => 554460559371
  | 2 => 850573694747
  | 3 => 309294531234
  | 4 => 1327681799315
  | 5 => 1676300629251
  | 6 => 407487244
  | 7 => 657283233380
  | 8 => 1332551451787
  | 9 => 19655411281
  | 10 => 2236882093323
  | 11 => 1196203319904
  | 12 => 1671219525825
  | 13 => 236366373449
  | _ => 0

def C050_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20361641397721389680106605314819
  | 1 => 20283648762080243640524110758146
  | 2 => 20520408416666896399230986092545
  | 3 => 20599634170774397741869576684547
  | 4 => 40803122683755459784271720416004
  | 5 => 20600560207970741913530302267651
  | 6 => 40882046192240598016711542768386
  | 7 => 81367946726798827899592850342659
  | 8 => 317841119290586383229328162817
  | 9 => 20520096518490908534861182599938
  | 10 => 81447173670924308521493997814786
  | 11 => 61006618436216643872395477843972
  | 12 => 60847538296020244906738597494785
  | 13 => 238308293302679710483362152707
  | _ => 0

def C050_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61005998266715771260405941534979
  | 1 => 60926461823358317277854637752321
  | 2 => 61086154870055434077000496776193
  | 3 => 40882352036305933408352805848064
  | 4 => 61006306523873268610515597394690
  | 5 => 60848469183068592301239980720131
  | 6 => 81210105745031001870137246613504
  | 7 => 81446864190691905942602054369537
  | 8 => 60927078361395898326201219089154
  | 9 => 20441179059412502753779476725760
  | 10 => 60927697331360489575253245427716
  | 11 => 317223353511290875948763906306
  | 12 => 20283342908625588421785978798083
  | 13 => 20361948469564900672144039674624
  | _ => 0

def C050_digit (i j : Fin 14) : ℕ := packedDigit 3 (C050_lowColumnCode j) i.val

private theorem C050_bound_00 : ∀ j : Fin 14, C050_digit 0 j < 5 := by decide +kernel

private theorem C050_bound_01 : ∀ j : Fin 14, C050_digit 1 j < 5 := by decide +kernel

private theorem C050_bound_02 : ∀ j : Fin 14, C050_digit 2 j < 5 := by decide +kernel

private theorem C050_bound_03 : ∀ j : Fin 14, C050_digit 3 j < 5 := by decide +kernel

private theorem C050_bound_04 : ∀ j : Fin 14, C050_digit 4 j < 5 := by decide +kernel

private theorem C050_bound_05 : ∀ j : Fin 14, C050_digit 5 j < 5 := by decide +kernel

private theorem C050_bound_06 : ∀ j : Fin 14, C050_digit 6 j < 5 := by decide +kernel

private theorem C050_bound_07 : ∀ j : Fin 14, C050_digit 7 j < 5 := by decide +kernel

private theorem C050_bound_08 : ∀ j : Fin 14, C050_digit 8 j < 5 := by decide +kernel

private theorem C050_bound_09 : ∀ j : Fin 14, C050_digit 9 j < 5 := by decide +kernel

private theorem C050_bound_10 : ∀ j : Fin 14, C050_digit 10 j < 5 := by decide +kernel

private theorem C050_bound_11 : ∀ j : Fin 14, C050_digit 11 j < 5 := by decide +kernel

private theorem C050_bound_12 : ∀ j : Fin 14, C050_digit 12 j < 5 := by decide +kernel

private theorem C050_bound_13 : ∀ j : Fin 14, C050_digit 13 j < 5 := by decide +kernel

theorem C050_bound : ∀ i j : Fin 14, C050_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C050_bound_00 j
  · exact C050_bound_01 j
  · exact C050_bound_02 j
  · exact C050_bound_03 j
  · exact C050_bound_04 j
  · exact C050_bound_05 j
  · exact C050_bound_06 j
  · exact C050_bound_07 j
  · exact C050_bound_08 j
  · exact C050_bound_09 j
  · exact C050_bound_10 j
  · exact C050_bound_11 j
  · exact C050_bound_12 j
  · exact C050_bound_13 j

private theorem C050_row_00 : pack 256 (C050_digit 0)=C050_rowCode 0 := by decide +kernel

private theorem C050_row_01 : pack 256 (C050_digit 1)=C050_rowCode 1 := by decide +kernel

private theorem C050_row_02 : pack 256 (C050_digit 2)=C050_rowCode 2 := by decide +kernel

private theorem C050_row_03 : pack 256 (C050_digit 3)=C050_rowCode 3 := by decide +kernel

private theorem C050_row_04 : pack 256 (C050_digit 4)=C050_rowCode 4 := by decide +kernel

private theorem C050_row_05 : pack 256 (C050_digit 5)=C050_rowCode 5 := by decide +kernel

private theorem C050_row_06 : pack 256 (C050_digit 6)=C050_rowCode 6 := by decide +kernel

private theorem C050_row_07 : pack 256 (C050_digit 7)=C050_rowCode 7 := by decide +kernel

private theorem C050_row_08 : pack 256 (C050_digit 8)=C050_rowCode 8 := by decide +kernel

private theorem C050_row_09 : pack 256 (C050_digit 9)=C050_rowCode 9 := by decide +kernel

private theorem C050_row_10 : pack 256 (C050_digit 10)=C050_rowCode 10 := by decide +kernel

private theorem C050_row_11 : pack 256 (C050_digit 11)=C050_rowCode 11 := by decide +kernel

private theorem C050_row_12 : pack 256 (C050_digit 12)=C050_rowCode 12 := by decide +kernel

private theorem C050_row_13 : pack 256 (C050_digit 13)=C050_rowCode 13 := by decide +kernel

theorem C050_row_binding : ∀ i : Fin 14, pack 256 (C050_digit i)=C050_rowCode i := by
  intro i
  fin_cases i
  · exact C050_row_00
  · exact C050_row_01
  · exact C050_row_02
  · exact C050_row_03
  · exact C050_row_04
  · exact C050_row_05
  · exact C050_row_06
  · exact C050_row_07
  · exact C050_row_08
  · exact C050_row_09
  · exact C050_row_10
  · exact C050_row_11
  · exact C050_row_12
  · exact C050_row_13

private theorem C050_column_00 : reversePack 256 (fun j : Fin 14 => C050_digit j 0)=C050_columnCode 0 := by decide +kernel

private theorem C050_column_01 : reversePack 256 (fun j : Fin 14 => C050_digit j 1)=C050_columnCode 1 := by decide +kernel

private theorem C050_column_02 : reversePack 256 (fun j : Fin 14 => C050_digit j 2)=C050_columnCode 2 := by decide +kernel

private theorem C050_column_03 : reversePack 256 (fun j : Fin 14 => C050_digit j 3)=C050_columnCode 3 := by decide +kernel

private theorem C050_column_04 : reversePack 256 (fun j : Fin 14 => C050_digit j 4)=C050_columnCode 4 := by decide +kernel

private theorem C050_column_05 : reversePack 256 (fun j : Fin 14 => C050_digit j 5)=C050_columnCode 5 := by decide +kernel

private theorem C050_column_06 : reversePack 256 (fun j : Fin 14 => C050_digit j 6)=C050_columnCode 6 := by decide +kernel

private theorem C050_column_07 : reversePack 256 (fun j : Fin 14 => C050_digit j 7)=C050_columnCode 7 := by decide +kernel

private theorem C050_column_08 : reversePack 256 (fun j : Fin 14 => C050_digit j 8)=C050_columnCode 8 := by decide +kernel

private theorem C050_column_09 : reversePack 256 (fun j : Fin 14 => C050_digit j 9)=C050_columnCode 9 := by decide +kernel

private theorem C050_column_10 : reversePack 256 (fun j : Fin 14 => C050_digit j 10)=C050_columnCode 10 := by decide +kernel

private theorem C050_column_11 : reversePack 256 (fun j : Fin 14 => C050_digit j 11)=C050_columnCode 11 := by decide +kernel

private theorem C050_column_12 : reversePack 256 (fun j : Fin 14 => C050_digit j 12)=C050_columnCode 12 := by decide +kernel

private theorem C050_column_13 : reversePack 256 (fun j : Fin 14 => C050_digit j 13)=C050_columnCode 13 := by decide +kernel

theorem C050_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C050_digit j i)=C050_columnCode i := by
  intro i
  fin_cases i
  · exact C050_column_00
  · exact C050_column_01
  · exact C050_column_02
  · exact C050_column_03
  · exact C050_column_04
  · exact C050_column_05
  · exact C050_column_06
  · exact C050_column_07
  · exact C050_column_08
  · exact C050_column_09
  · exact C050_column_10
  · exact C050_column_11
  · exact C050_column_12
  · exact C050_column_13

def C050_data : PackedData 14 5 256 where
  raw := C050_digit
  digit_lt := C050_bound
  rowCode := C050_rowCode
  columnCode := C050_columnCode
  row_binding := C050_row_binding
  column_binding := C050_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches05

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches06
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C051_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2424576786712
  | 1 => 1652526748697
  | 2 => 1662341750796
  | 3 => 1675360474636
  | 4 => 240524604059
  | 5 => 760233436931
  | 6 => 636066277404
  | 7 => 766004200065
  | 8 => 1868518691018
  | 9 => 561909109452
  | 10 => 11816546466
  | 11 => 285016666817
  | 12 => 630607360012
  | 13 => 1687436009538
  | _ => 0

def C051_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40882043779148291379027184451840
  | 1 => 79233002958356867491429417731
  | 2 => 20283340490755357488836551639044
  | 3 => 309489732261014735194948096
  | 4 => 40803435781393870531874066137348
  | 5 => 81209490387584753032839758610947
  | 6 => 20283652384135191609268343275778
  | 7 => 79849564608203239812881318400
  | 8 => 61086151257500414631364303979012
  | 9 => 81289023204128071133202344902656
  | 10 => 61085226424526042960474493158146
  | 11 => 81209177275797472840585024962562
  | 12 => 80466102609106407658082009091
  | 13 => 60926456978247054664694648472324
  | _ => 0

def C051_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 238922446527028676341396538116
  | 1 => 20520096513805435259746361802755
  | 2 => 81208866586639610656857604030467
  | 3 => 81208870208620843983990834790403
  | 4 => 61085533491684153858717714219776
  | 5 => 60848470387272117769865256764161
  | 6 => 81367327747334380746885837226241
  | 7 => 20283029782615724433513004466945
  | 8 => 40644975829587955354058952344323
  | 9 => 81209796245817115816586907811841
  | 10 => 40882350841621216106636057313280
  | 11 => 20283339281811235808276008469504
  | 12 => 81208866591306492510847346213121
  | 13 => 40565128701831754195907159261187
  | _ => 0

def C051_digit (i j : Fin 14) : ℕ := packedDigit 3 (C051_lowColumnCode j) i.val

private theorem C051_bound_00 : ∀ j : Fin 14, C051_digit 0 j < 5 := by decide +kernel

private theorem C051_bound_01 : ∀ j : Fin 14, C051_digit 1 j < 5 := by decide +kernel

private theorem C051_bound_02 : ∀ j : Fin 14, C051_digit 2 j < 5 := by decide +kernel

private theorem C051_bound_03 : ∀ j : Fin 14, C051_digit 3 j < 5 := by decide +kernel

private theorem C051_bound_04 : ∀ j : Fin 14, C051_digit 4 j < 5 := by decide +kernel

private theorem C051_bound_05 : ∀ j : Fin 14, C051_digit 5 j < 5 := by decide +kernel

private theorem C051_bound_06 : ∀ j : Fin 14, C051_digit 6 j < 5 := by decide +kernel

private theorem C051_bound_07 : ∀ j : Fin 14, C051_digit 7 j < 5 := by decide +kernel

private theorem C051_bound_08 : ∀ j : Fin 14, C051_digit 8 j < 5 := by decide +kernel

private theorem C051_bound_09 : ∀ j : Fin 14, C051_digit 9 j < 5 := by decide +kernel

private theorem C051_bound_10 : ∀ j : Fin 14, C051_digit 10 j < 5 := by decide +kernel

private theorem C051_bound_11 : ∀ j : Fin 14, C051_digit 11 j < 5 := by decide +kernel

private theorem C051_bound_12 : ∀ j : Fin 14, C051_digit 12 j < 5 := by decide +kernel

private theorem C051_bound_13 : ∀ j : Fin 14, C051_digit 13 j < 5 := by decide +kernel

theorem C051_bound : ∀ i j : Fin 14, C051_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C051_bound_00 j
  · exact C051_bound_01 j
  · exact C051_bound_02 j
  · exact C051_bound_03 j
  · exact C051_bound_04 j
  · exact C051_bound_05 j
  · exact C051_bound_06 j
  · exact C051_bound_07 j
  · exact C051_bound_08 j
  · exact C051_bound_09 j
  · exact C051_bound_10 j
  · exact C051_bound_11 j
  · exact C051_bound_12 j
  · exact C051_bound_13 j

private theorem C051_row_00 : pack 256 (C051_digit 0)=C051_rowCode 0 := by decide +kernel

private theorem C051_row_01 : pack 256 (C051_digit 1)=C051_rowCode 1 := by decide +kernel

private theorem C051_row_02 : pack 256 (C051_digit 2)=C051_rowCode 2 := by decide +kernel

private theorem C051_row_03 : pack 256 (C051_digit 3)=C051_rowCode 3 := by decide +kernel

private theorem C051_row_04 : pack 256 (C051_digit 4)=C051_rowCode 4 := by decide +kernel

private theorem C051_row_05 : pack 256 (C051_digit 5)=C051_rowCode 5 := by decide +kernel

private theorem C051_row_06 : pack 256 (C051_digit 6)=C051_rowCode 6 := by decide +kernel

private theorem C051_row_07 : pack 256 (C051_digit 7)=C051_rowCode 7 := by decide +kernel

private theorem C051_row_08 : pack 256 (C051_digit 8)=C051_rowCode 8 := by decide +kernel

private theorem C051_row_09 : pack 256 (C051_digit 9)=C051_rowCode 9 := by decide +kernel

private theorem C051_row_10 : pack 256 (C051_digit 10)=C051_rowCode 10 := by decide +kernel

private theorem C051_row_11 : pack 256 (C051_digit 11)=C051_rowCode 11 := by decide +kernel

private theorem C051_row_12 : pack 256 (C051_digit 12)=C051_rowCode 12 := by decide +kernel

private theorem C051_row_13 : pack 256 (C051_digit 13)=C051_rowCode 13 := by decide +kernel

theorem C051_row_binding : ∀ i : Fin 14, pack 256 (C051_digit i)=C051_rowCode i := by
  intro i
  fin_cases i
  · exact C051_row_00
  · exact C051_row_01
  · exact C051_row_02
  · exact C051_row_03
  · exact C051_row_04
  · exact C051_row_05
  · exact C051_row_06
  · exact C051_row_07
  · exact C051_row_08
  · exact C051_row_09
  · exact C051_row_10
  · exact C051_row_11
  · exact C051_row_12
  · exact C051_row_13

private theorem C051_column_00 : reversePack 256 (fun j : Fin 14 => C051_digit j 0)=C051_columnCode 0 := by decide +kernel

private theorem C051_column_01 : reversePack 256 (fun j : Fin 14 => C051_digit j 1)=C051_columnCode 1 := by decide +kernel

private theorem C051_column_02 : reversePack 256 (fun j : Fin 14 => C051_digit j 2)=C051_columnCode 2 := by decide +kernel

private theorem C051_column_03 : reversePack 256 (fun j : Fin 14 => C051_digit j 3)=C051_columnCode 3 := by decide +kernel

private theorem C051_column_04 : reversePack 256 (fun j : Fin 14 => C051_digit j 4)=C051_columnCode 4 := by decide +kernel

private theorem C051_column_05 : reversePack 256 (fun j : Fin 14 => C051_digit j 5)=C051_columnCode 5 := by decide +kernel

private theorem C051_column_06 : reversePack 256 (fun j : Fin 14 => C051_digit j 6)=C051_columnCode 6 := by decide +kernel

private theorem C051_column_07 : reversePack 256 (fun j : Fin 14 => C051_digit j 7)=C051_columnCode 7 := by decide +kernel

private theorem C051_column_08 : reversePack 256 (fun j : Fin 14 => C051_digit j 8)=C051_columnCode 8 := by decide +kernel

private theorem C051_column_09 : reversePack 256 (fun j : Fin 14 => C051_digit j 9)=C051_columnCode 9 := by decide +kernel

private theorem C051_column_10 : reversePack 256 (fun j : Fin 14 => C051_digit j 10)=C051_columnCode 10 := by decide +kernel

private theorem C051_column_11 : reversePack 256 (fun j : Fin 14 => C051_digit j 11)=C051_columnCode 11 := by decide +kernel

private theorem C051_column_12 : reversePack 256 (fun j : Fin 14 => C051_digit j 12)=C051_columnCode 12 := by decide +kernel

private theorem C051_column_13 : reversePack 256 (fun j : Fin 14 => C051_digit j 13)=C051_columnCode 13 := by decide +kernel

theorem C051_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C051_digit j i)=C051_columnCode i := by
  intro i
  fin_cases i
  · exact C051_column_00
  · exact C051_column_01
  · exact C051_column_02
  · exact C051_column_03
  · exact C051_column_04
  · exact C051_column_05
  · exact C051_column_06
  · exact C051_column_07
  · exact C051_column_08
  · exact C051_column_09
  · exact C051_column_10
  · exact C051_column_11
  · exact C051_column_12
  · exact C051_column_13

def C051_data : PackedData 14 5 256 where
  raw := C051_digit
  digit_lt := C051_bound
  rowCode := C051_rowCode
  columnCode := C051_columnCode
  row_binding := C051_row_binding
  column_binding := C051_column_binding

def C052_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 225939329745
  | 1 => 1746307457124
  | 2 => 89144209474
  | 3 => 1867430892249
  | 4 => 166741248225
  | 5 => 783351550154
  | 6 => 87427155740
  | 7 => 2235668968668
  | 8 => 781844615964
  | 9 => 1951262312659
  | 10 => 2224997315276
  | 11 => 11965411457
  | 12 => 1962960077451
  | 13 => 1925798200320
  | _ => 0

def C052_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 237998822497068599749222990849
  | 1 => 79229380940374168506923484162
  | 2 => 159078936066733936109326237955
  | 3 => 40644048597651482435299714269185
  | 4 => 317844731882643147423226200577
  | 5 => 20521023755223678459534075036161
  | 6 => 20442107509737830875212890112514
  | 7 => 81446861768118044066399066980352
  | 8 => 40644361690549152580879285026819
  | 9 => 81209177280519839609319069844227
  | 10 => 20600250713460702690172746269186
  | 11 => 317225776067066016798030824194
  | 12 => 81446551083608545494645042381059
  | 13 => 61084918148386917167297443398400
  | _ => 0

def C052_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20441795597376440094412572328704
  | 1 => 81446860559155330960319609766147
  | 2 => 40565128706498853346358440624384
  | 3 => 20521023759946117847712616481539
  | 4 => 20600255544497027801155113255424
  | 5 => 40644975829569508608898565866241
  | 6 => 81368564468984953910493358194944
  | 7 => 81368253789234571472744797700100
  | 8 => 81368562055911022520018059592449
  | 9 => 61006618426716499176492389041155
  | 10 => 81209796255261992334559975505924
  | 11 => 20283028587894041307869750558720
  | 12 => 60927077171359689320093488251907
  | 13 => 2417870159159042223637507
  | _ => 0

def C052_digit (i j : Fin 14) : ℕ := packedDigit 3 (C052_lowColumnCode j) i.val

private theorem C052_bound_00 : ∀ j : Fin 14, C052_digit 0 j < 5 := by decide +kernel

private theorem C052_bound_01 : ∀ j : Fin 14, C052_digit 1 j < 5 := by decide +kernel

private theorem C052_bound_02 : ∀ j : Fin 14, C052_digit 2 j < 5 := by decide +kernel

private theorem C052_bound_03 : ∀ j : Fin 14, C052_digit 3 j < 5 := by decide +kernel

private theorem C052_bound_04 : ∀ j : Fin 14, C052_digit 4 j < 5 := by decide +kernel

private theorem C052_bound_05 : ∀ j : Fin 14, C052_digit 5 j < 5 := by decide +kernel

private theorem C052_bound_06 : ∀ j : Fin 14, C052_digit 6 j < 5 := by decide +kernel

private theorem C052_bound_07 : ∀ j : Fin 14, C052_digit 7 j < 5 := by decide +kernel

private theorem C052_bound_08 : ∀ j : Fin 14, C052_digit 8 j < 5 := by decide +kernel

private theorem C052_bound_09 : ∀ j : Fin 14, C052_digit 9 j < 5 := by decide +kernel

private theorem C052_bound_10 : ∀ j : Fin 14, C052_digit 10 j < 5 := by decide +kernel

private theorem C052_bound_11 : ∀ j : Fin 14, C052_digit 11 j < 5 := by decide +kernel

private theorem C052_bound_12 : ∀ j : Fin 14, C052_digit 12 j < 5 := by decide +kernel

private theorem C052_bound_13 : ∀ j : Fin 14, C052_digit 13 j < 5 := by decide +kernel

theorem C052_bound : ∀ i j : Fin 14, C052_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C052_bound_00 j
  · exact C052_bound_01 j
  · exact C052_bound_02 j
  · exact C052_bound_03 j
  · exact C052_bound_04 j
  · exact C052_bound_05 j
  · exact C052_bound_06 j
  · exact C052_bound_07 j
  · exact C052_bound_08 j
  · exact C052_bound_09 j
  · exact C052_bound_10 j
  · exact C052_bound_11 j
  · exact C052_bound_12 j
  · exact C052_bound_13 j

private theorem C052_row_00 : pack 256 (C052_digit 0)=C052_rowCode 0 := by decide +kernel

private theorem C052_row_01 : pack 256 (C052_digit 1)=C052_rowCode 1 := by decide +kernel

private theorem C052_row_02 : pack 256 (C052_digit 2)=C052_rowCode 2 := by decide +kernel

private theorem C052_row_03 : pack 256 (C052_digit 3)=C052_rowCode 3 := by decide +kernel

private theorem C052_row_04 : pack 256 (C052_digit 4)=C052_rowCode 4 := by decide +kernel

private theorem C052_row_05 : pack 256 (C052_digit 5)=C052_rowCode 5 := by decide +kernel

private theorem C052_row_06 : pack 256 (C052_digit 6)=C052_rowCode 6 := by decide +kernel

private theorem C052_row_07 : pack 256 (C052_digit 7)=C052_rowCode 7 := by decide +kernel

private theorem C052_row_08 : pack 256 (C052_digit 8)=C052_rowCode 8 := by decide +kernel

private theorem C052_row_09 : pack 256 (C052_digit 9)=C052_rowCode 9 := by decide +kernel

private theorem C052_row_10 : pack 256 (C052_digit 10)=C052_rowCode 10 := by decide +kernel

private theorem C052_row_11 : pack 256 (C052_digit 11)=C052_rowCode 11 := by decide +kernel

private theorem C052_row_12 : pack 256 (C052_digit 12)=C052_rowCode 12 := by decide +kernel

private theorem C052_row_13 : pack 256 (C052_digit 13)=C052_rowCode 13 := by decide +kernel

theorem C052_row_binding : ∀ i : Fin 14, pack 256 (C052_digit i)=C052_rowCode i := by
  intro i
  fin_cases i
  · exact C052_row_00
  · exact C052_row_01
  · exact C052_row_02
  · exact C052_row_03
  · exact C052_row_04
  · exact C052_row_05
  · exact C052_row_06
  · exact C052_row_07
  · exact C052_row_08
  · exact C052_row_09
  · exact C052_row_10
  · exact C052_row_11
  · exact C052_row_12
  · exact C052_row_13

private theorem C052_column_00 : reversePack 256 (fun j : Fin 14 => C052_digit j 0)=C052_columnCode 0 := by decide +kernel

private theorem C052_column_01 : reversePack 256 (fun j : Fin 14 => C052_digit j 1)=C052_columnCode 1 := by decide +kernel

private theorem C052_column_02 : reversePack 256 (fun j : Fin 14 => C052_digit j 2)=C052_columnCode 2 := by decide +kernel

private theorem C052_column_03 : reversePack 256 (fun j : Fin 14 => C052_digit j 3)=C052_columnCode 3 := by decide +kernel

private theorem C052_column_04 : reversePack 256 (fun j : Fin 14 => C052_digit j 4)=C052_columnCode 4 := by decide +kernel

private theorem C052_column_05 : reversePack 256 (fun j : Fin 14 => C052_digit j 5)=C052_columnCode 5 := by decide +kernel

private theorem C052_column_06 : reversePack 256 (fun j : Fin 14 => C052_digit j 6)=C052_columnCode 6 := by decide +kernel

private theorem C052_column_07 : reversePack 256 (fun j : Fin 14 => C052_digit j 7)=C052_columnCode 7 := by decide +kernel

private theorem C052_column_08 : reversePack 256 (fun j : Fin 14 => C052_digit j 8)=C052_columnCode 8 := by decide +kernel

private theorem C052_column_09 : reversePack 256 (fun j : Fin 14 => C052_digit j 9)=C052_columnCode 9 := by decide +kernel

private theorem C052_column_10 : reversePack 256 (fun j : Fin 14 => C052_digit j 10)=C052_columnCode 10 := by decide +kernel

private theorem C052_column_11 : reversePack 256 (fun j : Fin 14 => C052_digit j 11)=C052_columnCode 11 := by decide +kernel

private theorem C052_column_12 : reversePack 256 (fun j : Fin 14 => C052_digit j 12)=C052_columnCode 12 := by decide +kernel

private theorem C052_column_13 : reversePack 256 (fun j : Fin 14 => C052_digit j 13)=C052_columnCode 13 := by decide +kernel

theorem C052_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C052_digit j i)=C052_columnCode i := by
  intro i
  fin_cases i
  · exact C052_column_00
  · exact C052_column_01
  · exact C052_column_02
  · exact C052_column_03
  · exact C052_column_04
  · exact C052_column_05
  · exact C052_column_06
  · exact C052_column_07
  · exact C052_column_08
  · exact C052_column_09
  · exact C052_column_10
  · exact C052_column_11
  · exact C052_column_12
  · exact C052_column_13

def C052_data : PackedData 14 5 256 where
  raw := C052_digit
  digit_lt := C052_bound
  rowCode := C052_rowCode
  columnCode := C052_columnCode
  row_binding := C052_row_binding
  column_binding := C052_column_binding

def C054_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1953193332760
  | 1 => 1375674140176
  | 2 => 106846495844
  | 3 => 2375402406560
  | 4 => 1169374450778
  | 5 => 656610037964
  | 6 => 554194487442
  | 7 => 1893275275362
  | 8 => 1808584775177
  | 9 => 689497801754
  | 10 => 687786473699
  | 11 => 618947188760
  | 12 => 704952468003
  | 13 => 2492443002625
  | _ => 0

def C054_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20520097727435246672973073219584
  | 1 => 317845954975634831218263196163
  | 2 => 81129642041384213163523384082432
  | 3 => 60927699758711913772095828525824
  | 4 => 313111805800117627777056769
  | 5 => 81288405447793291297394259919618
  | 6 => 61164142674715596077840097018881
  | 7 => 20520406003500658102698449830915
  | 8 => 20442107500219309807283115918339
  | 9 => 40882665152870991808143458304256
  | 10 => 20282409613170407667966297702659
  | 11 => 40723275532369051246003275169795
  | 12 => 81288406651978513573075830768644
  | 13 => 81209177275834510163536481616387
  | _ => 0

def C054_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 237684492302125889115249640451
  | 1 => 158459951861617111974157485058
  | 2 => 81446862976970149884928796655872
  | 3 => 317532847892057645321587786244
  | 4 => 40802815602503820237633769963778
  | 5 => 81209795036946563528869948948737
  | 6 => 40723899356962992703568449896449
  | 7 => 40882041347092586026215688897283
  | 8 => 20361641397721316493314159149571
  | 9 => 40802506112753185943802443989505
  | 10 => 61165074765930429932481154122241
  | 11 => 237689327986884984126593564929
  | 12 => 61164142669975070802009808568833
  | 13 => 20283651170542418079769721701380
  | _ => 0

def C054_digit (i j : Fin 14) : ℕ := packedDigit 3 (C054_lowColumnCode j) i.val

private theorem C054_bound_00 : ∀ j : Fin 14, C054_digit 0 j < 5 := by decide +kernel

private theorem C054_bound_01 : ∀ j : Fin 14, C054_digit 1 j < 5 := by decide +kernel

private theorem C054_bound_02 : ∀ j : Fin 14, C054_digit 2 j < 5 := by decide +kernel

private theorem C054_bound_03 : ∀ j : Fin 14, C054_digit 3 j < 5 := by decide +kernel

private theorem C054_bound_04 : ∀ j : Fin 14, C054_digit 4 j < 5 := by decide +kernel

private theorem C054_bound_05 : ∀ j : Fin 14, C054_digit 5 j < 5 := by decide +kernel

private theorem C054_bound_06 : ∀ j : Fin 14, C054_digit 6 j < 5 := by decide +kernel

private theorem C054_bound_07 : ∀ j : Fin 14, C054_digit 7 j < 5 := by decide +kernel

private theorem C054_bound_08 : ∀ j : Fin 14, C054_digit 8 j < 5 := by decide +kernel

private theorem C054_bound_09 : ∀ j : Fin 14, C054_digit 9 j < 5 := by decide +kernel

private theorem C054_bound_10 : ∀ j : Fin 14, C054_digit 10 j < 5 := by decide +kernel

private theorem C054_bound_11 : ∀ j : Fin 14, C054_digit 11 j < 5 := by decide +kernel

private theorem C054_bound_12 : ∀ j : Fin 14, C054_digit 12 j < 5 := by decide +kernel

private theorem C054_bound_13 : ∀ j : Fin 14, C054_digit 13 j < 5 := by decide +kernel

theorem C054_bound : ∀ i j : Fin 14, C054_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C054_bound_00 j
  · exact C054_bound_01 j
  · exact C054_bound_02 j
  · exact C054_bound_03 j
  · exact C054_bound_04 j
  · exact C054_bound_05 j
  · exact C054_bound_06 j
  · exact C054_bound_07 j
  · exact C054_bound_08 j
  · exact C054_bound_09 j
  · exact C054_bound_10 j
  · exact C054_bound_11 j
  · exact C054_bound_12 j
  · exact C054_bound_13 j

private theorem C054_row_00 : pack 256 (C054_digit 0)=C054_rowCode 0 := by decide +kernel

private theorem C054_row_01 : pack 256 (C054_digit 1)=C054_rowCode 1 := by decide +kernel

private theorem C054_row_02 : pack 256 (C054_digit 2)=C054_rowCode 2 := by decide +kernel

private theorem C054_row_03 : pack 256 (C054_digit 3)=C054_rowCode 3 := by decide +kernel

private theorem C054_row_04 : pack 256 (C054_digit 4)=C054_rowCode 4 := by decide +kernel

private theorem C054_row_05 : pack 256 (C054_digit 5)=C054_rowCode 5 := by decide +kernel

private theorem C054_row_06 : pack 256 (C054_digit 6)=C054_rowCode 6 := by decide +kernel

private theorem C054_row_07 : pack 256 (C054_digit 7)=C054_rowCode 7 := by decide +kernel

private theorem C054_row_08 : pack 256 (C054_digit 8)=C054_rowCode 8 := by decide +kernel

private theorem C054_row_09 : pack 256 (C054_digit 9)=C054_rowCode 9 := by decide +kernel

private theorem C054_row_10 : pack 256 (C054_digit 10)=C054_rowCode 10 := by decide +kernel

private theorem C054_row_11 : pack 256 (C054_digit 11)=C054_rowCode 11 := by decide +kernel

private theorem C054_row_12 : pack 256 (C054_digit 12)=C054_rowCode 12 := by decide +kernel

private theorem C054_row_13 : pack 256 (C054_digit 13)=C054_rowCode 13 := by decide +kernel

theorem C054_row_binding : ∀ i : Fin 14, pack 256 (C054_digit i)=C054_rowCode i := by
  intro i
  fin_cases i
  · exact C054_row_00
  · exact C054_row_01
  · exact C054_row_02
  · exact C054_row_03
  · exact C054_row_04
  · exact C054_row_05
  · exact C054_row_06
  · exact C054_row_07
  · exact C054_row_08
  · exact C054_row_09
  · exact C054_row_10
  · exact C054_row_11
  · exact C054_row_12
  · exact C054_row_13

private theorem C054_column_00 : reversePack 256 (fun j : Fin 14 => C054_digit j 0)=C054_columnCode 0 := by decide +kernel

private theorem C054_column_01 : reversePack 256 (fun j : Fin 14 => C054_digit j 1)=C054_columnCode 1 := by decide +kernel

private theorem C054_column_02 : reversePack 256 (fun j : Fin 14 => C054_digit j 2)=C054_columnCode 2 := by decide +kernel

private theorem C054_column_03 : reversePack 256 (fun j : Fin 14 => C054_digit j 3)=C054_columnCode 3 := by decide +kernel

private theorem C054_column_04 : reversePack 256 (fun j : Fin 14 => C054_digit j 4)=C054_columnCode 4 := by decide +kernel

private theorem C054_column_05 : reversePack 256 (fun j : Fin 14 => C054_digit j 5)=C054_columnCode 5 := by decide +kernel

private theorem C054_column_06 : reversePack 256 (fun j : Fin 14 => C054_digit j 6)=C054_columnCode 6 := by decide +kernel

private theorem C054_column_07 : reversePack 256 (fun j : Fin 14 => C054_digit j 7)=C054_columnCode 7 := by decide +kernel

private theorem C054_column_08 : reversePack 256 (fun j : Fin 14 => C054_digit j 8)=C054_columnCode 8 := by decide +kernel

private theorem C054_column_09 : reversePack 256 (fun j : Fin 14 => C054_digit j 9)=C054_columnCode 9 := by decide +kernel

private theorem C054_column_10 : reversePack 256 (fun j : Fin 14 => C054_digit j 10)=C054_columnCode 10 := by decide +kernel

private theorem C054_column_11 : reversePack 256 (fun j : Fin 14 => C054_digit j 11)=C054_columnCode 11 := by decide +kernel

private theorem C054_column_12 : reversePack 256 (fun j : Fin 14 => C054_digit j 12)=C054_columnCode 12 := by decide +kernel

private theorem C054_column_13 : reversePack 256 (fun j : Fin 14 => C054_digit j 13)=C054_columnCode 13 := by decide +kernel

theorem C054_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C054_digit j i)=C054_columnCode i := by
  intro i
  fin_cases i
  · exact C054_column_00
  · exact C054_column_01
  · exact C054_column_02
  · exact C054_column_03
  · exact C054_column_04
  · exact C054_column_05
  · exact C054_column_06
  · exact C054_column_07
  · exact C054_column_08
  · exact C054_column_09
  · exact C054_column_10
  · exact C054_column_11
  · exact C054_column_12
  · exact C054_column_13

def C054_data : PackedData 14 5 256 where
  raw := C054_digit
  digit_lt := C054_bound
  rowCode := C054_rowCode
  columnCode := C054_columnCode
  row_binding := C054_row_binding
  column_binding := C054_column_binding

def C056_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1412262282896
  | 1 => 1924418877017
  | 2 => 1258744809233
  | 3 => 833767744227
  | 4 => 860134586073
  | 5 => 1857615956176
  | 6 => 724965622795
  | 7 => 309313685779
  | 8 => 209656546332
  | 9 => 1668111210720
  | 10 => 709225678619
  | 11 => 2354184340001
  | 12 => 1881673842841
  | 13 => 2432498286876
  | _ => 0

def C056_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81209179688982230215845025480960
  | 1 => 61086154884259499071359546426114
  | 2 => 81288099589505876511789349601538
  | 3 => 313130713928406319302378243
  | 4 => 81447789009425679139696795452164
  | 5 => 81130878781979233608032007160576
  | 6 => 81130877577739031382593366000385
  | 7 => 20599942437450632335976736752131
  | 8 => 81446552287756947186418576457729
  | 9 => 61086156093166727824515027567106
  | 10 => 20282414444132656444182972596227
  | 11 => 61085534695814108526050730442756
  | 12 => 61085534686424715232881200464900
  | 13 => 81368562065281679436860469936898
  | _ => 0

def C056_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 159078940715169043817762653186
  | 1 => 20520407217204400042254853473283
  | 2 => 20442107495552427674013158998530
  | 3 => 61165071134486089231309631194113
  | 4 => 20521026187168557826422618719233
  | 5 => 159389615835203388491838784259
  | 6 => 60926459391376543867543761453569
  | 7 => 61006927930615714962785050035200
  | 8 => 81367325320038008551883952620288
  | 9 => 317845945549276272686935441411
  | 10 => 61086154865351514337118001431041
  | 11 => 20599323481598089090067305988612
  | 12 => 20520713080103573188654752006915
  | 13 => 81368560861152301512880031990532
  | _ => 0

def C056_digit (i j : Fin 14) : ℕ := packedDigit 3 (C056_lowColumnCode j) i.val

private theorem C056_bound_00 : ∀ j : Fin 14, C056_digit 0 j < 5 := by decide +kernel

private theorem C056_bound_01 : ∀ j : Fin 14, C056_digit 1 j < 5 := by decide +kernel

private theorem C056_bound_02 : ∀ j : Fin 14, C056_digit 2 j < 5 := by decide +kernel

private theorem C056_bound_03 : ∀ j : Fin 14, C056_digit 3 j < 5 := by decide +kernel

private theorem C056_bound_04 : ∀ j : Fin 14, C056_digit 4 j < 5 := by decide +kernel

private theorem C056_bound_05 : ∀ j : Fin 14, C056_digit 5 j < 5 := by decide +kernel

private theorem C056_bound_06 : ∀ j : Fin 14, C056_digit 6 j < 5 := by decide +kernel

private theorem C056_bound_07 : ∀ j : Fin 14, C056_digit 7 j < 5 := by decide +kernel

private theorem C056_bound_08 : ∀ j : Fin 14, C056_digit 8 j < 5 := by decide +kernel

private theorem C056_bound_09 : ∀ j : Fin 14, C056_digit 9 j < 5 := by decide +kernel

private theorem C056_bound_10 : ∀ j : Fin 14, C056_digit 10 j < 5 := by decide +kernel

private theorem C056_bound_11 : ∀ j : Fin 14, C056_digit 11 j < 5 := by decide +kernel

private theorem C056_bound_12 : ∀ j : Fin 14, C056_digit 12 j < 5 := by decide +kernel

private theorem C056_bound_13 : ∀ j : Fin 14, C056_digit 13 j < 5 := by decide +kernel

theorem C056_bound : ∀ i j : Fin 14, C056_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C056_bound_00 j
  · exact C056_bound_01 j
  · exact C056_bound_02 j
  · exact C056_bound_03 j
  · exact C056_bound_04 j
  · exact C056_bound_05 j
  · exact C056_bound_06 j
  · exact C056_bound_07 j
  · exact C056_bound_08 j
  · exact C056_bound_09 j
  · exact C056_bound_10 j
  · exact C056_bound_11 j
  · exact C056_bound_12 j
  · exact C056_bound_13 j

private theorem C056_row_00 : pack 256 (C056_digit 0)=C056_rowCode 0 := by decide +kernel

private theorem C056_row_01 : pack 256 (C056_digit 1)=C056_rowCode 1 := by decide +kernel

private theorem C056_row_02 : pack 256 (C056_digit 2)=C056_rowCode 2 := by decide +kernel

private theorem C056_row_03 : pack 256 (C056_digit 3)=C056_rowCode 3 := by decide +kernel

private theorem C056_row_04 : pack 256 (C056_digit 4)=C056_rowCode 4 := by decide +kernel

private theorem C056_row_05 : pack 256 (C056_digit 5)=C056_rowCode 5 := by decide +kernel

private theorem C056_row_06 : pack 256 (C056_digit 6)=C056_rowCode 6 := by decide +kernel

private theorem C056_row_07 : pack 256 (C056_digit 7)=C056_rowCode 7 := by decide +kernel

private theorem C056_row_08 : pack 256 (C056_digit 8)=C056_rowCode 8 := by decide +kernel

private theorem C056_row_09 : pack 256 (C056_digit 9)=C056_rowCode 9 := by decide +kernel

private theorem C056_row_10 : pack 256 (C056_digit 10)=C056_rowCode 10 := by decide +kernel

private theorem C056_row_11 : pack 256 (C056_digit 11)=C056_rowCode 11 := by decide +kernel

private theorem C056_row_12 : pack 256 (C056_digit 12)=C056_rowCode 12 := by decide +kernel

private theorem C056_row_13 : pack 256 (C056_digit 13)=C056_rowCode 13 := by decide +kernel

theorem C056_row_binding : ∀ i : Fin 14, pack 256 (C056_digit i)=C056_rowCode i := by
  intro i
  fin_cases i
  · exact C056_row_00
  · exact C056_row_01
  · exact C056_row_02
  · exact C056_row_03
  · exact C056_row_04
  · exact C056_row_05
  · exact C056_row_06
  · exact C056_row_07
  · exact C056_row_08
  · exact C056_row_09
  · exact C056_row_10
  · exact C056_row_11
  · exact C056_row_12
  · exact C056_row_13

private theorem C056_column_00 : reversePack 256 (fun j : Fin 14 => C056_digit j 0)=C056_columnCode 0 := by decide +kernel

private theorem C056_column_01 : reversePack 256 (fun j : Fin 14 => C056_digit j 1)=C056_columnCode 1 := by decide +kernel

private theorem C056_column_02 : reversePack 256 (fun j : Fin 14 => C056_digit j 2)=C056_columnCode 2 := by decide +kernel

private theorem C056_column_03 : reversePack 256 (fun j : Fin 14 => C056_digit j 3)=C056_columnCode 3 := by decide +kernel

private theorem C056_column_04 : reversePack 256 (fun j : Fin 14 => C056_digit j 4)=C056_columnCode 4 := by decide +kernel

private theorem C056_column_05 : reversePack 256 (fun j : Fin 14 => C056_digit j 5)=C056_columnCode 5 := by decide +kernel

private theorem C056_column_06 : reversePack 256 (fun j : Fin 14 => C056_digit j 6)=C056_columnCode 6 := by decide +kernel

private theorem C056_column_07 : reversePack 256 (fun j : Fin 14 => C056_digit j 7)=C056_columnCode 7 := by decide +kernel

private theorem C056_column_08 : reversePack 256 (fun j : Fin 14 => C056_digit j 8)=C056_columnCode 8 := by decide +kernel

private theorem C056_column_09 : reversePack 256 (fun j : Fin 14 => C056_digit j 9)=C056_columnCode 9 := by decide +kernel

private theorem C056_column_10 : reversePack 256 (fun j : Fin 14 => C056_digit j 10)=C056_columnCode 10 := by decide +kernel

private theorem C056_column_11 : reversePack 256 (fun j : Fin 14 => C056_digit j 11)=C056_columnCode 11 := by decide +kernel

private theorem C056_column_12 : reversePack 256 (fun j : Fin 14 => C056_digit j 12)=C056_columnCode 12 := by decide +kernel

private theorem C056_column_13 : reversePack 256 (fun j : Fin 14 => C056_digit j 13)=C056_columnCode 13 := by decide +kernel

theorem C056_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C056_digit j i)=C056_columnCode i := by
  intro i
  fin_cases i
  · exact C056_column_00
  · exact C056_column_01
  · exact C056_column_02
  · exact C056_column_03
  · exact C056_column_04
  · exact C056_column_05
  · exact C056_column_06
  · exact C056_column_07
  · exact C056_column_08
  · exact C056_column_09
  · exact C056_column_10
  · exact C056_column_11
  · exact C056_column_12
  · exact C056_column_13

def C056_data : PackedData 14 5 256 where
  raw := C056_digit
  digit_lt := C056_bound
  rowCode := C056_rowCode
  columnCode := C056_columnCode
  row_binding := C056_row_binding
  column_binding := C056_column_binding

def C059_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 100
  | 1 => 1548
  | 2 => 1547
  | 3 => 6144
  | 4 => 2048
  | 5 => 262144
  | 6 => 16777216
  | 7 => 134217728
  | 8 => 32768
  | 9 => 1073741824
  | 10 => 2097152
  | 11 => 68719476736
  | 12 => 549755813888
  | 13 => 8589934592
  | _ => 0

def C059_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 197636
  | 1 => 65796
  | 2 => 1
  | 3 => 17247175424
  | 4 => 16777216
  | 5 => 18446744073709551616
  | 6 => 1099511627776
  | 7 => 1208925819614629174706176
  | 8 => 281474976710656
  | 9 => 72057594037927936
  | 10 => 4722366482869645213696
  | 11 => 20282409603651670423947251286016
  | 12 => 309485009821345068724781056
  | 13 => 79228162514264337593543950336
  | _ => 0

def C059_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81446860549673560391231905726464
  | 1 => 81208870203898404877270073212928
  | 2 => 60926460600246734453322821926912
  | 3 => 4840425644941386344038400
  | 4 => 4835703278458516698824704
  | 5 => 72057594037927936
  | 6 => 1099511627776
  | 7 => 4294967296
  | 8 => 18446744073709551616
  | 9 => 16777216
  | 10 => 281474976710656
  | 11 => 256
  | 12 => 1
  | 13 => 65536
  | _ => 0

def C059_digit (i j : Fin 14) : ℕ := packedDigit 3 (C059_lowColumnCode j) i.val

private theorem C059_bound_00 : ∀ j : Fin 14, C059_digit 0 j < 5 := by decide +kernel

private theorem C059_bound_01 : ∀ j : Fin 14, C059_digit 1 j < 5 := by decide +kernel

private theorem C059_bound_02 : ∀ j : Fin 14, C059_digit 2 j < 5 := by decide +kernel

private theorem C059_bound_03 : ∀ j : Fin 14, C059_digit 3 j < 5 := by decide +kernel

private theorem C059_bound_04 : ∀ j : Fin 14, C059_digit 4 j < 5 := by decide +kernel

private theorem C059_bound_05 : ∀ j : Fin 14, C059_digit 5 j < 5 := by decide +kernel

private theorem C059_bound_06 : ∀ j : Fin 14, C059_digit 6 j < 5 := by decide +kernel

private theorem C059_bound_07 : ∀ j : Fin 14, C059_digit 7 j < 5 := by decide +kernel

private theorem C059_bound_08 : ∀ j : Fin 14, C059_digit 8 j < 5 := by decide +kernel

private theorem C059_bound_09 : ∀ j : Fin 14, C059_digit 9 j < 5 := by decide +kernel

private theorem C059_bound_10 : ∀ j : Fin 14, C059_digit 10 j < 5 := by decide +kernel

private theorem C059_bound_11 : ∀ j : Fin 14, C059_digit 11 j < 5 := by decide +kernel

private theorem C059_bound_12 : ∀ j : Fin 14, C059_digit 12 j < 5 := by decide +kernel

private theorem C059_bound_13 : ∀ j : Fin 14, C059_digit 13 j < 5 := by decide +kernel

theorem C059_bound : ∀ i j : Fin 14, C059_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C059_bound_00 j
  · exact C059_bound_01 j
  · exact C059_bound_02 j
  · exact C059_bound_03 j
  · exact C059_bound_04 j
  · exact C059_bound_05 j
  · exact C059_bound_06 j
  · exact C059_bound_07 j
  · exact C059_bound_08 j
  · exact C059_bound_09 j
  · exact C059_bound_10 j
  · exact C059_bound_11 j
  · exact C059_bound_12 j
  · exact C059_bound_13 j

private theorem C059_row_00 : pack 256 (C059_digit 0)=C059_rowCode 0 := by decide +kernel

private theorem C059_row_01 : pack 256 (C059_digit 1)=C059_rowCode 1 := by decide +kernel

private theorem C059_row_02 : pack 256 (C059_digit 2)=C059_rowCode 2 := by decide +kernel

private theorem C059_row_03 : pack 256 (C059_digit 3)=C059_rowCode 3 := by decide +kernel

private theorem C059_row_04 : pack 256 (C059_digit 4)=C059_rowCode 4 := by decide +kernel

private theorem C059_row_05 : pack 256 (C059_digit 5)=C059_rowCode 5 := by decide +kernel

private theorem C059_row_06 : pack 256 (C059_digit 6)=C059_rowCode 6 := by decide +kernel

private theorem C059_row_07 : pack 256 (C059_digit 7)=C059_rowCode 7 := by decide +kernel

private theorem C059_row_08 : pack 256 (C059_digit 8)=C059_rowCode 8 := by decide +kernel

private theorem C059_row_09 : pack 256 (C059_digit 9)=C059_rowCode 9 := by decide +kernel

private theorem C059_row_10 : pack 256 (C059_digit 10)=C059_rowCode 10 := by decide +kernel

private theorem C059_row_11 : pack 256 (C059_digit 11)=C059_rowCode 11 := by decide +kernel

private theorem C059_row_12 : pack 256 (C059_digit 12)=C059_rowCode 12 := by decide +kernel

private theorem C059_row_13 : pack 256 (C059_digit 13)=C059_rowCode 13 := by decide +kernel

theorem C059_row_binding : ∀ i : Fin 14, pack 256 (C059_digit i)=C059_rowCode i := by
  intro i
  fin_cases i
  · exact C059_row_00
  · exact C059_row_01
  · exact C059_row_02
  · exact C059_row_03
  · exact C059_row_04
  · exact C059_row_05
  · exact C059_row_06
  · exact C059_row_07
  · exact C059_row_08
  · exact C059_row_09
  · exact C059_row_10
  · exact C059_row_11
  · exact C059_row_12
  · exact C059_row_13

private theorem C059_column_00 : reversePack 256 (fun j : Fin 14 => C059_digit j 0)=C059_columnCode 0 := by decide +kernel

private theorem C059_column_01 : reversePack 256 (fun j : Fin 14 => C059_digit j 1)=C059_columnCode 1 := by decide +kernel

private theorem C059_column_02 : reversePack 256 (fun j : Fin 14 => C059_digit j 2)=C059_columnCode 2 := by decide +kernel

private theorem C059_column_03 : reversePack 256 (fun j : Fin 14 => C059_digit j 3)=C059_columnCode 3 := by decide +kernel

private theorem C059_column_04 : reversePack 256 (fun j : Fin 14 => C059_digit j 4)=C059_columnCode 4 := by decide +kernel

private theorem C059_column_05 : reversePack 256 (fun j : Fin 14 => C059_digit j 5)=C059_columnCode 5 := by decide +kernel

private theorem C059_column_06 : reversePack 256 (fun j : Fin 14 => C059_digit j 6)=C059_columnCode 6 := by decide +kernel

private theorem C059_column_07 : reversePack 256 (fun j : Fin 14 => C059_digit j 7)=C059_columnCode 7 := by decide +kernel

private theorem C059_column_08 : reversePack 256 (fun j : Fin 14 => C059_digit j 8)=C059_columnCode 8 := by decide +kernel

private theorem C059_column_09 : reversePack 256 (fun j : Fin 14 => C059_digit j 9)=C059_columnCode 9 := by decide +kernel

private theorem C059_column_10 : reversePack 256 (fun j : Fin 14 => C059_digit j 10)=C059_columnCode 10 := by decide +kernel

private theorem C059_column_11 : reversePack 256 (fun j : Fin 14 => C059_digit j 11)=C059_columnCode 11 := by decide +kernel

private theorem C059_column_12 : reversePack 256 (fun j : Fin 14 => C059_digit j 12)=C059_columnCode 12 := by decide +kernel

private theorem C059_column_13 : reversePack 256 (fun j : Fin 14 => C059_digit j 13)=C059_columnCode 13 := by decide +kernel

theorem C059_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C059_digit j i)=C059_columnCode i := by
  intro i
  fin_cases i
  · exact C059_column_00
  · exact C059_column_01
  · exact C059_column_02
  · exact C059_column_03
  · exact C059_column_04
  · exact C059_column_05
  · exact C059_column_06
  · exact C059_column_07
  · exact C059_column_08
  · exact C059_column_09
  · exact C059_column_10
  · exact C059_column_11
  · exact C059_column_12
  · exact C059_column_13

def C059_data : PackedData 14 5 256 where
  raw := C059_digit
  digit_lt := C059_bound
  rowCode := C059_rowCode
  columnCode := C059_columnCode
  row_binding := C059_row_binding
  column_binding := C059_column_binding

def C063_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 618666428417
  | 1 => 1103288632834
  | 2 => 1925226430976
  | 3 => 278233350144
  | 4 => 1787836859915
  | 5 => 1048576
  | 6 => 3271688256
  | 7 => 1073741824
  | 8 => 1867237031936
  | 9 => 70866964480
  | 10 => 274886295552
  | 11 => 68719476736
  | 12 => 1653629517824
  | 13 => 2474974904320
  | _ => 0

def C063_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 12884902401
  | 1 => 4294967296
  | 2 => 281474976710656
  | 3 => 12884968196
  | 4 => 4722366482869645213696
  | 5 => 1125912791744769
  | 6 => 4398046773249
  | 7 => 4835703278458529583923459
  | 8 => 316912650057058194811990835459
  | 9 => 16778241
  | 10 => 20599322263208873874305159594752
  | 11 => 18446744073709551616
  | 12 => 81129952740097488214473859923969
  | 13 => 81367322902204814940803650748929
  | _ => 0

def C063_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20282414439373468531859457573121
  | 1 => 40564822834099246718447454781442
  | 2 => 1208926108689430273328131
  | 3 => 4345299968
  | 4 => 60926460600302075533267432374787
  | 5 => 288230376151711744
  | 6 => 309485083608324662148202496
  | 7 => 16777216
  | 8 => 50397955
  | 9 => 4722366482869678768384
  | 10 => 1125899906843648
  | 11 => 256
  | 12 => 4398113619971
  | 13 => 16778244
  | _ => 0

def C063_digit (i j : Fin 14) : ℕ := packedDigit 3 (C063_lowColumnCode j) i.val

private theorem C063_bound_00 : ∀ j : Fin 14, C063_digit 0 j < 5 := by decide +kernel

private theorem C063_bound_01 : ∀ j : Fin 14, C063_digit 1 j < 5 := by decide +kernel

private theorem C063_bound_02 : ∀ j : Fin 14, C063_digit 2 j < 5 := by decide +kernel

private theorem C063_bound_03 : ∀ j : Fin 14, C063_digit 3 j < 5 := by decide +kernel

private theorem C063_bound_04 : ∀ j : Fin 14, C063_digit 4 j < 5 := by decide +kernel

private theorem C063_bound_05 : ∀ j : Fin 14, C063_digit 5 j < 5 := by decide +kernel

private theorem C063_bound_06 : ∀ j : Fin 14, C063_digit 6 j < 5 := by decide +kernel

private theorem C063_bound_07 : ∀ j : Fin 14, C063_digit 7 j < 5 := by decide +kernel

private theorem C063_bound_08 : ∀ j : Fin 14, C063_digit 8 j < 5 := by decide +kernel

private theorem C063_bound_09 : ∀ j : Fin 14, C063_digit 9 j < 5 := by decide +kernel

private theorem C063_bound_10 : ∀ j : Fin 14, C063_digit 10 j < 5 := by decide +kernel

private theorem C063_bound_11 : ∀ j : Fin 14, C063_digit 11 j < 5 := by decide +kernel

private theorem C063_bound_12 : ∀ j : Fin 14, C063_digit 12 j < 5 := by decide +kernel

private theorem C063_bound_13 : ∀ j : Fin 14, C063_digit 13 j < 5 := by decide +kernel

theorem C063_bound : ∀ i j : Fin 14, C063_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C063_bound_00 j
  · exact C063_bound_01 j
  · exact C063_bound_02 j
  · exact C063_bound_03 j
  · exact C063_bound_04 j
  · exact C063_bound_05 j
  · exact C063_bound_06 j
  · exact C063_bound_07 j
  · exact C063_bound_08 j
  · exact C063_bound_09 j
  · exact C063_bound_10 j
  · exact C063_bound_11 j
  · exact C063_bound_12 j
  · exact C063_bound_13 j

private theorem C063_row_00 : pack 256 (C063_digit 0)=C063_rowCode 0 := by decide +kernel

private theorem C063_row_01 : pack 256 (C063_digit 1)=C063_rowCode 1 := by decide +kernel

private theorem C063_row_02 : pack 256 (C063_digit 2)=C063_rowCode 2 := by decide +kernel

private theorem C063_row_03 : pack 256 (C063_digit 3)=C063_rowCode 3 := by decide +kernel

private theorem C063_row_04 : pack 256 (C063_digit 4)=C063_rowCode 4 := by decide +kernel

private theorem C063_row_05 : pack 256 (C063_digit 5)=C063_rowCode 5 := by decide +kernel

private theorem C063_row_06 : pack 256 (C063_digit 6)=C063_rowCode 6 := by decide +kernel

private theorem C063_row_07 : pack 256 (C063_digit 7)=C063_rowCode 7 := by decide +kernel

private theorem C063_row_08 : pack 256 (C063_digit 8)=C063_rowCode 8 := by decide +kernel

private theorem C063_row_09 : pack 256 (C063_digit 9)=C063_rowCode 9 := by decide +kernel

private theorem C063_row_10 : pack 256 (C063_digit 10)=C063_rowCode 10 := by decide +kernel

private theorem C063_row_11 : pack 256 (C063_digit 11)=C063_rowCode 11 := by decide +kernel

private theorem C063_row_12 : pack 256 (C063_digit 12)=C063_rowCode 12 := by decide +kernel

private theorem C063_row_13 : pack 256 (C063_digit 13)=C063_rowCode 13 := by decide +kernel

theorem C063_row_binding : ∀ i : Fin 14, pack 256 (C063_digit i)=C063_rowCode i := by
  intro i
  fin_cases i
  · exact C063_row_00
  · exact C063_row_01
  · exact C063_row_02
  · exact C063_row_03
  · exact C063_row_04
  · exact C063_row_05
  · exact C063_row_06
  · exact C063_row_07
  · exact C063_row_08
  · exact C063_row_09
  · exact C063_row_10
  · exact C063_row_11
  · exact C063_row_12
  · exact C063_row_13

private theorem C063_column_00 : reversePack 256 (fun j : Fin 14 => C063_digit j 0)=C063_columnCode 0 := by decide +kernel

private theorem C063_column_01 : reversePack 256 (fun j : Fin 14 => C063_digit j 1)=C063_columnCode 1 := by decide +kernel

private theorem C063_column_02 : reversePack 256 (fun j : Fin 14 => C063_digit j 2)=C063_columnCode 2 := by decide +kernel

private theorem C063_column_03 : reversePack 256 (fun j : Fin 14 => C063_digit j 3)=C063_columnCode 3 := by decide +kernel

private theorem C063_column_04 : reversePack 256 (fun j : Fin 14 => C063_digit j 4)=C063_columnCode 4 := by decide +kernel

private theorem C063_column_05 : reversePack 256 (fun j : Fin 14 => C063_digit j 5)=C063_columnCode 5 := by decide +kernel

private theorem C063_column_06 : reversePack 256 (fun j : Fin 14 => C063_digit j 6)=C063_columnCode 6 := by decide +kernel

private theorem C063_column_07 : reversePack 256 (fun j : Fin 14 => C063_digit j 7)=C063_columnCode 7 := by decide +kernel

private theorem C063_column_08 : reversePack 256 (fun j : Fin 14 => C063_digit j 8)=C063_columnCode 8 := by decide +kernel

private theorem C063_column_09 : reversePack 256 (fun j : Fin 14 => C063_digit j 9)=C063_columnCode 9 := by decide +kernel

private theorem C063_column_10 : reversePack 256 (fun j : Fin 14 => C063_digit j 10)=C063_columnCode 10 := by decide +kernel

private theorem C063_column_11 : reversePack 256 (fun j : Fin 14 => C063_digit j 11)=C063_columnCode 11 := by decide +kernel

private theorem C063_column_12 : reversePack 256 (fun j : Fin 14 => C063_digit j 12)=C063_columnCode 12 := by decide +kernel

private theorem C063_column_13 : reversePack 256 (fun j : Fin 14 => C063_digit j 13)=C063_columnCode 13 := by decide +kernel

theorem C063_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C063_digit j i)=C063_columnCode i := by
  intro i
  fin_cases i
  · exact C063_column_00
  · exact C063_column_01
  · exact C063_column_02
  · exact C063_column_03
  · exact C063_column_04
  · exact C063_column_05
  · exact C063_column_06
  · exact C063_column_07
  · exact C063_column_08
  · exact C063_column_09
  · exact C063_column_10
  · exact C063_column_11
  · exact C063_column_12
  · exact C063_column_13

def C063_data : PackedData 14 5 256 where
  raw := C063_digit
  digit_lt := C063_bound
  rowCode := C063_rowCode
  columnCode := C063_columnCode
  row_binding := C063_row_binding
  column_binding := C063_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches06

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches07
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C064_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1401290004481
  | 1 => 764691940866
  | 2 => 717326794752
  | 3 => 1309998841856
  | 4 => 1127502316032
  | 5 => 1786706411520
  | 6 => 6391307
  | 7 => 1099578736640
  | 8 => 2202278035456
  | 9 => 550846464064
  | 10 => 38654705664
  | 11 => 2474974904320
  | 12 => 1649292607488
  | 13 => 1653629517824
  | _ => 0

def C064_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 844424930132481
  | 1 => 281474976710656
  | 2 => 4722366482869645213696
  | 3 => 844429225100036
  | 4 => 4398046773249
  | 5 => 18889466775903511249409
  | 6 => 16778241
  | 7 => 316912650057058194811990835459
  | 8 => 81208866581880494234792978809603
  | 9 => 256
  | 10 => 81129952740097488214473859923969
  | 11 => 4835703278458529583923459
  | 12 => 1237940039285382473972843268
  | 13 => 61086151243333387242557002547458
  | _ => 0

def C064_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20282414444095835014724824794114
  | 1 => 40564822834117981695083404133121
  | 2 => 18963252912171532878337
  | 3 => 72059793128293122
  | 4 => 1208925820463452185100290
  | 5 => 18889465931478580855299
  | 6 => 60926460600302075529968880713728
  | 7 => 4398046511106
  | 8 => 2199073587204
  | 9 => 309485083608322463091392513
  | 10 => 67371008
  | 11 => 16778244
  | 12 => 1126999418470403
  | 13 => 4398113619971
  | _ => 0

def C064_digit (i j : Fin 14) : ℕ := packedDigit 3 (C064_lowColumnCode j) i.val

private theorem C064_bound_00 : ∀ j : Fin 14, C064_digit 0 j < 5 := by decide +kernel

private theorem C064_bound_01 : ∀ j : Fin 14, C064_digit 1 j < 5 := by decide +kernel

private theorem C064_bound_02 : ∀ j : Fin 14, C064_digit 2 j < 5 := by decide +kernel

private theorem C064_bound_03 : ∀ j : Fin 14, C064_digit 3 j < 5 := by decide +kernel

private theorem C064_bound_04 : ∀ j : Fin 14, C064_digit 4 j < 5 := by decide +kernel

private theorem C064_bound_05 : ∀ j : Fin 14, C064_digit 5 j < 5 := by decide +kernel

private theorem C064_bound_06 : ∀ j : Fin 14, C064_digit 6 j < 5 := by decide +kernel

private theorem C064_bound_07 : ∀ j : Fin 14, C064_digit 7 j < 5 := by decide +kernel

private theorem C064_bound_08 : ∀ j : Fin 14, C064_digit 8 j < 5 := by decide +kernel

private theorem C064_bound_09 : ∀ j : Fin 14, C064_digit 9 j < 5 := by decide +kernel

private theorem C064_bound_10 : ∀ j : Fin 14, C064_digit 10 j < 5 := by decide +kernel

private theorem C064_bound_11 : ∀ j : Fin 14, C064_digit 11 j < 5 := by decide +kernel

private theorem C064_bound_12 : ∀ j : Fin 14, C064_digit 12 j < 5 := by decide +kernel

private theorem C064_bound_13 : ∀ j : Fin 14, C064_digit 13 j < 5 := by decide +kernel

theorem C064_bound : ∀ i j : Fin 14, C064_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C064_bound_00 j
  · exact C064_bound_01 j
  · exact C064_bound_02 j
  · exact C064_bound_03 j
  · exact C064_bound_04 j
  · exact C064_bound_05 j
  · exact C064_bound_06 j
  · exact C064_bound_07 j
  · exact C064_bound_08 j
  · exact C064_bound_09 j
  · exact C064_bound_10 j
  · exact C064_bound_11 j
  · exact C064_bound_12 j
  · exact C064_bound_13 j

private theorem C064_row_00 : pack 256 (C064_digit 0)=C064_rowCode 0 := by decide +kernel

private theorem C064_row_01 : pack 256 (C064_digit 1)=C064_rowCode 1 := by decide +kernel

private theorem C064_row_02 : pack 256 (C064_digit 2)=C064_rowCode 2 := by decide +kernel

private theorem C064_row_03 : pack 256 (C064_digit 3)=C064_rowCode 3 := by decide +kernel

private theorem C064_row_04 : pack 256 (C064_digit 4)=C064_rowCode 4 := by decide +kernel

private theorem C064_row_05 : pack 256 (C064_digit 5)=C064_rowCode 5 := by decide +kernel

private theorem C064_row_06 : pack 256 (C064_digit 6)=C064_rowCode 6 := by decide +kernel

private theorem C064_row_07 : pack 256 (C064_digit 7)=C064_rowCode 7 := by decide +kernel

private theorem C064_row_08 : pack 256 (C064_digit 8)=C064_rowCode 8 := by decide +kernel

private theorem C064_row_09 : pack 256 (C064_digit 9)=C064_rowCode 9 := by decide +kernel

private theorem C064_row_10 : pack 256 (C064_digit 10)=C064_rowCode 10 := by decide +kernel

private theorem C064_row_11 : pack 256 (C064_digit 11)=C064_rowCode 11 := by decide +kernel

private theorem C064_row_12 : pack 256 (C064_digit 12)=C064_rowCode 12 := by decide +kernel

private theorem C064_row_13 : pack 256 (C064_digit 13)=C064_rowCode 13 := by decide +kernel

theorem C064_row_binding : ∀ i : Fin 14, pack 256 (C064_digit i)=C064_rowCode i := by
  intro i
  fin_cases i
  · exact C064_row_00
  · exact C064_row_01
  · exact C064_row_02
  · exact C064_row_03
  · exact C064_row_04
  · exact C064_row_05
  · exact C064_row_06
  · exact C064_row_07
  · exact C064_row_08
  · exact C064_row_09
  · exact C064_row_10
  · exact C064_row_11
  · exact C064_row_12
  · exact C064_row_13

private theorem C064_column_00 : reversePack 256 (fun j : Fin 14 => C064_digit j 0)=C064_columnCode 0 := by decide +kernel

private theorem C064_column_01 : reversePack 256 (fun j : Fin 14 => C064_digit j 1)=C064_columnCode 1 := by decide +kernel

private theorem C064_column_02 : reversePack 256 (fun j : Fin 14 => C064_digit j 2)=C064_columnCode 2 := by decide +kernel

private theorem C064_column_03 : reversePack 256 (fun j : Fin 14 => C064_digit j 3)=C064_columnCode 3 := by decide +kernel

private theorem C064_column_04 : reversePack 256 (fun j : Fin 14 => C064_digit j 4)=C064_columnCode 4 := by decide +kernel

private theorem C064_column_05 : reversePack 256 (fun j : Fin 14 => C064_digit j 5)=C064_columnCode 5 := by decide +kernel

private theorem C064_column_06 : reversePack 256 (fun j : Fin 14 => C064_digit j 6)=C064_columnCode 6 := by decide +kernel

private theorem C064_column_07 : reversePack 256 (fun j : Fin 14 => C064_digit j 7)=C064_columnCode 7 := by decide +kernel

private theorem C064_column_08 : reversePack 256 (fun j : Fin 14 => C064_digit j 8)=C064_columnCode 8 := by decide +kernel

private theorem C064_column_09 : reversePack 256 (fun j : Fin 14 => C064_digit j 9)=C064_columnCode 9 := by decide +kernel

private theorem C064_column_10 : reversePack 256 (fun j : Fin 14 => C064_digit j 10)=C064_columnCode 10 := by decide +kernel

private theorem C064_column_11 : reversePack 256 (fun j : Fin 14 => C064_digit j 11)=C064_columnCode 11 := by decide +kernel

private theorem C064_column_12 : reversePack 256 (fun j : Fin 14 => C064_digit j 12)=C064_columnCode 12 := by decide +kernel

private theorem C064_column_13 : reversePack 256 (fun j : Fin 14 => C064_digit j 13)=C064_columnCode 13 := by decide +kernel

theorem C064_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C064_digit j i)=C064_columnCode i := by
  intro i
  fin_cases i
  · exact C064_column_00
  · exact C064_column_01
  · exact C064_column_02
  · exact C064_column_03
  · exact C064_column_04
  · exact C064_column_05
  · exact C064_column_06
  · exact C064_column_07
  · exact C064_column_08
  · exact C064_column_09
  · exact C064_column_10
  · exact C064_column_11
  · exact C064_column_12
  · exact C064_column_13

def C064_data : PackedData 14 5 256 where
  raw := C064_digit
  digit_lt := C064_bound
  rowCode := C064_rowCode
  columnCode := C064_columnCode
  row_binding := C064_row_binding
  column_binding := C064_column_binding

def C065_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1198302173249
  | 1 => 1729821492738
  | 2 => 2201363710208
  | 3 => 1308912259072
  | 4 => 1125340282880
  | 5 => 2181071104
  | 6 => 1125281432064
  | 7 => 274886295552
  | 8 => 549793562624
  | 9 => 549791565323
  | 10 => 1099528404992
  | 11 => 1653629517824
  | 12 => 2233385091072
  | 13 => 1649292607488
  | _ => 0

def C065_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 14167099448608935641601
  | 1 => 4722366482869645213696
  | 2 => 4398046773249
  | 3 => 14167099730083912352516
  | 4 => 16778241
  | 5 => 14167099449725627204096
  | 6 => 256
  | 7 => 81208866581880494234792978809603
  | 8 => 20283648762098401874949959778560
  | 9 => 65536
  | 10 => 1237940039285382473972843268
  | 11 => 316912650057058194811990835459
  | 12 => 288230376202043649
  | 13 => 61165072338633985676582385353474
  | _ => 0

def C065_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20282723929087137554827317543170
  | 1 => 40564822853007232014526556733699
  | 2 => 1237940057733253551378923524
  | 3 => 4722367046919160595202
  | 4 => 73788105493280129026
  | 5 => 1237940057732126547665485824
  | 6 => 1208925819614629174902786
  | 7 => 1125899906843648
  | 8 => 565148976676865
  | 9 => 60926460600302074969217950547969
  | 10 => 1099511627778
  | 11 => 4398113619971
  | 12 => 281474976972804
  | 13 => 1126999418470403
  | _ => 0

def C065_digit (i j : Fin 14) : ℕ := packedDigit 3 (C065_lowColumnCode j) i.val

private theorem C065_bound_00 : ∀ j : Fin 14, C065_digit 0 j < 5 := by decide +kernel

private theorem C065_bound_01 : ∀ j : Fin 14, C065_digit 1 j < 5 := by decide +kernel

private theorem C065_bound_02 : ∀ j : Fin 14, C065_digit 2 j < 5 := by decide +kernel

private theorem C065_bound_03 : ∀ j : Fin 14, C065_digit 3 j < 5 := by decide +kernel

private theorem C065_bound_04 : ∀ j : Fin 14, C065_digit 4 j < 5 := by decide +kernel

private theorem C065_bound_05 : ∀ j : Fin 14, C065_digit 5 j < 5 := by decide +kernel

private theorem C065_bound_06 : ∀ j : Fin 14, C065_digit 6 j < 5 := by decide +kernel

private theorem C065_bound_07 : ∀ j : Fin 14, C065_digit 7 j < 5 := by decide +kernel

private theorem C065_bound_08 : ∀ j : Fin 14, C065_digit 8 j < 5 := by decide +kernel

private theorem C065_bound_09 : ∀ j : Fin 14, C065_digit 9 j < 5 := by decide +kernel

private theorem C065_bound_10 : ∀ j : Fin 14, C065_digit 10 j < 5 := by decide +kernel

private theorem C065_bound_11 : ∀ j : Fin 14, C065_digit 11 j < 5 := by decide +kernel

private theorem C065_bound_12 : ∀ j : Fin 14, C065_digit 12 j < 5 := by decide +kernel

private theorem C065_bound_13 : ∀ j : Fin 14, C065_digit 13 j < 5 := by decide +kernel

theorem C065_bound : ∀ i j : Fin 14, C065_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C065_bound_00 j
  · exact C065_bound_01 j
  · exact C065_bound_02 j
  · exact C065_bound_03 j
  · exact C065_bound_04 j
  · exact C065_bound_05 j
  · exact C065_bound_06 j
  · exact C065_bound_07 j
  · exact C065_bound_08 j
  · exact C065_bound_09 j
  · exact C065_bound_10 j
  · exact C065_bound_11 j
  · exact C065_bound_12 j
  · exact C065_bound_13 j

private theorem C065_row_00 : pack 256 (C065_digit 0)=C065_rowCode 0 := by decide +kernel

private theorem C065_row_01 : pack 256 (C065_digit 1)=C065_rowCode 1 := by decide +kernel

private theorem C065_row_02 : pack 256 (C065_digit 2)=C065_rowCode 2 := by decide +kernel

private theorem C065_row_03 : pack 256 (C065_digit 3)=C065_rowCode 3 := by decide +kernel

private theorem C065_row_04 : pack 256 (C065_digit 4)=C065_rowCode 4 := by decide +kernel

private theorem C065_row_05 : pack 256 (C065_digit 5)=C065_rowCode 5 := by decide +kernel

private theorem C065_row_06 : pack 256 (C065_digit 6)=C065_rowCode 6 := by decide +kernel

private theorem C065_row_07 : pack 256 (C065_digit 7)=C065_rowCode 7 := by decide +kernel

private theorem C065_row_08 : pack 256 (C065_digit 8)=C065_rowCode 8 := by decide +kernel

private theorem C065_row_09 : pack 256 (C065_digit 9)=C065_rowCode 9 := by decide +kernel

private theorem C065_row_10 : pack 256 (C065_digit 10)=C065_rowCode 10 := by decide +kernel

private theorem C065_row_11 : pack 256 (C065_digit 11)=C065_rowCode 11 := by decide +kernel

private theorem C065_row_12 : pack 256 (C065_digit 12)=C065_rowCode 12 := by decide +kernel

private theorem C065_row_13 : pack 256 (C065_digit 13)=C065_rowCode 13 := by decide +kernel

theorem C065_row_binding : ∀ i : Fin 14, pack 256 (C065_digit i)=C065_rowCode i := by
  intro i
  fin_cases i
  · exact C065_row_00
  · exact C065_row_01
  · exact C065_row_02
  · exact C065_row_03
  · exact C065_row_04
  · exact C065_row_05
  · exact C065_row_06
  · exact C065_row_07
  · exact C065_row_08
  · exact C065_row_09
  · exact C065_row_10
  · exact C065_row_11
  · exact C065_row_12
  · exact C065_row_13

private theorem C065_column_00 : reversePack 256 (fun j : Fin 14 => C065_digit j 0)=C065_columnCode 0 := by decide +kernel

private theorem C065_column_01 : reversePack 256 (fun j : Fin 14 => C065_digit j 1)=C065_columnCode 1 := by decide +kernel

private theorem C065_column_02 : reversePack 256 (fun j : Fin 14 => C065_digit j 2)=C065_columnCode 2 := by decide +kernel

private theorem C065_column_03 : reversePack 256 (fun j : Fin 14 => C065_digit j 3)=C065_columnCode 3 := by decide +kernel

private theorem C065_column_04 : reversePack 256 (fun j : Fin 14 => C065_digit j 4)=C065_columnCode 4 := by decide +kernel

private theorem C065_column_05 : reversePack 256 (fun j : Fin 14 => C065_digit j 5)=C065_columnCode 5 := by decide +kernel

private theorem C065_column_06 : reversePack 256 (fun j : Fin 14 => C065_digit j 6)=C065_columnCode 6 := by decide +kernel

private theorem C065_column_07 : reversePack 256 (fun j : Fin 14 => C065_digit j 7)=C065_columnCode 7 := by decide +kernel

private theorem C065_column_08 : reversePack 256 (fun j : Fin 14 => C065_digit j 8)=C065_columnCode 8 := by decide +kernel

private theorem C065_column_09 : reversePack 256 (fun j : Fin 14 => C065_digit j 9)=C065_columnCode 9 := by decide +kernel

private theorem C065_column_10 : reversePack 256 (fun j : Fin 14 => C065_digit j 10)=C065_columnCode 10 := by decide +kernel

private theorem C065_column_11 : reversePack 256 (fun j : Fin 14 => C065_digit j 11)=C065_columnCode 11 := by decide +kernel

private theorem C065_column_12 : reversePack 256 (fun j : Fin 14 => C065_digit j 12)=C065_columnCode 12 := by decide +kernel

private theorem C065_column_13 : reversePack 256 (fun j : Fin 14 => C065_digit j 13)=C065_columnCode 13 := by decide +kernel

theorem C065_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C065_digit j i)=C065_columnCode i := by
  intro i
  fin_cases i
  · exact C065_column_00
  · exact C065_column_01
  · exact C065_column_02
  · exact C065_column_03
  · exact C065_column_04
  · exact C065_column_05
  · exact C065_column_06
  · exact C065_column_07
  · exact C065_column_08
  · exact C065_column_09
  · exact C065_column_10
  · exact C065_column_11
  · exact C065_column_12
  · exact C065_column_13

def C065_data : PackedData 14 5 256 where
  raw := C065_digit
  digit_lt := C065_bound
  rowCode := C065_rowCode
  columnCode := C065_columnCode
  row_binding := C065_row_binding
  column_binding := C065_column_binding

def C069_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1881380241633
  | 1 => 1959763391012
  | 2 => 2502925779200
  | 3 => 1307213574361
  | 4 => 2202246578176
  | 5 => 2181038336
  | 6 => 67108864
  | 7 => 2199560126464
  | 8 => 1273457803264
  | 9 => 551903313920
  | 10 => 1073741824
  | 11 => 210453659648
  | 12 => 549755813888
  | 13 => 2474974904320
  | _ => 0

def C069_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 16778241
  | 1 => 50332676
  | 2 => 4398097104899
  | 3 => 256
  | 4 => 18889465931478631187204
  | 5 => 65536
  | 6 => 309485009821345068724781056
  | 7 => 4294967296
  | 8 => 1128098997338883
  | 9 => 288230376202043649
  | 10 => 20283648762098401874949959778560
  | 11 => 73786976294838404099
  | 12 => 81130566869673039219142649185283
  | 13 => 81208866581880494234792978809603
  | _ => 0

def C069_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20600250727627657744309012333315
  | 1 => 81446552287756658112704138183683
  | 2 => 1237940057732126547682460676
  | 3 => 20521022560391026924953941312258
  | 4 => 281475027042308
  | 5 => 1237940039285382473955934208
  | 6 => 4398046511104
  | 7 => 17179869188
  | 8 => 33817090
  | 9 => 18889465931478614409217
  | 10 => 16777216
  | 11 => 72057594105037568
  | 12 => 1
  | 13 => 16778244
  | _ => 0

def C069_digit (i j : Fin 14) : ℕ := packedDigit 3 (C069_lowColumnCode j) i.val

private theorem C069_bound_00 : ∀ j : Fin 14, C069_digit 0 j < 5 := by decide +kernel

private theorem C069_bound_01 : ∀ j : Fin 14, C069_digit 1 j < 5 := by decide +kernel

private theorem C069_bound_02 : ∀ j : Fin 14, C069_digit 2 j < 5 := by decide +kernel

private theorem C069_bound_03 : ∀ j : Fin 14, C069_digit 3 j < 5 := by decide +kernel

private theorem C069_bound_04 : ∀ j : Fin 14, C069_digit 4 j < 5 := by decide +kernel

private theorem C069_bound_05 : ∀ j : Fin 14, C069_digit 5 j < 5 := by decide +kernel

private theorem C069_bound_06 : ∀ j : Fin 14, C069_digit 6 j < 5 := by decide +kernel

private theorem C069_bound_07 : ∀ j : Fin 14, C069_digit 7 j < 5 := by decide +kernel

private theorem C069_bound_08 : ∀ j : Fin 14, C069_digit 8 j < 5 := by decide +kernel

private theorem C069_bound_09 : ∀ j : Fin 14, C069_digit 9 j < 5 := by decide +kernel

private theorem C069_bound_10 : ∀ j : Fin 14, C069_digit 10 j < 5 := by decide +kernel

private theorem C069_bound_11 : ∀ j : Fin 14, C069_digit 11 j < 5 := by decide +kernel

private theorem C069_bound_12 : ∀ j : Fin 14, C069_digit 12 j < 5 := by decide +kernel

private theorem C069_bound_13 : ∀ j : Fin 14, C069_digit 13 j < 5 := by decide +kernel

theorem C069_bound : ∀ i j : Fin 14, C069_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C069_bound_00 j
  · exact C069_bound_01 j
  · exact C069_bound_02 j
  · exact C069_bound_03 j
  · exact C069_bound_04 j
  · exact C069_bound_05 j
  · exact C069_bound_06 j
  · exact C069_bound_07 j
  · exact C069_bound_08 j
  · exact C069_bound_09 j
  · exact C069_bound_10 j
  · exact C069_bound_11 j
  · exact C069_bound_12 j
  · exact C069_bound_13 j

private theorem C069_row_00 : pack 256 (C069_digit 0)=C069_rowCode 0 := by decide +kernel

private theorem C069_row_01 : pack 256 (C069_digit 1)=C069_rowCode 1 := by decide +kernel

private theorem C069_row_02 : pack 256 (C069_digit 2)=C069_rowCode 2 := by decide +kernel

private theorem C069_row_03 : pack 256 (C069_digit 3)=C069_rowCode 3 := by decide +kernel

private theorem C069_row_04 : pack 256 (C069_digit 4)=C069_rowCode 4 := by decide +kernel

private theorem C069_row_05 : pack 256 (C069_digit 5)=C069_rowCode 5 := by decide +kernel

private theorem C069_row_06 : pack 256 (C069_digit 6)=C069_rowCode 6 := by decide +kernel

private theorem C069_row_07 : pack 256 (C069_digit 7)=C069_rowCode 7 := by decide +kernel

private theorem C069_row_08 : pack 256 (C069_digit 8)=C069_rowCode 8 := by decide +kernel

private theorem C069_row_09 : pack 256 (C069_digit 9)=C069_rowCode 9 := by decide +kernel

private theorem C069_row_10 : pack 256 (C069_digit 10)=C069_rowCode 10 := by decide +kernel

private theorem C069_row_11 : pack 256 (C069_digit 11)=C069_rowCode 11 := by decide +kernel

private theorem C069_row_12 : pack 256 (C069_digit 12)=C069_rowCode 12 := by decide +kernel

private theorem C069_row_13 : pack 256 (C069_digit 13)=C069_rowCode 13 := by decide +kernel

theorem C069_row_binding : ∀ i : Fin 14, pack 256 (C069_digit i)=C069_rowCode i := by
  intro i
  fin_cases i
  · exact C069_row_00
  · exact C069_row_01
  · exact C069_row_02
  · exact C069_row_03
  · exact C069_row_04
  · exact C069_row_05
  · exact C069_row_06
  · exact C069_row_07
  · exact C069_row_08
  · exact C069_row_09
  · exact C069_row_10
  · exact C069_row_11
  · exact C069_row_12
  · exact C069_row_13

private theorem C069_column_00 : reversePack 256 (fun j : Fin 14 => C069_digit j 0)=C069_columnCode 0 := by decide +kernel

private theorem C069_column_01 : reversePack 256 (fun j : Fin 14 => C069_digit j 1)=C069_columnCode 1 := by decide +kernel

private theorem C069_column_02 : reversePack 256 (fun j : Fin 14 => C069_digit j 2)=C069_columnCode 2 := by decide +kernel

private theorem C069_column_03 : reversePack 256 (fun j : Fin 14 => C069_digit j 3)=C069_columnCode 3 := by decide +kernel

private theorem C069_column_04 : reversePack 256 (fun j : Fin 14 => C069_digit j 4)=C069_columnCode 4 := by decide +kernel

private theorem C069_column_05 : reversePack 256 (fun j : Fin 14 => C069_digit j 5)=C069_columnCode 5 := by decide +kernel

private theorem C069_column_06 : reversePack 256 (fun j : Fin 14 => C069_digit j 6)=C069_columnCode 6 := by decide +kernel

private theorem C069_column_07 : reversePack 256 (fun j : Fin 14 => C069_digit j 7)=C069_columnCode 7 := by decide +kernel

private theorem C069_column_08 : reversePack 256 (fun j : Fin 14 => C069_digit j 8)=C069_columnCode 8 := by decide +kernel

private theorem C069_column_09 : reversePack 256 (fun j : Fin 14 => C069_digit j 9)=C069_columnCode 9 := by decide +kernel

private theorem C069_column_10 : reversePack 256 (fun j : Fin 14 => C069_digit j 10)=C069_columnCode 10 := by decide +kernel

private theorem C069_column_11 : reversePack 256 (fun j : Fin 14 => C069_digit j 11)=C069_columnCode 11 := by decide +kernel

private theorem C069_column_12 : reversePack 256 (fun j : Fin 14 => C069_digit j 12)=C069_columnCode 12 := by decide +kernel

private theorem C069_column_13 : reversePack 256 (fun j : Fin 14 => C069_digit j 13)=C069_columnCode 13 := by decide +kernel

theorem C069_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C069_digit j i)=C069_columnCode i := by
  intro i
  fin_cases i
  · exact C069_column_00
  · exact C069_column_01
  · exact C069_column_02
  · exact C069_column_03
  · exact C069_column_04
  · exact C069_column_05
  · exact C069_column_06
  · exact C069_column_07
  · exact C069_column_08
  · exact C069_column_09
  · exact C069_column_10
  · exact C069_column_11
  · exact C069_column_12
  · exact C069_column_13

def C069_data : PackedData 14 5 256 where
  raw := C069_digit
  digit_lt := C069_bound
  rowCode := C069_rowCode
  columnCode := C069_columnCode
  row_binding := C069_row_binding
  column_binding := C069_column_binding

def C070_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2210985554532
  | 1 => 2477464360027
  | 2 => 723221853707
  | 3 => 551911686144
  | 4 => 1859125260505
  | 5 => 1273457803264
  | 6 => 2181038336
  | 7 => 1073741824
  | 8 => 67108864
  | 9 => 2199560126464
  | 10 => 551903313920
  | 11 => 2474974904320
  | 12 => 210453659648
  | 13 => 549755813888
  | _ => 0

def C070_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 4295164676
  | 1 => 12884968196
  | 2 => 1125912791744769
  | 3 => 197121
  | 4 => 4835703278458529583923459
  | 5 => 197636
  | 6 => 79228162514264337593543950336
  | 7 => 17247175424
  | 8 => 73787539261971694593
  | 9 => 18889465931491466019329
  | 10 => 317224552918590547457183122179
  | 11 => 4398046773249
  | 12 => 238922427582078395267439264768
  | 13 => 20283648771506241352541830972420
  | _ => 0

def C070_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81446861772840266431868711272452
  | 1 => 61085225206155419166945560232964
  | 2 => 60926460614469174981893548147201
  | 3 => 1125899940397057
  | 4 => 20521022560391028050853881709315
  | 5 => 33817090
  | 6 => 1237940039285382473955934208
  | 7 => 16777216
  | 8 => 4398046511104
  | 9 => 17179869188
  | 10 => 18889465931478614409217
  | 11 => 16778244
  | 12 => 72057594105037568
  | 13 => 1
  | _ => 0

def C070_digit (i j : Fin 14) : ℕ := packedDigit 3 (C070_lowColumnCode j) i.val

private theorem C070_bound_00 : ∀ j : Fin 14, C070_digit 0 j < 5 := by decide +kernel

private theorem C070_bound_01 : ∀ j : Fin 14, C070_digit 1 j < 5 := by decide +kernel

private theorem C070_bound_02 : ∀ j : Fin 14, C070_digit 2 j < 5 := by decide +kernel

private theorem C070_bound_03 : ∀ j : Fin 14, C070_digit 3 j < 5 := by decide +kernel

private theorem C070_bound_04 : ∀ j : Fin 14, C070_digit 4 j < 5 := by decide +kernel

private theorem C070_bound_05 : ∀ j : Fin 14, C070_digit 5 j < 5 := by decide +kernel

private theorem C070_bound_06 : ∀ j : Fin 14, C070_digit 6 j < 5 := by decide +kernel

private theorem C070_bound_07 : ∀ j : Fin 14, C070_digit 7 j < 5 := by decide +kernel

private theorem C070_bound_08 : ∀ j : Fin 14, C070_digit 8 j < 5 := by decide +kernel

private theorem C070_bound_09 : ∀ j : Fin 14, C070_digit 9 j < 5 := by decide +kernel

private theorem C070_bound_10 : ∀ j : Fin 14, C070_digit 10 j < 5 := by decide +kernel

private theorem C070_bound_11 : ∀ j : Fin 14, C070_digit 11 j < 5 := by decide +kernel

private theorem C070_bound_12 : ∀ j : Fin 14, C070_digit 12 j < 5 := by decide +kernel

private theorem C070_bound_13 : ∀ j : Fin 14, C070_digit 13 j < 5 := by decide +kernel

theorem C070_bound : ∀ i j : Fin 14, C070_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C070_bound_00 j
  · exact C070_bound_01 j
  · exact C070_bound_02 j
  · exact C070_bound_03 j
  · exact C070_bound_04 j
  · exact C070_bound_05 j
  · exact C070_bound_06 j
  · exact C070_bound_07 j
  · exact C070_bound_08 j
  · exact C070_bound_09 j
  · exact C070_bound_10 j
  · exact C070_bound_11 j
  · exact C070_bound_12 j
  · exact C070_bound_13 j

private theorem C070_row_00 : pack 256 (C070_digit 0)=C070_rowCode 0 := by decide +kernel

private theorem C070_row_01 : pack 256 (C070_digit 1)=C070_rowCode 1 := by decide +kernel

private theorem C070_row_02 : pack 256 (C070_digit 2)=C070_rowCode 2 := by decide +kernel

private theorem C070_row_03 : pack 256 (C070_digit 3)=C070_rowCode 3 := by decide +kernel

private theorem C070_row_04 : pack 256 (C070_digit 4)=C070_rowCode 4 := by decide +kernel

private theorem C070_row_05 : pack 256 (C070_digit 5)=C070_rowCode 5 := by decide +kernel

private theorem C070_row_06 : pack 256 (C070_digit 6)=C070_rowCode 6 := by decide +kernel

private theorem C070_row_07 : pack 256 (C070_digit 7)=C070_rowCode 7 := by decide +kernel

private theorem C070_row_08 : pack 256 (C070_digit 8)=C070_rowCode 8 := by decide +kernel

private theorem C070_row_09 : pack 256 (C070_digit 9)=C070_rowCode 9 := by decide +kernel

private theorem C070_row_10 : pack 256 (C070_digit 10)=C070_rowCode 10 := by decide +kernel

private theorem C070_row_11 : pack 256 (C070_digit 11)=C070_rowCode 11 := by decide +kernel

private theorem C070_row_12 : pack 256 (C070_digit 12)=C070_rowCode 12 := by decide +kernel

private theorem C070_row_13 : pack 256 (C070_digit 13)=C070_rowCode 13 := by decide +kernel

theorem C070_row_binding : ∀ i : Fin 14, pack 256 (C070_digit i)=C070_rowCode i := by
  intro i
  fin_cases i
  · exact C070_row_00
  · exact C070_row_01
  · exact C070_row_02
  · exact C070_row_03
  · exact C070_row_04
  · exact C070_row_05
  · exact C070_row_06
  · exact C070_row_07
  · exact C070_row_08
  · exact C070_row_09
  · exact C070_row_10
  · exact C070_row_11
  · exact C070_row_12
  · exact C070_row_13

private theorem C070_column_00 : reversePack 256 (fun j : Fin 14 => C070_digit j 0)=C070_columnCode 0 := by decide +kernel

private theorem C070_column_01 : reversePack 256 (fun j : Fin 14 => C070_digit j 1)=C070_columnCode 1 := by decide +kernel

private theorem C070_column_02 : reversePack 256 (fun j : Fin 14 => C070_digit j 2)=C070_columnCode 2 := by decide +kernel

private theorem C070_column_03 : reversePack 256 (fun j : Fin 14 => C070_digit j 3)=C070_columnCode 3 := by decide +kernel

private theorem C070_column_04 : reversePack 256 (fun j : Fin 14 => C070_digit j 4)=C070_columnCode 4 := by decide +kernel

private theorem C070_column_05 : reversePack 256 (fun j : Fin 14 => C070_digit j 5)=C070_columnCode 5 := by decide +kernel

private theorem C070_column_06 : reversePack 256 (fun j : Fin 14 => C070_digit j 6)=C070_columnCode 6 := by decide +kernel

private theorem C070_column_07 : reversePack 256 (fun j : Fin 14 => C070_digit j 7)=C070_columnCode 7 := by decide +kernel

private theorem C070_column_08 : reversePack 256 (fun j : Fin 14 => C070_digit j 8)=C070_columnCode 8 := by decide +kernel

private theorem C070_column_09 : reversePack 256 (fun j : Fin 14 => C070_digit j 9)=C070_columnCode 9 := by decide +kernel

private theorem C070_column_10 : reversePack 256 (fun j : Fin 14 => C070_digit j 10)=C070_columnCode 10 := by decide +kernel

private theorem C070_column_11 : reversePack 256 (fun j : Fin 14 => C070_digit j 11)=C070_columnCode 11 := by decide +kernel

private theorem C070_column_12 : reversePack 256 (fun j : Fin 14 => C070_digit j 12)=C070_columnCode 12 := by decide +kernel

private theorem C070_column_13 : reversePack 256 (fun j : Fin 14 => C070_digit j 13)=C070_columnCode 13 := by decide +kernel

theorem C070_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C070_digit j i)=C070_columnCode i := by
  intro i
  fin_cases i
  · exact C070_column_00
  · exact C070_column_01
  · exact C070_column_02
  · exact C070_column_03
  · exact C070_column_04
  · exact C070_column_05
  · exact C070_column_06
  · exact C070_column_07
  · exact C070_column_08
  · exact C070_column_09
  · exact C070_column_10
  · exact C070_column_11
  · exact C070_column_12
  · exact C070_column_13

def C070_data : PackedData 14 5 256 where
  raw := C070_digit
  digit_lt := C070_bound
  rowCode := C070_rowCode
  columnCode := C070_columnCode
  row_binding := C070_row_binding
  column_binding := C070_column_binding

def C073_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 209405708290
  | 1 => 620814665729
  | 2 => 2148401152
  | 3 => 1859240691211
  | 4 => 71403831296
  | 5 => 3271688256
  | 6 => 1867237031936
  | 7 => 70866964480
  | 8 => 1048576
  | 9 => 274886295552
  | 10 => 1073741824
  | 11 => 1653629517824
  | 12 => 2474974904320
  | 13 => 68719476736
  | _ => 0

def C073_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 50331906
  | 1 => 16777216
  | 2 => 1099511627776
  | 3 => 50332676
  | 4 => 72057594037927936
  | 5 => 4398097104899
  | 6 => 73786976294838404099
  | 7 => 18889465931478631187204
  | 8 => 1237940039285383573484339969
  | 9 => 17246978304
  | 10 => 80467311479514295417799049731
  | 11 => 281474976710656
  | 12 => 20599322272598266607823321301251
  | 13 => 317841105086522230005330608384
  | _ => 0

def C073_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40564824043062176838413912638208
  | 1 => 20282414439355237960567895359745
  | 2 => 74003149076985544704
  | 3 => 60926460600302075533284645798659
  | 4 => 17213423872
  | 5 => 309485083608324662148202496
  | 6 => 50397955
  | 7 => 4722366482869678768384
  | 8 => 288230376151711744
  | 9 => 1125899906843648
  | 10 => 16777216
  | 11 => 4398113619971
  | 12 => 16778244
  | 13 => 256
  | _ => 0

def C073_digit (i j : Fin 14) : ℕ := packedDigit 3 (C073_lowColumnCode j) i.val

private theorem C073_bound_00 : ∀ j : Fin 14, C073_digit 0 j < 5 := by decide +kernel

private theorem C073_bound_01 : ∀ j : Fin 14, C073_digit 1 j < 5 := by decide +kernel

private theorem C073_bound_02 : ∀ j : Fin 14, C073_digit 2 j < 5 := by decide +kernel

private theorem C073_bound_03 : ∀ j : Fin 14, C073_digit 3 j < 5 := by decide +kernel

private theorem C073_bound_04 : ∀ j : Fin 14, C073_digit 4 j < 5 := by decide +kernel

private theorem C073_bound_05 : ∀ j : Fin 14, C073_digit 5 j < 5 := by decide +kernel

private theorem C073_bound_06 : ∀ j : Fin 14, C073_digit 6 j < 5 := by decide +kernel

private theorem C073_bound_07 : ∀ j : Fin 14, C073_digit 7 j < 5 := by decide +kernel

private theorem C073_bound_08 : ∀ j : Fin 14, C073_digit 8 j < 5 := by decide +kernel

private theorem C073_bound_09 : ∀ j : Fin 14, C073_digit 9 j < 5 := by decide +kernel

private theorem C073_bound_10 : ∀ j : Fin 14, C073_digit 10 j < 5 := by decide +kernel

private theorem C073_bound_11 : ∀ j : Fin 14, C073_digit 11 j < 5 := by decide +kernel

private theorem C073_bound_12 : ∀ j : Fin 14, C073_digit 12 j < 5 := by decide +kernel

private theorem C073_bound_13 : ∀ j : Fin 14, C073_digit 13 j < 5 := by decide +kernel

theorem C073_bound : ∀ i j : Fin 14, C073_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C073_bound_00 j
  · exact C073_bound_01 j
  · exact C073_bound_02 j
  · exact C073_bound_03 j
  · exact C073_bound_04 j
  · exact C073_bound_05 j
  · exact C073_bound_06 j
  · exact C073_bound_07 j
  · exact C073_bound_08 j
  · exact C073_bound_09 j
  · exact C073_bound_10 j
  · exact C073_bound_11 j
  · exact C073_bound_12 j
  · exact C073_bound_13 j

private theorem C073_row_00 : pack 256 (C073_digit 0)=C073_rowCode 0 := by decide +kernel

private theorem C073_row_01 : pack 256 (C073_digit 1)=C073_rowCode 1 := by decide +kernel

private theorem C073_row_02 : pack 256 (C073_digit 2)=C073_rowCode 2 := by decide +kernel

private theorem C073_row_03 : pack 256 (C073_digit 3)=C073_rowCode 3 := by decide +kernel

private theorem C073_row_04 : pack 256 (C073_digit 4)=C073_rowCode 4 := by decide +kernel

private theorem C073_row_05 : pack 256 (C073_digit 5)=C073_rowCode 5 := by decide +kernel

private theorem C073_row_06 : pack 256 (C073_digit 6)=C073_rowCode 6 := by decide +kernel

private theorem C073_row_07 : pack 256 (C073_digit 7)=C073_rowCode 7 := by decide +kernel

private theorem C073_row_08 : pack 256 (C073_digit 8)=C073_rowCode 8 := by decide +kernel

private theorem C073_row_09 : pack 256 (C073_digit 9)=C073_rowCode 9 := by decide +kernel

private theorem C073_row_10 : pack 256 (C073_digit 10)=C073_rowCode 10 := by decide +kernel

private theorem C073_row_11 : pack 256 (C073_digit 11)=C073_rowCode 11 := by decide +kernel

private theorem C073_row_12 : pack 256 (C073_digit 12)=C073_rowCode 12 := by decide +kernel

private theorem C073_row_13 : pack 256 (C073_digit 13)=C073_rowCode 13 := by decide +kernel

theorem C073_row_binding : ∀ i : Fin 14, pack 256 (C073_digit i)=C073_rowCode i := by
  intro i
  fin_cases i
  · exact C073_row_00
  · exact C073_row_01
  · exact C073_row_02
  · exact C073_row_03
  · exact C073_row_04
  · exact C073_row_05
  · exact C073_row_06
  · exact C073_row_07
  · exact C073_row_08
  · exact C073_row_09
  · exact C073_row_10
  · exact C073_row_11
  · exact C073_row_12
  · exact C073_row_13

private theorem C073_column_00 : reversePack 256 (fun j : Fin 14 => C073_digit j 0)=C073_columnCode 0 := by decide +kernel

private theorem C073_column_01 : reversePack 256 (fun j : Fin 14 => C073_digit j 1)=C073_columnCode 1 := by decide +kernel

private theorem C073_column_02 : reversePack 256 (fun j : Fin 14 => C073_digit j 2)=C073_columnCode 2 := by decide +kernel

private theorem C073_column_03 : reversePack 256 (fun j : Fin 14 => C073_digit j 3)=C073_columnCode 3 := by decide +kernel

private theorem C073_column_04 : reversePack 256 (fun j : Fin 14 => C073_digit j 4)=C073_columnCode 4 := by decide +kernel

private theorem C073_column_05 : reversePack 256 (fun j : Fin 14 => C073_digit j 5)=C073_columnCode 5 := by decide +kernel

private theorem C073_column_06 : reversePack 256 (fun j : Fin 14 => C073_digit j 6)=C073_columnCode 6 := by decide +kernel

private theorem C073_column_07 : reversePack 256 (fun j : Fin 14 => C073_digit j 7)=C073_columnCode 7 := by decide +kernel

private theorem C073_column_08 : reversePack 256 (fun j : Fin 14 => C073_digit j 8)=C073_columnCode 8 := by decide +kernel

private theorem C073_column_09 : reversePack 256 (fun j : Fin 14 => C073_digit j 9)=C073_columnCode 9 := by decide +kernel

private theorem C073_column_10 : reversePack 256 (fun j : Fin 14 => C073_digit j 10)=C073_columnCode 10 := by decide +kernel

private theorem C073_column_11 : reversePack 256 (fun j : Fin 14 => C073_digit j 11)=C073_columnCode 11 := by decide +kernel

private theorem C073_column_12 : reversePack 256 (fun j : Fin 14 => C073_digit j 12)=C073_columnCode 12 := by decide +kernel

private theorem C073_column_13 : reversePack 256 (fun j : Fin 14 => C073_digit j 13)=C073_columnCode 13 := by decide +kernel

theorem C073_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C073_digit j i)=C073_columnCode i := by
  intro i
  fin_cases i
  · exact C073_column_00
  · exact C073_column_01
  · exact C073_column_02
  · exact C073_column_03
  · exact C073_column_04
  · exact C073_column_05
  · exact C073_column_06
  · exact C073_column_07
  · exact C073_column_08
  · exact C073_column_09
  · exact C073_column_10
  · exact C073_column_11
  · exact C073_column_12
  · exact C073_column_13

def C073_data : PackedData 14 5 256 where
  raw := C073_digit
  digit_lt := C073_bound
  rowCode := C073_rowCode
  columnCode := C073_columnCode
  row_binding := C073_row_binding
  column_binding := C073_column_binding

def C075_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1687437751810
  | 1 => 233159575553
  | 2 => 1924329910272
  | 3 => 166470877696
  | 4 => 1787831517184
  | 5 => 6391307
  | 6 => 2202278035456
  | 7 => 550846464064
  | 8 => 1786706411520
  | 9 => 38654705664
  | 10 => 1099578736640
  | 11 => 1649292607488
  | 12 => 1653629517824
  | 13 => 2474974904320
  | _ => 0

def C075_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 3298534883586
  | 1 => 1099511627776
  | 2 => 72057594037927936
  | 3 => 3298551661571
  | 4 => 73786976294838404099
  | 5 => 288233674686595329
  | 6 => 17246978304
  | 7 => 1237940039285383573484339969
  | 8 => 317226970770229774516509409539
  | 9 => 65796
  | 10 => 20599322272598266607823321301251
  | 11 => 18889465931478631187204
  | 12 => 81129638414643575183945047999232
  | 13 => 81368253775085991388762119274499
  | _ => 0

def C075_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40564822848266346169255413940227
  | 1 => 20282414458262934461139032146688
  | 2 => 14167099451911765492739
  | 3 => 1208926108691629330334208
  | 4 => 288233674703372803
  | 5 => 60926460600302075529968880713728
  | 6 => 2199073587204
  | 7 => 309485083608322463091392513
  | 8 => 18889465931478580855299
  | 9 => 67371008
  | 10 => 4398046511106
  | 11 => 1126999418470403
  | 12 => 4398113619971
  | 13 => 16778244
  | _ => 0

def C075_digit (i j : Fin 14) : ℕ := packedDigit 3 (C075_lowColumnCode j) i.val

private theorem C075_bound_00 : ∀ j : Fin 14, C075_digit 0 j < 5 := by decide +kernel

private theorem C075_bound_01 : ∀ j : Fin 14, C075_digit 1 j < 5 := by decide +kernel

private theorem C075_bound_02 : ∀ j : Fin 14, C075_digit 2 j < 5 := by decide +kernel

private theorem C075_bound_03 : ∀ j : Fin 14, C075_digit 3 j < 5 := by decide +kernel

private theorem C075_bound_04 : ∀ j : Fin 14, C075_digit 4 j < 5 := by decide +kernel

private theorem C075_bound_05 : ∀ j : Fin 14, C075_digit 5 j < 5 := by decide +kernel

private theorem C075_bound_06 : ∀ j : Fin 14, C075_digit 6 j < 5 := by decide +kernel

private theorem C075_bound_07 : ∀ j : Fin 14, C075_digit 7 j < 5 := by decide +kernel

private theorem C075_bound_08 : ∀ j : Fin 14, C075_digit 8 j < 5 := by decide +kernel

private theorem C075_bound_09 : ∀ j : Fin 14, C075_digit 9 j < 5 := by decide +kernel

private theorem C075_bound_10 : ∀ j : Fin 14, C075_digit 10 j < 5 := by decide +kernel

private theorem C075_bound_11 : ∀ j : Fin 14, C075_digit 11 j < 5 := by decide +kernel

private theorem C075_bound_12 : ∀ j : Fin 14, C075_digit 12 j < 5 := by decide +kernel

private theorem C075_bound_13 : ∀ j : Fin 14, C075_digit 13 j < 5 := by decide +kernel

theorem C075_bound : ∀ i j : Fin 14, C075_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C075_bound_00 j
  · exact C075_bound_01 j
  · exact C075_bound_02 j
  · exact C075_bound_03 j
  · exact C075_bound_04 j
  · exact C075_bound_05 j
  · exact C075_bound_06 j
  · exact C075_bound_07 j
  · exact C075_bound_08 j
  · exact C075_bound_09 j
  · exact C075_bound_10 j
  · exact C075_bound_11 j
  · exact C075_bound_12 j
  · exact C075_bound_13 j

private theorem C075_row_00 : pack 256 (C075_digit 0)=C075_rowCode 0 := by decide +kernel

private theorem C075_row_01 : pack 256 (C075_digit 1)=C075_rowCode 1 := by decide +kernel

private theorem C075_row_02 : pack 256 (C075_digit 2)=C075_rowCode 2 := by decide +kernel

private theorem C075_row_03 : pack 256 (C075_digit 3)=C075_rowCode 3 := by decide +kernel

private theorem C075_row_04 : pack 256 (C075_digit 4)=C075_rowCode 4 := by decide +kernel

private theorem C075_row_05 : pack 256 (C075_digit 5)=C075_rowCode 5 := by decide +kernel

private theorem C075_row_06 : pack 256 (C075_digit 6)=C075_rowCode 6 := by decide +kernel

private theorem C075_row_07 : pack 256 (C075_digit 7)=C075_rowCode 7 := by decide +kernel

private theorem C075_row_08 : pack 256 (C075_digit 8)=C075_rowCode 8 := by decide +kernel

private theorem C075_row_09 : pack 256 (C075_digit 9)=C075_rowCode 9 := by decide +kernel

private theorem C075_row_10 : pack 256 (C075_digit 10)=C075_rowCode 10 := by decide +kernel

private theorem C075_row_11 : pack 256 (C075_digit 11)=C075_rowCode 11 := by decide +kernel

private theorem C075_row_12 : pack 256 (C075_digit 12)=C075_rowCode 12 := by decide +kernel

private theorem C075_row_13 : pack 256 (C075_digit 13)=C075_rowCode 13 := by decide +kernel

theorem C075_row_binding : ∀ i : Fin 14, pack 256 (C075_digit i)=C075_rowCode i := by
  intro i
  fin_cases i
  · exact C075_row_00
  · exact C075_row_01
  · exact C075_row_02
  · exact C075_row_03
  · exact C075_row_04
  · exact C075_row_05
  · exact C075_row_06
  · exact C075_row_07
  · exact C075_row_08
  · exact C075_row_09
  · exact C075_row_10
  · exact C075_row_11
  · exact C075_row_12
  · exact C075_row_13

private theorem C075_column_00 : reversePack 256 (fun j : Fin 14 => C075_digit j 0)=C075_columnCode 0 := by decide +kernel

private theorem C075_column_01 : reversePack 256 (fun j : Fin 14 => C075_digit j 1)=C075_columnCode 1 := by decide +kernel

private theorem C075_column_02 : reversePack 256 (fun j : Fin 14 => C075_digit j 2)=C075_columnCode 2 := by decide +kernel

private theorem C075_column_03 : reversePack 256 (fun j : Fin 14 => C075_digit j 3)=C075_columnCode 3 := by decide +kernel

private theorem C075_column_04 : reversePack 256 (fun j : Fin 14 => C075_digit j 4)=C075_columnCode 4 := by decide +kernel

private theorem C075_column_05 : reversePack 256 (fun j : Fin 14 => C075_digit j 5)=C075_columnCode 5 := by decide +kernel

private theorem C075_column_06 : reversePack 256 (fun j : Fin 14 => C075_digit j 6)=C075_columnCode 6 := by decide +kernel

private theorem C075_column_07 : reversePack 256 (fun j : Fin 14 => C075_digit j 7)=C075_columnCode 7 := by decide +kernel

private theorem C075_column_08 : reversePack 256 (fun j : Fin 14 => C075_digit j 8)=C075_columnCode 8 := by decide +kernel

private theorem C075_column_09 : reversePack 256 (fun j : Fin 14 => C075_digit j 9)=C075_columnCode 9 := by decide +kernel

private theorem C075_column_10 : reversePack 256 (fun j : Fin 14 => C075_digit j 10)=C075_columnCode 10 := by decide +kernel

private theorem C075_column_11 : reversePack 256 (fun j : Fin 14 => C075_digit j 11)=C075_columnCode 11 := by decide +kernel

private theorem C075_column_12 : reversePack 256 (fun j : Fin 14 => C075_digit j 12)=C075_columnCode 12 := by decide +kernel

private theorem C075_column_13 : reversePack 256 (fun j : Fin 14 => C075_digit j 13)=C075_columnCode 13 := by decide +kernel

theorem C075_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C075_digit j i)=C075_columnCode i := by
  intro i
  fin_cases i
  · exact C075_column_00
  · exact C075_column_01
  · exact C075_column_02
  · exact C075_column_03
  · exact C075_column_04
  · exact C075_column_05
  · exact C075_column_06
  · exact C075_column_07
  · exact C075_column_08
  · exact C075_column_09
  · exact C075_column_10
  · exact C075_column_11
  · exact C075_column_12
  · exact C075_column_13

def C075_data : PackedData 14 5 256 where
  raw := C075_digit
  digit_lt := C075_bound
  rowCode := C075_rowCode
  columnCode := C075_columnCode
  row_binding := C075_row_binding
  column_binding := C075_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches07

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches08
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C077_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 94781641249
  | 1 => 2503052694553
  | 2 => 773119281152
  | 3 => 2304693350425
  | 4 => 755918438400
  | 5 => 1666447575040
  | 6 => 1273457803264
  | 7 => 551903313920
  | 8 => 2199079878656
  | 9 => 549789434914
  | 10 => 274886295552
  | 11 => 2267744960576
  | 12 => 2474974904320
  | 13 => 1649292607488
  | _ => 0

def C077_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 9444732965739307204865
  | 1 => 18889465931478631187204
  | 2 => 309485009821345068724781056
  | 3 => 9444732970137337201153
  | 4 => 288230376202043649
  | 5 => 1237949484018346014239883778
  | 6 => 1099561960451
  | 7 => 81129952735375121731604197934083
  | 8 => 20282409613151743621907703988481
  | 9 => 50331906
  | 10 => 79228162514409015731606782720
  | 11 => 1128098997338883
  | 12 => 317226970770157716922454705153
  | 13 => 61165379405847580085502200579072
  | _ => 0

def C077_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599323467394024378282811785472
  | 1 => 20520096513805651994383212545028
  | 2 => 4835703279585516117426945
  | 3 => 20520094105417120136976933323012
  | 4 => 562949953422081
  | 5 => 4835703350516110736883715
  | 6 => 33817090
  | 7 => 18889465931478614409217
  | 8 => 847723465015300
  | 9 => 40881734275248930917873470144513
  | 10 => 1125899906843648
  | 11 => 309485083608602838539698436
  | 12 => 16778244
  | 13 => 1126999418470403
  | _ => 0

def C077_digit (i j : Fin 14) : ℕ := packedDigit 3 (C077_lowColumnCode j) i.val

private theorem C077_bound_00 : ∀ j : Fin 14, C077_digit 0 j < 5 := by decide +kernel

private theorem C077_bound_01 : ∀ j : Fin 14, C077_digit 1 j < 5 := by decide +kernel

private theorem C077_bound_02 : ∀ j : Fin 14, C077_digit 2 j < 5 := by decide +kernel

private theorem C077_bound_03 : ∀ j : Fin 14, C077_digit 3 j < 5 := by decide +kernel

private theorem C077_bound_04 : ∀ j : Fin 14, C077_digit 4 j < 5 := by decide +kernel

private theorem C077_bound_05 : ∀ j : Fin 14, C077_digit 5 j < 5 := by decide +kernel

private theorem C077_bound_06 : ∀ j : Fin 14, C077_digit 6 j < 5 := by decide +kernel

private theorem C077_bound_07 : ∀ j : Fin 14, C077_digit 7 j < 5 := by decide +kernel

private theorem C077_bound_08 : ∀ j : Fin 14, C077_digit 8 j < 5 := by decide +kernel

private theorem C077_bound_09 : ∀ j : Fin 14, C077_digit 9 j < 5 := by decide +kernel

private theorem C077_bound_10 : ∀ j : Fin 14, C077_digit 10 j < 5 := by decide +kernel

private theorem C077_bound_11 : ∀ j : Fin 14, C077_digit 11 j < 5 := by decide +kernel

private theorem C077_bound_12 : ∀ j : Fin 14, C077_digit 12 j < 5 := by decide +kernel

private theorem C077_bound_13 : ∀ j : Fin 14, C077_digit 13 j < 5 := by decide +kernel

theorem C077_bound : ∀ i j : Fin 14, C077_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C077_bound_00 j
  · exact C077_bound_01 j
  · exact C077_bound_02 j
  · exact C077_bound_03 j
  · exact C077_bound_04 j
  · exact C077_bound_05 j
  · exact C077_bound_06 j
  · exact C077_bound_07 j
  · exact C077_bound_08 j
  · exact C077_bound_09 j
  · exact C077_bound_10 j
  · exact C077_bound_11 j
  · exact C077_bound_12 j
  · exact C077_bound_13 j

private theorem C077_row_00 : pack 256 (C077_digit 0)=C077_rowCode 0 := by decide +kernel

private theorem C077_row_01 : pack 256 (C077_digit 1)=C077_rowCode 1 := by decide +kernel

private theorem C077_row_02 : pack 256 (C077_digit 2)=C077_rowCode 2 := by decide +kernel

private theorem C077_row_03 : pack 256 (C077_digit 3)=C077_rowCode 3 := by decide +kernel

private theorem C077_row_04 : pack 256 (C077_digit 4)=C077_rowCode 4 := by decide +kernel

private theorem C077_row_05 : pack 256 (C077_digit 5)=C077_rowCode 5 := by decide +kernel

private theorem C077_row_06 : pack 256 (C077_digit 6)=C077_rowCode 6 := by decide +kernel

private theorem C077_row_07 : pack 256 (C077_digit 7)=C077_rowCode 7 := by decide +kernel

private theorem C077_row_08 : pack 256 (C077_digit 8)=C077_rowCode 8 := by decide +kernel

private theorem C077_row_09 : pack 256 (C077_digit 9)=C077_rowCode 9 := by decide +kernel

private theorem C077_row_10 : pack 256 (C077_digit 10)=C077_rowCode 10 := by decide +kernel

private theorem C077_row_11 : pack 256 (C077_digit 11)=C077_rowCode 11 := by decide +kernel

private theorem C077_row_12 : pack 256 (C077_digit 12)=C077_rowCode 12 := by decide +kernel

private theorem C077_row_13 : pack 256 (C077_digit 13)=C077_rowCode 13 := by decide +kernel

theorem C077_row_binding : ∀ i : Fin 14, pack 256 (C077_digit i)=C077_rowCode i := by
  intro i
  fin_cases i
  · exact C077_row_00
  · exact C077_row_01
  · exact C077_row_02
  · exact C077_row_03
  · exact C077_row_04
  · exact C077_row_05
  · exact C077_row_06
  · exact C077_row_07
  · exact C077_row_08
  · exact C077_row_09
  · exact C077_row_10
  · exact C077_row_11
  · exact C077_row_12
  · exact C077_row_13

private theorem C077_column_00 : reversePack 256 (fun j : Fin 14 => C077_digit j 0)=C077_columnCode 0 := by decide +kernel

private theorem C077_column_01 : reversePack 256 (fun j : Fin 14 => C077_digit j 1)=C077_columnCode 1 := by decide +kernel

private theorem C077_column_02 : reversePack 256 (fun j : Fin 14 => C077_digit j 2)=C077_columnCode 2 := by decide +kernel

private theorem C077_column_03 : reversePack 256 (fun j : Fin 14 => C077_digit j 3)=C077_columnCode 3 := by decide +kernel

private theorem C077_column_04 : reversePack 256 (fun j : Fin 14 => C077_digit j 4)=C077_columnCode 4 := by decide +kernel

private theorem C077_column_05 : reversePack 256 (fun j : Fin 14 => C077_digit j 5)=C077_columnCode 5 := by decide +kernel

private theorem C077_column_06 : reversePack 256 (fun j : Fin 14 => C077_digit j 6)=C077_columnCode 6 := by decide +kernel

private theorem C077_column_07 : reversePack 256 (fun j : Fin 14 => C077_digit j 7)=C077_columnCode 7 := by decide +kernel

private theorem C077_column_08 : reversePack 256 (fun j : Fin 14 => C077_digit j 8)=C077_columnCode 8 := by decide +kernel

private theorem C077_column_09 : reversePack 256 (fun j : Fin 14 => C077_digit j 9)=C077_columnCode 9 := by decide +kernel

private theorem C077_column_10 : reversePack 256 (fun j : Fin 14 => C077_digit j 10)=C077_columnCode 10 := by decide +kernel

private theorem C077_column_11 : reversePack 256 (fun j : Fin 14 => C077_digit j 11)=C077_columnCode 11 := by decide +kernel

private theorem C077_column_12 : reversePack 256 (fun j : Fin 14 => C077_digit j 12)=C077_columnCode 12 := by decide +kernel

private theorem C077_column_13 : reversePack 256 (fun j : Fin 14 => C077_digit j 13)=C077_columnCode 13 := by decide +kernel

theorem C077_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C077_digit j i)=C077_columnCode i := by
  intro i
  fin_cases i
  · exact C077_column_00
  · exact C077_column_01
  · exact C077_column_02
  · exact C077_column_03
  · exact C077_column_04
  · exact C077_column_05
  · exact C077_column_06
  · exact C077_column_07
  · exact C077_column_08
  · exact C077_column_09
  · exact C077_column_10
  · exact C077_column_11
  · exact C077_column_12
  · exact C077_column_13

def C077_data : PackedData 14 5 256 where
  raw := C077_digit
  digit_lt := C077_bound
  rowCode := C077_rowCode
  columnCode := C077_columnCode
  row_binding := C077_row_binding
  column_binding := C077_column_binding

def C078_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1729933415961
  | 1 => 310597525514
  | 2 => 1748091652124
  | 3 => 2336468500480
  | 4 => 1892372295705
  | 5 => 2199079878656
  | 6 => 1666447575040
  | 7 => 274886295552
  | 8 => 1273457803264
  | 9 => 551903313920
  | 10 => 549789434914
  | 11 => 1649292607488
  | 12 => 2267744960576
  | 13 => 2474974904320
  | _ => 0

def C078_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2417851639229262644642305
  | 1 => 4835703278458529583923459
  | 2 => 79228162514264337593543950336
  | 3 => 2417851640355158256517123
  | 4 => 18889465931491466019329
  | 5 => 316915067908696579645410313218
  | 6 => 281487861613316
  | 7 => 80466102553837951547475165184
  | 8 => 311902861460577634199142656
  | 9 => 12884902401
  | 10 => 20282409613133296877842551013635
  | 11 => 73787539261971694593
  | 12 => 81208866577158127751919038432257
  | 13 => 81447480733378283515851523162115
  | _ => 0

def C078_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20520097722731470482012968648963
  | 1 => 40644047379336341301412407542784
  | 2 => 81367327756797560177410066022659
  | 3 => 844424930132484
  | 4 => 20520094105417119574026979902211
  | 5 => 847723465015300
  | 6 => 4835703350516110736883715
  | 7 => 1125899906843648
  | 8 => 33817090
  | 9 => 18889465931478614409217
  | 10 => 40881734275248930917873470144513
  | 11 => 1126999418470403
  | 12 => 309485083608602838539698436
  | 13 => 16778244
  | _ => 0

def C078_digit (i j : Fin 14) : ℕ := packedDigit 3 (C078_lowColumnCode j) i.val

private theorem C078_bound_00 : ∀ j : Fin 14, C078_digit 0 j < 5 := by decide +kernel

private theorem C078_bound_01 : ∀ j : Fin 14, C078_digit 1 j < 5 := by decide +kernel

private theorem C078_bound_02 : ∀ j : Fin 14, C078_digit 2 j < 5 := by decide +kernel

private theorem C078_bound_03 : ∀ j : Fin 14, C078_digit 3 j < 5 := by decide +kernel

private theorem C078_bound_04 : ∀ j : Fin 14, C078_digit 4 j < 5 := by decide +kernel

private theorem C078_bound_05 : ∀ j : Fin 14, C078_digit 5 j < 5 := by decide +kernel

private theorem C078_bound_06 : ∀ j : Fin 14, C078_digit 6 j < 5 := by decide +kernel

private theorem C078_bound_07 : ∀ j : Fin 14, C078_digit 7 j < 5 := by decide +kernel

private theorem C078_bound_08 : ∀ j : Fin 14, C078_digit 8 j < 5 := by decide +kernel

private theorem C078_bound_09 : ∀ j : Fin 14, C078_digit 9 j < 5 := by decide +kernel

private theorem C078_bound_10 : ∀ j : Fin 14, C078_digit 10 j < 5 := by decide +kernel

private theorem C078_bound_11 : ∀ j : Fin 14, C078_digit 11 j < 5 := by decide +kernel

private theorem C078_bound_12 : ∀ j : Fin 14, C078_digit 12 j < 5 := by decide +kernel

private theorem C078_bound_13 : ∀ j : Fin 14, C078_digit 13 j < 5 := by decide +kernel

theorem C078_bound : ∀ i j : Fin 14, C078_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C078_bound_00 j
  · exact C078_bound_01 j
  · exact C078_bound_02 j
  · exact C078_bound_03 j
  · exact C078_bound_04 j
  · exact C078_bound_05 j
  · exact C078_bound_06 j
  · exact C078_bound_07 j
  · exact C078_bound_08 j
  · exact C078_bound_09 j
  · exact C078_bound_10 j
  · exact C078_bound_11 j
  · exact C078_bound_12 j
  · exact C078_bound_13 j

private theorem C078_row_00 : pack 256 (C078_digit 0)=C078_rowCode 0 := by decide +kernel

private theorem C078_row_01 : pack 256 (C078_digit 1)=C078_rowCode 1 := by decide +kernel

private theorem C078_row_02 : pack 256 (C078_digit 2)=C078_rowCode 2 := by decide +kernel

private theorem C078_row_03 : pack 256 (C078_digit 3)=C078_rowCode 3 := by decide +kernel

private theorem C078_row_04 : pack 256 (C078_digit 4)=C078_rowCode 4 := by decide +kernel

private theorem C078_row_05 : pack 256 (C078_digit 5)=C078_rowCode 5 := by decide +kernel

private theorem C078_row_06 : pack 256 (C078_digit 6)=C078_rowCode 6 := by decide +kernel

private theorem C078_row_07 : pack 256 (C078_digit 7)=C078_rowCode 7 := by decide +kernel

private theorem C078_row_08 : pack 256 (C078_digit 8)=C078_rowCode 8 := by decide +kernel

private theorem C078_row_09 : pack 256 (C078_digit 9)=C078_rowCode 9 := by decide +kernel

private theorem C078_row_10 : pack 256 (C078_digit 10)=C078_rowCode 10 := by decide +kernel

private theorem C078_row_11 : pack 256 (C078_digit 11)=C078_rowCode 11 := by decide +kernel

private theorem C078_row_12 : pack 256 (C078_digit 12)=C078_rowCode 12 := by decide +kernel

private theorem C078_row_13 : pack 256 (C078_digit 13)=C078_rowCode 13 := by decide +kernel

theorem C078_row_binding : ∀ i : Fin 14, pack 256 (C078_digit i)=C078_rowCode i := by
  intro i
  fin_cases i
  · exact C078_row_00
  · exact C078_row_01
  · exact C078_row_02
  · exact C078_row_03
  · exact C078_row_04
  · exact C078_row_05
  · exact C078_row_06
  · exact C078_row_07
  · exact C078_row_08
  · exact C078_row_09
  · exact C078_row_10
  · exact C078_row_11
  · exact C078_row_12
  · exact C078_row_13

private theorem C078_column_00 : reversePack 256 (fun j : Fin 14 => C078_digit j 0)=C078_columnCode 0 := by decide +kernel

private theorem C078_column_01 : reversePack 256 (fun j : Fin 14 => C078_digit j 1)=C078_columnCode 1 := by decide +kernel

private theorem C078_column_02 : reversePack 256 (fun j : Fin 14 => C078_digit j 2)=C078_columnCode 2 := by decide +kernel

private theorem C078_column_03 : reversePack 256 (fun j : Fin 14 => C078_digit j 3)=C078_columnCode 3 := by decide +kernel

private theorem C078_column_04 : reversePack 256 (fun j : Fin 14 => C078_digit j 4)=C078_columnCode 4 := by decide +kernel

private theorem C078_column_05 : reversePack 256 (fun j : Fin 14 => C078_digit j 5)=C078_columnCode 5 := by decide +kernel

private theorem C078_column_06 : reversePack 256 (fun j : Fin 14 => C078_digit j 6)=C078_columnCode 6 := by decide +kernel

private theorem C078_column_07 : reversePack 256 (fun j : Fin 14 => C078_digit j 7)=C078_columnCode 7 := by decide +kernel

private theorem C078_column_08 : reversePack 256 (fun j : Fin 14 => C078_digit j 8)=C078_columnCode 8 := by decide +kernel

private theorem C078_column_09 : reversePack 256 (fun j : Fin 14 => C078_digit j 9)=C078_columnCode 9 := by decide +kernel

private theorem C078_column_10 : reversePack 256 (fun j : Fin 14 => C078_digit j 10)=C078_columnCode 10 := by decide +kernel

private theorem C078_column_11 : reversePack 256 (fun j : Fin 14 => C078_digit j 11)=C078_columnCode 11 := by decide +kernel

private theorem C078_column_12 : reversePack 256 (fun j : Fin 14 => C078_digit j 12)=C078_columnCode 12 := by decide +kernel

private theorem C078_column_13 : reversePack 256 (fun j : Fin 14 => C078_digit j 13)=C078_columnCode 13 := by decide +kernel

theorem C078_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C078_digit j i)=C078_columnCode i := by
  intro i
  fin_cases i
  · exact C078_column_00
  · exact C078_column_01
  · exact C078_column_02
  · exact C078_column_03
  · exact C078_column_04
  · exact C078_column_05
  · exact C078_column_06
  · exact C078_column_07
  · exact C078_column_08
  · exact C078_column_09
  · exact C078_column_10
  · exact C078_column_11
  · exact C078_column_12
  · exact C078_column_13

def C078_data : PackedData 14 5 256 where
  raw := C078_digit
  digit_lt := C078_bound
  rowCode := C078_rowCode
  columnCode := C078_columnCode
  row_binding := C078_row_binding
  column_binding := C078_column_binding

def C079_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1649559781578
  | 1 => 235288929945
  | 2 => 1172526178432
  | 3 => 275987319004
  | 4 => 2477172818048
  | 5 => 1963245449433
  | 6 => 1236954841280
  | 7 => 704379193472
  | 8 => 1305670062080
  | 9 => 627065225216
  | 10 => 550846464064
  | 11 => 1653604451618
  | 12 => 2267744960576
  | 13 => 2474974904320
  | _ => 0

def C079_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 618970019642691237028299010
  | 1 => 1237940039285383573484339969
  | 2 => 80467311479514295417799049731
  | 3 => 618970019930920513668383488
  | 4 => 18446747372311675396
  | 5 => 317845940790016579842001272833
  | 6 => 72060892572812291
  | 7 => 80466102553694400404535640579
  | 8 => 620178945462306978565980161
  | 9 => 3298534883586
  | 10 => 20283648752616775423262273569536
  | 11 => 4722510602455767581440
  | 12 => 81208866581898797431026645795584
  | 13 => 81447480733378355290875300544515
  | _ => 0

def C079_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40644975843755198914561656750083
  | 1 => 20520716697436586729822597874432
  | 2 => 618979519715888097935753474
  | 3 => 81368256211771683417445107762176
  | 4 => 618970074982925657163432964
  | 5 => 20521022560391244221436989277187
  | 6 => 928455066358086303546868226
  | 7 => 623805778334001419268522497
  | 8 => 4722366482869645214466
  | 9 => 65793
  | 10 => 309485083608322463091392513
  | 11 => 40882972215306664168122052771843
  | 12 => 309485083608602838539698436
  | 13 => 16778244
  | _ => 0

def C079_digit (i j : Fin 14) : ℕ := packedDigit 3 (C079_lowColumnCode j) i.val

private theorem C079_bound_00 : ∀ j : Fin 14, C079_digit 0 j < 5 := by decide +kernel

private theorem C079_bound_01 : ∀ j : Fin 14, C079_digit 1 j < 5 := by decide +kernel

private theorem C079_bound_02 : ∀ j : Fin 14, C079_digit 2 j < 5 := by decide +kernel

private theorem C079_bound_03 : ∀ j : Fin 14, C079_digit 3 j < 5 := by decide +kernel

private theorem C079_bound_04 : ∀ j : Fin 14, C079_digit 4 j < 5 := by decide +kernel

private theorem C079_bound_05 : ∀ j : Fin 14, C079_digit 5 j < 5 := by decide +kernel

private theorem C079_bound_06 : ∀ j : Fin 14, C079_digit 6 j < 5 := by decide +kernel

private theorem C079_bound_07 : ∀ j : Fin 14, C079_digit 7 j < 5 := by decide +kernel

private theorem C079_bound_08 : ∀ j : Fin 14, C079_digit 8 j < 5 := by decide +kernel

private theorem C079_bound_09 : ∀ j : Fin 14, C079_digit 9 j < 5 := by decide +kernel

private theorem C079_bound_10 : ∀ j : Fin 14, C079_digit 10 j < 5 := by decide +kernel

private theorem C079_bound_11 : ∀ j : Fin 14, C079_digit 11 j < 5 := by decide +kernel

private theorem C079_bound_12 : ∀ j : Fin 14, C079_digit 12 j < 5 := by decide +kernel

private theorem C079_bound_13 : ∀ j : Fin 14, C079_digit 13 j < 5 := by decide +kernel

theorem C079_bound : ∀ i j : Fin 14, C079_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C079_bound_00 j
  · exact C079_bound_01 j
  · exact C079_bound_02 j
  · exact C079_bound_03 j
  · exact C079_bound_04 j
  · exact C079_bound_05 j
  · exact C079_bound_06 j
  · exact C079_bound_07 j
  · exact C079_bound_08 j
  · exact C079_bound_09 j
  · exact C079_bound_10 j
  · exact C079_bound_11 j
  · exact C079_bound_12 j
  · exact C079_bound_13 j

private theorem C079_row_00 : pack 256 (C079_digit 0)=C079_rowCode 0 := by decide +kernel

private theorem C079_row_01 : pack 256 (C079_digit 1)=C079_rowCode 1 := by decide +kernel

private theorem C079_row_02 : pack 256 (C079_digit 2)=C079_rowCode 2 := by decide +kernel

private theorem C079_row_03 : pack 256 (C079_digit 3)=C079_rowCode 3 := by decide +kernel

private theorem C079_row_04 : pack 256 (C079_digit 4)=C079_rowCode 4 := by decide +kernel

private theorem C079_row_05 : pack 256 (C079_digit 5)=C079_rowCode 5 := by decide +kernel

private theorem C079_row_06 : pack 256 (C079_digit 6)=C079_rowCode 6 := by decide +kernel

private theorem C079_row_07 : pack 256 (C079_digit 7)=C079_rowCode 7 := by decide +kernel

private theorem C079_row_08 : pack 256 (C079_digit 8)=C079_rowCode 8 := by decide +kernel

private theorem C079_row_09 : pack 256 (C079_digit 9)=C079_rowCode 9 := by decide +kernel

private theorem C079_row_10 : pack 256 (C079_digit 10)=C079_rowCode 10 := by decide +kernel

private theorem C079_row_11 : pack 256 (C079_digit 11)=C079_rowCode 11 := by decide +kernel

private theorem C079_row_12 : pack 256 (C079_digit 12)=C079_rowCode 12 := by decide +kernel

private theorem C079_row_13 : pack 256 (C079_digit 13)=C079_rowCode 13 := by decide +kernel

theorem C079_row_binding : ∀ i : Fin 14, pack 256 (C079_digit i)=C079_rowCode i := by
  intro i
  fin_cases i
  · exact C079_row_00
  · exact C079_row_01
  · exact C079_row_02
  · exact C079_row_03
  · exact C079_row_04
  · exact C079_row_05
  · exact C079_row_06
  · exact C079_row_07
  · exact C079_row_08
  · exact C079_row_09
  · exact C079_row_10
  · exact C079_row_11
  · exact C079_row_12
  · exact C079_row_13

private theorem C079_column_00 : reversePack 256 (fun j : Fin 14 => C079_digit j 0)=C079_columnCode 0 := by decide +kernel

private theorem C079_column_01 : reversePack 256 (fun j : Fin 14 => C079_digit j 1)=C079_columnCode 1 := by decide +kernel

private theorem C079_column_02 : reversePack 256 (fun j : Fin 14 => C079_digit j 2)=C079_columnCode 2 := by decide +kernel

private theorem C079_column_03 : reversePack 256 (fun j : Fin 14 => C079_digit j 3)=C079_columnCode 3 := by decide +kernel

private theorem C079_column_04 : reversePack 256 (fun j : Fin 14 => C079_digit j 4)=C079_columnCode 4 := by decide +kernel

private theorem C079_column_05 : reversePack 256 (fun j : Fin 14 => C079_digit j 5)=C079_columnCode 5 := by decide +kernel

private theorem C079_column_06 : reversePack 256 (fun j : Fin 14 => C079_digit j 6)=C079_columnCode 6 := by decide +kernel

private theorem C079_column_07 : reversePack 256 (fun j : Fin 14 => C079_digit j 7)=C079_columnCode 7 := by decide +kernel

private theorem C079_column_08 : reversePack 256 (fun j : Fin 14 => C079_digit j 8)=C079_columnCode 8 := by decide +kernel

private theorem C079_column_09 : reversePack 256 (fun j : Fin 14 => C079_digit j 9)=C079_columnCode 9 := by decide +kernel

private theorem C079_column_10 : reversePack 256 (fun j : Fin 14 => C079_digit j 10)=C079_columnCode 10 := by decide +kernel

private theorem C079_column_11 : reversePack 256 (fun j : Fin 14 => C079_digit j 11)=C079_columnCode 11 := by decide +kernel

private theorem C079_column_12 : reversePack 256 (fun j : Fin 14 => C079_digit j 12)=C079_columnCode 12 := by decide +kernel

private theorem C079_column_13 : reversePack 256 (fun j : Fin 14 => C079_digit j 13)=C079_columnCode 13 := by decide +kernel

theorem C079_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C079_digit j i)=C079_columnCode i := by
  intro i
  fin_cases i
  · exact C079_column_00
  · exact C079_column_01
  · exact C079_column_02
  · exact C079_column_03
  · exact C079_column_04
  · exact C079_column_05
  · exact C079_column_06
  · exact C079_column_07
  · exact C079_column_08
  · exact C079_column_09
  · exact C079_column_10
  · exact C079_column_11
  · exact C079_column_12
  · exact C079_column_13

def C079_data : PackedData 14 5 256 where
  raw := C079_digit
  digit_lt := C079_bound
  rowCode := C079_rowCode
  columnCode := C079_columnCode
  row_binding := C079_row_binding
  column_binding := C079_column_binding

def C080_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2423771698314
  | 1 => 1126896632009
  | 2 => 2226211622916
  | 3 => 2201196008209
  | 4 => 73073169041
  | 5 => 1236954841280
  | 6 => 1305670062080
  | 7 => 627065225216
  | 8 => 1963245449433
  | 9 => 550846464064
  | 10 => 704379193472
  | 11 => 2267744960576
  | 12 => 2474974904320
  | 13 => 1653604451618
  | _ => 0

def C080_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40564819207321787591972524130562
  | 1 => 81129638414662021928018757288193
  | 2 => 81129950322245848988514045133570
  | 3 => 40564824043006619306415513141250
  | 4 => 55340513700417175553
  | 5 => 60848470396661221429681831740418
  | 6 => 1208981159846850303557891
  | 7 => 81129950317541929248627188040192
  | 8 => 40564819212062600818924468830212
  | 9 => 55340232221128786946
  | 10 => 81208866581917099492564246003969
  | 11 => 2417925498263147225744130
  | 12 => 317224552992377805218374483971
  | 13 => 61165380614754952954953859334660
  | _ => 0

def C080_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40644668762448363253089676952324
  | 1 => 20362566221269258393602995978242
  | 2 => 81129638419384605713968453058564
  | 3 => 20442105082423011936128638910468
  | 4 => 20441486112348029015969117503744
  | 5 => 928455066358086303546868226
  | 6 => 4722366482869645214466
  | 7 => 65793
  | 8 => 20521022560391244221436989277187
  | 9 => 309485083608322463091392513
  | 10 => 623805778334001419268522497
  | 11 => 309485083608602838539698436
  | 12 => 16778244
  | 13 => 40882972215306664168122052771843
  | _ => 0

def C080_digit (i j : Fin 14) : ℕ := packedDigit 3 (C080_lowColumnCode j) i.val

private theorem C080_bound_00 : ∀ j : Fin 14, C080_digit 0 j < 5 := by decide +kernel

private theorem C080_bound_01 : ∀ j : Fin 14, C080_digit 1 j < 5 := by decide +kernel

private theorem C080_bound_02 : ∀ j : Fin 14, C080_digit 2 j < 5 := by decide +kernel

private theorem C080_bound_03 : ∀ j : Fin 14, C080_digit 3 j < 5 := by decide +kernel

private theorem C080_bound_04 : ∀ j : Fin 14, C080_digit 4 j < 5 := by decide +kernel

private theorem C080_bound_05 : ∀ j : Fin 14, C080_digit 5 j < 5 := by decide +kernel

private theorem C080_bound_06 : ∀ j : Fin 14, C080_digit 6 j < 5 := by decide +kernel

private theorem C080_bound_07 : ∀ j : Fin 14, C080_digit 7 j < 5 := by decide +kernel

private theorem C080_bound_08 : ∀ j : Fin 14, C080_digit 8 j < 5 := by decide +kernel

private theorem C080_bound_09 : ∀ j : Fin 14, C080_digit 9 j < 5 := by decide +kernel

private theorem C080_bound_10 : ∀ j : Fin 14, C080_digit 10 j < 5 := by decide +kernel

private theorem C080_bound_11 : ∀ j : Fin 14, C080_digit 11 j < 5 := by decide +kernel

private theorem C080_bound_12 : ∀ j : Fin 14, C080_digit 12 j < 5 := by decide +kernel

private theorem C080_bound_13 : ∀ j : Fin 14, C080_digit 13 j < 5 := by decide +kernel

theorem C080_bound : ∀ i j : Fin 14, C080_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C080_bound_00 j
  · exact C080_bound_01 j
  · exact C080_bound_02 j
  · exact C080_bound_03 j
  · exact C080_bound_04 j
  · exact C080_bound_05 j
  · exact C080_bound_06 j
  · exact C080_bound_07 j
  · exact C080_bound_08 j
  · exact C080_bound_09 j
  · exact C080_bound_10 j
  · exact C080_bound_11 j
  · exact C080_bound_12 j
  · exact C080_bound_13 j

private theorem C080_row_00 : pack 256 (C080_digit 0)=C080_rowCode 0 := by decide +kernel

private theorem C080_row_01 : pack 256 (C080_digit 1)=C080_rowCode 1 := by decide +kernel

private theorem C080_row_02 : pack 256 (C080_digit 2)=C080_rowCode 2 := by decide +kernel

private theorem C080_row_03 : pack 256 (C080_digit 3)=C080_rowCode 3 := by decide +kernel

private theorem C080_row_04 : pack 256 (C080_digit 4)=C080_rowCode 4 := by decide +kernel

private theorem C080_row_05 : pack 256 (C080_digit 5)=C080_rowCode 5 := by decide +kernel

private theorem C080_row_06 : pack 256 (C080_digit 6)=C080_rowCode 6 := by decide +kernel

private theorem C080_row_07 : pack 256 (C080_digit 7)=C080_rowCode 7 := by decide +kernel

private theorem C080_row_08 : pack 256 (C080_digit 8)=C080_rowCode 8 := by decide +kernel

private theorem C080_row_09 : pack 256 (C080_digit 9)=C080_rowCode 9 := by decide +kernel

private theorem C080_row_10 : pack 256 (C080_digit 10)=C080_rowCode 10 := by decide +kernel

private theorem C080_row_11 : pack 256 (C080_digit 11)=C080_rowCode 11 := by decide +kernel

private theorem C080_row_12 : pack 256 (C080_digit 12)=C080_rowCode 12 := by decide +kernel

private theorem C080_row_13 : pack 256 (C080_digit 13)=C080_rowCode 13 := by decide +kernel

theorem C080_row_binding : ∀ i : Fin 14, pack 256 (C080_digit i)=C080_rowCode i := by
  intro i
  fin_cases i
  · exact C080_row_00
  · exact C080_row_01
  · exact C080_row_02
  · exact C080_row_03
  · exact C080_row_04
  · exact C080_row_05
  · exact C080_row_06
  · exact C080_row_07
  · exact C080_row_08
  · exact C080_row_09
  · exact C080_row_10
  · exact C080_row_11
  · exact C080_row_12
  · exact C080_row_13

private theorem C080_column_00 : reversePack 256 (fun j : Fin 14 => C080_digit j 0)=C080_columnCode 0 := by decide +kernel

private theorem C080_column_01 : reversePack 256 (fun j : Fin 14 => C080_digit j 1)=C080_columnCode 1 := by decide +kernel

private theorem C080_column_02 : reversePack 256 (fun j : Fin 14 => C080_digit j 2)=C080_columnCode 2 := by decide +kernel

private theorem C080_column_03 : reversePack 256 (fun j : Fin 14 => C080_digit j 3)=C080_columnCode 3 := by decide +kernel

private theorem C080_column_04 : reversePack 256 (fun j : Fin 14 => C080_digit j 4)=C080_columnCode 4 := by decide +kernel

private theorem C080_column_05 : reversePack 256 (fun j : Fin 14 => C080_digit j 5)=C080_columnCode 5 := by decide +kernel

private theorem C080_column_06 : reversePack 256 (fun j : Fin 14 => C080_digit j 6)=C080_columnCode 6 := by decide +kernel

private theorem C080_column_07 : reversePack 256 (fun j : Fin 14 => C080_digit j 7)=C080_columnCode 7 := by decide +kernel

private theorem C080_column_08 : reversePack 256 (fun j : Fin 14 => C080_digit j 8)=C080_columnCode 8 := by decide +kernel

private theorem C080_column_09 : reversePack 256 (fun j : Fin 14 => C080_digit j 9)=C080_columnCode 9 := by decide +kernel

private theorem C080_column_10 : reversePack 256 (fun j : Fin 14 => C080_digit j 10)=C080_columnCode 10 := by decide +kernel

private theorem C080_column_11 : reversePack 256 (fun j : Fin 14 => C080_digit j 11)=C080_columnCode 11 := by decide +kernel

private theorem C080_column_12 : reversePack 256 (fun j : Fin 14 => C080_digit j 12)=C080_columnCode 12 := by decide +kernel

private theorem C080_column_13 : reversePack 256 (fun j : Fin 14 => C080_digit j 13)=C080_columnCode 13 := by decide +kernel

theorem C080_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C080_digit j i)=C080_columnCode i := by
  intro i
  fin_cases i
  · exact C080_column_00
  · exact C080_column_01
  · exact C080_column_02
  · exact C080_column_03
  · exact C080_column_04
  · exact C080_column_05
  · exact C080_column_06
  · exact C080_column_07
  · exact C080_column_08
  · exact C080_column_09
  · exact C080_column_10
  · exact C080_column_11
  · exact C080_column_12
  · exact C080_column_13

def C080_data : PackedData 14 5 256 where
  raw := C080_digit
  digit_lt := C080_bound
  rowCode := C080_rowCode
  columnCode := C080_columnCode
  row_binding := C080_row_binding
  column_binding := C080_column_binding

def C081_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2442920763608
  | 1 => 1893160487202
  | 2 => 2409478886690
  | 3 => 1924313679068
  | 4 => 2203343421969
  | 5 => 1855463657472
  | 6 => 1867237031936
  | 7 => 70866964480
  | 8 => 2204174492
  | 9 => 1731182766083
  | 10 => 549789434914
  | 11 => 2422418441419
  | 12 => 2474974904320
  | 13 => 1653604451618
  | _ => 0

def C081_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40565750094425330537267162382848
  | 1 => 81129952735375121731604197934083
  | 2 => 81130566869673039219142649185283
  | 3 => 40565440614137875675068049261568
  | 4 => 9444805024432840048642
  | 5 => 60847231233565910473220991222017
  | 6 => 309494454554310808048763395
  | 7 => 81130566888580951896911092187395
  | 8 => 40565750089684517312522797187329
  | 9 => 9444732965739307204865
  | 10 => 81208866596047450412638735172355
  | 11 => 618974742009454482071487492
  | 12 => 317841109808960773767565607683
  | 13 => 61165380624144273913469634609924
  | _ => 0

def C081_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 238612952035653776110707278596
  | 1 => 40882974633121553178900895630083
  | 2 => 40882972220047476548441454150404
  | 3 => 81368253775049168834499264381955
  | 4 => 20440867137624466584836709023748
  | 5 => 4740813792092331442947
  | 6 => 50397955
  | 7 => 4722366482869678768384
  | 8 => 81367946707909290193094703054848
  | 9 => 60847233656121614683467115725059
  | 10 => 40881734275248930917873470144513
  | 11 => 60927387846350451779217324638980
  | 12 => 16778244
  | 13 => 40882972215306664168122052771843
  | _ => 0

def C081_digit (i j : Fin 14) : ℕ := packedDigit 3 (C081_lowColumnCode j) i.val

private theorem C081_bound_00 : ∀ j : Fin 14, C081_digit 0 j < 5 := by decide +kernel

private theorem C081_bound_01 : ∀ j : Fin 14, C081_digit 1 j < 5 := by decide +kernel

private theorem C081_bound_02 : ∀ j : Fin 14, C081_digit 2 j < 5 := by decide +kernel

private theorem C081_bound_03 : ∀ j : Fin 14, C081_digit 3 j < 5 := by decide +kernel

private theorem C081_bound_04 : ∀ j : Fin 14, C081_digit 4 j < 5 := by decide +kernel

private theorem C081_bound_05 : ∀ j : Fin 14, C081_digit 5 j < 5 := by decide +kernel

private theorem C081_bound_06 : ∀ j : Fin 14, C081_digit 6 j < 5 := by decide +kernel

private theorem C081_bound_07 : ∀ j : Fin 14, C081_digit 7 j < 5 := by decide +kernel

private theorem C081_bound_08 : ∀ j : Fin 14, C081_digit 8 j < 5 := by decide +kernel

private theorem C081_bound_09 : ∀ j : Fin 14, C081_digit 9 j < 5 := by decide +kernel

private theorem C081_bound_10 : ∀ j : Fin 14, C081_digit 10 j < 5 := by decide +kernel

private theorem C081_bound_11 : ∀ j : Fin 14, C081_digit 11 j < 5 := by decide +kernel

private theorem C081_bound_12 : ∀ j : Fin 14, C081_digit 12 j < 5 := by decide +kernel

private theorem C081_bound_13 : ∀ j : Fin 14, C081_digit 13 j < 5 := by decide +kernel

theorem C081_bound : ∀ i j : Fin 14, C081_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C081_bound_00 j
  · exact C081_bound_01 j
  · exact C081_bound_02 j
  · exact C081_bound_03 j
  · exact C081_bound_04 j
  · exact C081_bound_05 j
  · exact C081_bound_06 j
  · exact C081_bound_07 j
  · exact C081_bound_08 j
  · exact C081_bound_09 j
  · exact C081_bound_10 j
  · exact C081_bound_11 j
  · exact C081_bound_12 j
  · exact C081_bound_13 j

private theorem C081_row_00 : pack 256 (C081_digit 0)=C081_rowCode 0 := by decide +kernel

private theorem C081_row_01 : pack 256 (C081_digit 1)=C081_rowCode 1 := by decide +kernel

private theorem C081_row_02 : pack 256 (C081_digit 2)=C081_rowCode 2 := by decide +kernel

private theorem C081_row_03 : pack 256 (C081_digit 3)=C081_rowCode 3 := by decide +kernel

private theorem C081_row_04 : pack 256 (C081_digit 4)=C081_rowCode 4 := by decide +kernel

private theorem C081_row_05 : pack 256 (C081_digit 5)=C081_rowCode 5 := by decide +kernel

private theorem C081_row_06 : pack 256 (C081_digit 6)=C081_rowCode 6 := by decide +kernel

private theorem C081_row_07 : pack 256 (C081_digit 7)=C081_rowCode 7 := by decide +kernel

private theorem C081_row_08 : pack 256 (C081_digit 8)=C081_rowCode 8 := by decide +kernel

private theorem C081_row_09 : pack 256 (C081_digit 9)=C081_rowCode 9 := by decide +kernel

private theorem C081_row_10 : pack 256 (C081_digit 10)=C081_rowCode 10 := by decide +kernel

private theorem C081_row_11 : pack 256 (C081_digit 11)=C081_rowCode 11 := by decide +kernel

private theorem C081_row_12 : pack 256 (C081_digit 12)=C081_rowCode 12 := by decide +kernel

private theorem C081_row_13 : pack 256 (C081_digit 13)=C081_rowCode 13 := by decide +kernel

theorem C081_row_binding : ∀ i : Fin 14, pack 256 (C081_digit i)=C081_rowCode i := by
  intro i
  fin_cases i
  · exact C081_row_00
  · exact C081_row_01
  · exact C081_row_02
  · exact C081_row_03
  · exact C081_row_04
  · exact C081_row_05
  · exact C081_row_06
  · exact C081_row_07
  · exact C081_row_08
  · exact C081_row_09
  · exact C081_row_10
  · exact C081_row_11
  · exact C081_row_12
  · exact C081_row_13

private theorem C081_column_00 : reversePack 256 (fun j : Fin 14 => C081_digit j 0)=C081_columnCode 0 := by decide +kernel

private theorem C081_column_01 : reversePack 256 (fun j : Fin 14 => C081_digit j 1)=C081_columnCode 1 := by decide +kernel

private theorem C081_column_02 : reversePack 256 (fun j : Fin 14 => C081_digit j 2)=C081_columnCode 2 := by decide +kernel

private theorem C081_column_03 : reversePack 256 (fun j : Fin 14 => C081_digit j 3)=C081_columnCode 3 := by decide +kernel

private theorem C081_column_04 : reversePack 256 (fun j : Fin 14 => C081_digit j 4)=C081_columnCode 4 := by decide +kernel

private theorem C081_column_05 : reversePack 256 (fun j : Fin 14 => C081_digit j 5)=C081_columnCode 5 := by decide +kernel

private theorem C081_column_06 : reversePack 256 (fun j : Fin 14 => C081_digit j 6)=C081_columnCode 6 := by decide +kernel

private theorem C081_column_07 : reversePack 256 (fun j : Fin 14 => C081_digit j 7)=C081_columnCode 7 := by decide +kernel

private theorem C081_column_08 : reversePack 256 (fun j : Fin 14 => C081_digit j 8)=C081_columnCode 8 := by decide +kernel

private theorem C081_column_09 : reversePack 256 (fun j : Fin 14 => C081_digit j 9)=C081_columnCode 9 := by decide +kernel

private theorem C081_column_10 : reversePack 256 (fun j : Fin 14 => C081_digit j 10)=C081_columnCode 10 := by decide +kernel

private theorem C081_column_11 : reversePack 256 (fun j : Fin 14 => C081_digit j 11)=C081_columnCode 11 := by decide +kernel

private theorem C081_column_12 : reversePack 256 (fun j : Fin 14 => C081_digit j 12)=C081_columnCode 12 := by decide +kernel

private theorem C081_column_13 : reversePack 256 (fun j : Fin 14 => C081_digit j 13)=C081_columnCode 13 := by decide +kernel

theorem C081_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C081_digit j i)=C081_columnCode i := by
  intro i
  fin_cases i
  · exact C081_column_00
  · exact C081_column_01
  · exact C081_column_02
  · exact C081_column_03
  · exact C081_column_04
  · exact C081_column_05
  · exact C081_column_06
  · exact C081_column_07
  · exact C081_column_08
  · exact C081_column_09
  · exact C081_column_10
  · exact C081_column_11
  · exact C081_column_12
  · exact C081_column_13

def C081_data : PackedData 14 5 256 where
  raw := C081_digit
  digit_lt := C081_bound
  rowCode := C081_rowCode
  columnCode := C081_columnCode
  row_binding := C081_row_binding
  column_binding := C081_column_binding

def C082_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1257808938640
  | 1 => 1787132227588
  | 2 => 2484907610260
  | 3 => 623383414946
  | 4 => 1168819226257
  | 5 => 1867237031936
  | 6 => 2204174492
  | 7 => 1731182766083
  | 8 => 1855463657472
  | 9 => 549789434914
  | 10 => 70866964480
  | 11 => 2474974904320
  | 12 => 1653604451618
  | 13 => 2422418441419
  | _ => 0

def C082_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61005685145428490211454481597440
  | 1 => 20599322272598194550233595248642
  | 2 => 61164141461012069185174506700802
  | 3 => 40723275541776891845109891465219
  | 4 => 1208944410473890960179972
  | 5 => 237684497006045343154803180290
  | 6 => 20282409603651814539148262506496
  | 7 => 61164141461049251185164497715970
  | 8 => 61005685145465311360541509288195
  | 9 => 144115205322965763
  | 10 => 317224552918806721325957251075
  | 11 => 40564819207303412906588052193282
  | 12 => 60848467959975528559863841161730
  | 13 => 81368560846966682980024565629698
  | _ => 0

def C082_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 159078940751990195099485209090
  | 1 => 81129638428829122222156396102147
  | 2 => 81288713714414257147327306335236
  | 3 => 40882355663083536650020140876033
  | 4 => 20441488525551303785551979610370
  | 5 => 50397955
  | 6 => 81367946707909290193094703054848
  | 7 => 60847233656121614683467115725059
  | 8 => 4740813792092331442947
  | 9 => 40881734275248930917873470144513
  | 10 => 4722366482869678768384
  | 11 => 16778244
  | 12 => 40882972215306664168122052771843
  | 13 => 60927387846350451779217324638980
  | _ => 0

def C082_digit (i j : Fin 14) : ℕ := packedDigit 3 (C082_lowColumnCode j) i.val

private theorem C082_bound_00 : ∀ j : Fin 14, C082_digit 0 j < 5 := by decide +kernel

private theorem C082_bound_01 : ∀ j : Fin 14, C082_digit 1 j < 5 := by decide +kernel

private theorem C082_bound_02 : ∀ j : Fin 14, C082_digit 2 j < 5 := by decide +kernel

private theorem C082_bound_03 : ∀ j : Fin 14, C082_digit 3 j < 5 := by decide +kernel

private theorem C082_bound_04 : ∀ j : Fin 14, C082_digit 4 j < 5 := by decide +kernel

private theorem C082_bound_05 : ∀ j : Fin 14, C082_digit 5 j < 5 := by decide +kernel

private theorem C082_bound_06 : ∀ j : Fin 14, C082_digit 6 j < 5 := by decide +kernel

private theorem C082_bound_07 : ∀ j : Fin 14, C082_digit 7 j < 5 := by decide +kernel

private theorem C082_bound_08 : ∀ j : Fin 14, C082_digit 8 j < 5 := by decide +kernel

private theorem C082_bound_09 : ∀ j : Fin 14, C082_digit 9 j < 5 := by decide +kernel

private theorem C082_bound_10 : ∀ j : Fin 14, C082_digit 10 j < 5 := by decide +kernel

private theorem C082_bound_11 : ∀ j : Fin 14, C082_digit 11 j < 5 := by decide +kernel

private theorem C082_bound_12 : ∀ j : Fin 14, C082_digit 12 j < 5 := by decide +kernel

private theorem C082_bound_13 : ∀ j : Fin 14, C082_digit 13 j < 5 := by decide +kernel

theorem C082_bound : ∀ i j : Fin 14, C082_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C082_bound_00 j
  · exact C082_bound_01 j
  · exact C082_bound_02 j
  · exact C082_bound_03 j
  · exact C082_bound_04 j
  · exact C082_bound_05 j
  · exact C082_bound_06 j
  · exact C082_bound_07 j
  · exact C082_bound_08 j
  · exact C082_bound_09 j
  · exact C082_bound_10 j
  · exact C082_bound_11 j
  · exact C082_bound_12 j
  · exact C082_bound_13 j

private theorem C082_row_00 : pack 256 (C082_digit 0)=C082_rowCode 0 := by decide +kernel

private theorem C082_row_01 : pack 256 (C082_digit 1)=C082_rowCode 1 := by decide +kernel

private theorem C082_row_02 : pack 256 (C082_digit 2)=C082_rowCode 2 := by decide +kernel

private theorem C082_row_03 : pack 256 (C082_digit 3)=C082_rowCode 3 := by decide +kernel

private theorem C082_row_04 : pack 256 (C082_digit 4)=C082_rowCode 4 := by decide +kernel

private theorem C082_row_05 : pack 256 (C082_digit 5)=C082_rowCode 5 := by decide +kernel

private theorem C082_row_06 : pack 256 (C082_digit 6)=C082_rowCode 6 := by decide +kernel

private theorem C082_row_07 : pack 256 (C082_digit 7)=C082_rowCode 7 := by decide +kernel

private theorem C082_row_08 : pack 256 (C082_digit 8)=C082_rowCode 8 := by decide +kernel

private theorem C082_row_09 : pack 256 (C082_digit 9)=C082_rowCode 9 := by decide +kernel

private theorem C082_row_10 : pack 256 (C082_digit 10)=C082_rowCode 10 := by decide +kernel

private theorem C082_row_11 : pack 256 (C082_digit 11)=C082_rowCode 11 := by decide +kernel

private theorem C082_row_12 : pack 256 (C082_digit 12)=C082_rowCode 12 := by decide +kernel

private theorem C082_row_13 : pack 256 (C082_digit 13)=C082_rowCode 13 := by decide +kernel

theorem C082_row_binding : ∀ i : Fin 14, pack 256 (C082_digit i)=C082_rowCode i := by
  intro i
  fin_cases i
  · exact C082_row_00
  · exact C082_row_01
  · exact C082_row_02
  · exact C082_row_03
  · exact C082_row_04
  · exact C082_row_05
  · exact C082_row_06
  · exact C082_row_07
  · exact C082_row_08
  · exact C082_row_09
  · exact C082_row_10
  · exact C082_row_11
  · exact C082_row_12
  · exact C082_row_13

private theorem C082_column_00 : reversePack 256 (fun j : Fin 14 => C082_digit j 0)=C082_columnCode 0 := by decide +kernel

private theorem C082_column_01 : reversePack 256 (fun j : Fin 14 => C082_digit j 1)=C082_columnCode 1 := by decide +kernel

private theorem C082_column_02 : reversePack 256 (fun j : Fin 14 => C082_digit j 2)=C082_columnCode 2 := by decide +kernel

private theorem C082_column_03 : reversePack 256 (fun j : Fin 14 => C082_digit j 3)=C082_columnCode 3 := by decide +kernel

private theorem C082_column_04 : reversePack 256 (fun j : Fin 14 => C082_digit j 4)=C082_columnCode 4 := by decide +kernel

private theorem C082_column_05 : reversePack 256 (fun j : Fin 14 => C082_digit j 5)=C082_columnCode 5 := by decide +kernel

private theorem C082_column_06 : reversePack 256 (fun j : Fin 14 => C082_digit j 6)=C082_columnCode 6 := by decide +kernel

private theorem C082_column_07 : reversePack 256 (fun j : Fin 14 => C082_digit j 7)=C082_columnCode 7 := by decide +kernel

private theorem C082_column_08 : reversePack 256 (fun j : Fin 14 => C082_digit j 8)=C082_columnCode 8 := by decide +kernel

private theorem C082_column_09 : reversePack 256 (fun j : Fin 14 => C082_digit j 9)=C082_columnCode 9 := by decide +kernel

private theorem C082_column_10 : reversePack 256 (fun j : Fin 14 => C082_digit j 10)=C082_columnCode 10 := by decide +kernel

private theorem C082_column_11 : reversePack 256 (fun j : Fin 14 => C082_digit j 11)=C082_columnCode 11 := by decide +kernel

private theorem C082_column_12 : reversePack 256 (fun j : Fin 14 => C082_digit j 12)=C082_columnCode 12 := by decide +kernel

private theorem C082_column_13 : reversePack 256 (fun j : Fin 14 => C082_digit j 13)=C082_columnCode 13 := by decide +kernel

theorem C082_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C082_digit j i)=C082_columnCode i := by
  intro i
  fin_cases i
  · exact C082_column_00
  · exact C082_column_01
  · exact C082_column_02
  · exact C082_column_03
  · exact C082_column_04
  · exact C082_column_05
  · exact C082_column_06
  · exact C082_column_07
  · exact C082_column_08
  · exact C082_column_09
  · exact C082_column_10
  · exact C082_column_11
  · exact C082_column_12
  · exact C082_column_13

def C082_data : PackedData 14 5 256 where
  raw := C082_digit
  digit_lt := C082_bound
  rowCode := C082_rowCode
  columnCode := C082_columnCode
  row_binding := C082_row_binding
  column_binding := C082_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches08

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches09
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C083_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1376962815137
  | 1 => 310789940432
  | 2 => 1110838673681
  | 3 => 648811529859
  | 4 => 705503723659
  | 5 => 2373512693259
  | 6 => 1178216177812
  | 7 => 549791565323
  | 8 => 1202660672604
  | 9 => 240594339921
  | 10 => 704379193472
  | 11 => 1884424311488
  | 12 => 1653604451618
  | 13 => 2422418441419
  | _ => 0

def C083_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61005685140779910708186815987713
  | 1 => 20599322263208873593929644245508
  | 2 => 61165072338633985676582385353474
  | 3 => 40723589871971544922373713035778
  | 4 => 309503899287839497326166530
  | 5 => 238307103284916886590325916674
  | 6 => 20283648762098402435700923367680
  | 7 => 61165072352801156904608900121603
  | 8 => 61005685154946937814428151907329
  | 9 => 567348033749763
  | 10 => 317841105086521669258712318210
  | 11 => 40565750099147697306014108943360
  | 12 => 60848159698021661012671529485316
  | 13 => 81368252566141724471498754883586
  | _ => 0

def C083_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599943651061636993141295809538
  | 1 => 159387207428225069590633513984
  | 2 => 20442103868756450309941420425218
  | 3 => 60847851426715582167905894334721
  | 4 => 60927075943507581782677075919361
  | 5 => 60926460600302075529986094400004
  | 6 => 81288713719099730426823027261698
  | 7 => 60926460600302074969217950547969
  | 8 => 81367634805066419916178939183362
  | 9 => 20441180268356697055979211326208
  | 10 => 623805778334001419268522497
  | 11 => 929668714832695653545739011
  | 12 => 40882972215306664168122052771843
  | 13 => 60927387846350451779217324638980
  | _ => 0

def C083_digit (i j : Fin 14) : ℕ := packedDigit 3 (C083_lowColumnCode j) i.val

private theorem C083_bound_00 : ∀ j : Fin 14, C083_digit 0 j < 5 := by decide +kernel

private theorem C083_bound_01 : ∀ j : Fin 14, C083_digit 1 j < 5 := by decide +kernel

private theorem C083_bound_02 : ∀ j : Fin 14, C083_digit 2 j < 5 := by decide +kernel

private theorem C083_bound_03 : ∀ j : Fin 14, C083_digit 3 j < 5 := by decide +kernel

private theorem C083_bound_04 : ∀ j : Fin 14, C083_digit 4 j < 5 := by decide +kernel

private theorem C083_bound_05 : ∀ j : Fin 14, C083_digit 5 j < 5 := by decide +kernel

private theorem C083_bound_06 : ∀ j : Fin 14, C083_digit 6 j < 5 := by decide +kernel

private theorem C083_bound_07 : ∀ j : Fin 14, C083_digit 7 j < 5 := by decide +kernel

private theorem C083_bound_08 : ∀ j : Fin 14, C083_digit 8 j < 5 := by decide +kernel

private theorem C083_bound_09 : ∀ j : Fin 14, C083_digit 9 j < 5 := by decide +kernel

private theorem C083_bound_10 : ∀ j : Fin 14, C083_digit 10 j < 5 := by decide +kernel

private theorem C083_bound_11 : ∀ j : Fin 14, C083_digit 11 j < 5 := by decide +kernel

private theorem C083_bound_12 : ∀ j : Fin 14, C083_digit 12 j < 5 := by decide +kernel

private theorem C083_bound_13 : ∀ j : Fin 14, C083_digit 13 j < 5 := by decide +kernel

theorem C083_bound : ∀ i j : Fin 14, C083_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C083_bound_00 j
  · exact C083_bound_01 j
  · exact C083_bound_02 j
  · exact C083_bound_03 j
  · exact C083_bound_04 j
  · exact C083_bound_05 j
  · exact C083_bound_06 j
  · exact C083_bound_07 j
  · exact C083_bound_08 j
  · exact C083_bound_09 j
  · exact C083_bound_10 j
  · exact C083_bound_11 j
  · exact C083_bound_12 j
  · exact C083_bound_13 j

private theorem C083_row_00 : pack 256 (C083_digit 0)=C083_rowCode 0 := by decide +kernel

private theorem C083_row_01 : pack 256 (C083_digit 1)=C083_rowCode 1 := by decide +kernel

private theorem C083_row_02 : pack 256 (C083_digit 2)=C083_rowCode 2 := by decide +kernel

private theorem C083_row_03 : pack 256 (C083_digit 3)=C083_rowCode 3 := by decide +kernel

private theorem C083_row_04 : pack 256 (C083_digit 4)=C083_rowCode 4 := by decide +kernel

private theorem C083_row_05 : pack 256 (C083_digit 5)=C083_rowCode 5 := by decide +kernel

private theorem C083_row_06 : pack 256 (C083_digit 6)=C083_rowCode 6 := by decide +kernel

private theorem C083_row_07 : pack 256 (C083_digit 7)=C083_rowCode 7 := by decide +kernel

private theorem C083_row_08 : pack 256 (C083_digit 8)=C083_rowCode 8 := by decide +kernel

private theorem C083_row_09 : pack 256 (C083_digit 9)=C083_rowCode 9 := by decide +kernel

private theorem C083_row_10 : pack 256 (C083_digit 10)=C083_rowCode 10 := by decide +kernel

private theorem C083_row_11 : pack 256 (C083_digit 11)=C083_rowCode 11 := by decide +kernel

private theorem C083_row_12 : pack 256 (C083_digit 12)=C083_rowCode 12 := by decide +kernel

private theorem C083_row_13 : pack 256 (C083_digit 13)=C083_rowCode 13 := by decide +kernel

theorem C083_row_binding : ∀ i : Fin 14, pack 256 (C083_digit i)=C083_rowCode i := by
  intro i
  fin_cases i
  · exact C083_row_00
  · exact C083_row_01
  · exact C083_row_02
  · exact C083_row_03
  · exact C083_row_04
  · exact C083_row_05
  · exact C083_row_06
  · exact C083_row_07
  · exact C083_row_08
  · exact C083_row_09
  · exact C083_row_10
  · exact C083_row_11
  · exact C083_row_12
  · exact C083_row_13

private theorem C083_column_00 : reversePack 256 (fun j : Fin 14 => C083_digit j 0)=C083_columnCode 0 := by decide +kernel

private theorem C083_column_01 : reversePack 256 (fun j : Fin 14 => C083_digit j 1)=C083_columnCode 1 := by decide +kernel

private theorem C083_column_02 : reversePack 256 (fun j : Fin 14 => C083_digit j 2)=C083_columnCode 2 := by decide +kernel

private theorem C083_column_03 : reversePack 256 (fun j : Fin 14 => C083_digit j 3)=C083_columnCode 3 := by decide +kernel

private theorem C083_column_04 : reversePack 256 (fun j : Fin 14 => C083_digit j 4)=C083_columnCode 4 := by decide +kernel

private theorem C083_column_05 : reversePack 256 (fun j : Fin 14 => C083_digit j 5)=C083_columnCode 5 := by decide +kernel

private theorem C083_column_06 : reversePack 256 (fun j : Fin 14 => C083_digit j 6)=C083_columnCode 6 := by decide +kernel

private theorem C083_column_07 : reversePack 256 (fun j : Fin 14 => C083_digit j 7)=C083_columnCode 7 := by decide +kernel

private theorem C083_column_08 : reversePack 256 (fun j : Fin 14 => C083_digit j 8)=C083_columnCode 8 := by decide +kernel

private theorem C083_column_09 : reversePack 256 (fun j : Fin 14 => C083_digit j 9)=C083_columnCode 9 := by decide +kernel

private theorem C083_column_10 : reversePack 256 (fun j : Fin 14 => C083_digit j 10)=C083_columnCode 10 := by decide +kernel

private theorem C083_column_11 : reversePack 256 (fun j : Fin 14 => C083_digit j 11)=C083_columnCode 11 := by decide +kernel

private theorem C083_column_12 : reversePack 256 (fun j : Fin 14 => C083_digit j 12)=C083_columnCode 12 := by decide +kernel

private theorem C083_column_13 : reversePack 256 (fun j : Fin 14 => C083_digit j 13)=C083_columnCode 13 := by decide +kernel

theorem C083_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C083_digit j i)=C083_columnCode i := by
  intro i
  fin_cases i
  · exact C083_column_00
  · exact C083_column_01
  · exact C083_column_02
  · exact C083_column_03
  · exact C083_column_04
  · exact C083_column_05
  · exact C083_column_06
  · exact C083_column_07
  · exact C083_column_08
  · exact C083_column_09
  · exact C083_column_10
  · exact C083_column_11
  · exact C083_column_12
  · exact C083_column_13

def C083_data : PackedData 14 5 256 where
  raw := C083_digit
  digit_lt := C083_bound
  rowCode := C083_rowCode
  columnCode := C083_columnCode
  row_binding := C083_row_binding
  column_binding := C083_column_binding

def C084_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1954770134276
  | 1 => 853966735555
  | 2 => 700641818403
  | 3 => 2435286958306
  | 4 => 286999561760
  | 5 => 1202660672604
  | 6 => 2373512693259
  | 7 => 704379193472
  | 8 => 1178216177812
  | 9 => 549791565323
  | 10 => 240594339921
  | 11 => 2422418441419
  | 12 => 1884424311488
  | 13 => 1653604451618
  | _ => 0

def C084_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40565748885499511771456635863812
  | 1 => 81129950322227402525923902488576
  | 2 => 81368252566141795962840043225860
  | 3 => 40644671189707914859764120749058
  | 4 => 79232998254436284274841945090
  | 5 => 61005689985854134874673007232002
  | 6 => 317224552955483472641763835904
  | 7 => 81368256197623175389965613007619
  | 8 => 40565752507536156543984464888833
  | 9 => 36894614055916143108
  | 10 => 81367322902167922015606252241668
  | 11 => 238308293284306150998864364291
  | 12 => 238616569368307315202811102212
  | 13 => 61086151243296422821607384350979
  | _ => 0

def C084_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81130878781979233604750652146691
  | 1 => 60848162120651007522169663194113
  | 2 => 61165383042051253654225082712577
  | 3 => 40882660312463794171581787472644
  | 4 => 316916295779323486068979860480
  | 5 => 81367634805066419916178939183362
  | 6 => 60926460600302075529986094400004
  | 7 => 623805778334001419268522497
  | 8 => 81288713719099730426823027261698
  | 9 => 60926460600302074969217950547969
  | 10 => 20441180268356697055979211326208
  | 11 => 60927387846350451779217324638980
  | 12 => 929668714832695653545739011
  | 13 => 40882972215306664168122052771843
  | _ => 0

def C084_digit (i j : Fin 14) : ℕ := packedDigit 3 (C084_lowColumnCode j) i.val

private theorem C084_bound_00 : ∀ j : Fin 14, C084_digit 0 j < 5 := by decide +kernel

private theorem C084_bound_01 : ∀ j : Fin 14, C084_digit 1 j < 5 := by decide +kernel

private theorem C084_bound_02 : ∀ j : Fin 14, C084_digit 2 j < 5 := by decide +kernel

private theorem C084_bound_03 : ∀ j : Fin 14, C084_digit 3 j < 5 := by decide +kernel

private theorem C084_bound_04 : ∀ j : Fin 14, C084_digit 4 j < 5 := by decide +kernel

private theorem C084_bound_05 : ∀ j : Fin 14, C084_digit 5 j < 5 := by decide +kernel

private theorem C084_bound_06 : ∀ j : Fin 14, C084_digit 6 j < 5 := by decide +kernel

private theorem C084_bound_07 : ∀ j : Fin 14, C084_digit 7 j < 5 := by decide +kernel

private theorem C084_bound_08 : ∀ j : Fin 14, C084_digit 8 j < 5 := by decide +kernel

private theorem C084_bound_09 : ∀ j : Fin 14, C084_digit 9 j < 5 := by decide +kernel

private theorem C084_bound_10 : ∀ j : Fin 14, C084_digit 10 j < 5 := by decide +kernel

private theorem C084_bound_11 : ∀ j : Fin 14, C084_digit 11 j < 5 := by decide +kernel

private theorem C084_bound_12 : ∀ j : Fin 14, C084_digit 12 j < 5 := by decide +kernel

private theorem C084_bound_13 : ∀ j : Fin 14, C084_digit 13 j < 5 := by decide +kernel

theorem C084_bound : ∀ i j : Fin 14, C084_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C084_bound_00 j
  · exact C084_bound_01 j
  · exact C084_bound_02 j
  · exact C084_bound_03 j
  · exact C084_bound_04 j
  · exact C084_bound_05 j
  · exact C084_bound_06 j
  · exact C084_bound_07 j
  · exact C084_bound_08 j
  · exact C084_bound_09 j
  · exact C084_bound_10 j
  · exact C084_bound_11 j
  · exact C084_bound_12 j
  · exact C084_bound_13 j

private theorem C084_row_00 : pack 256 (C084_digit 0)=C084_rowCode 0 := by decide +kernel

private theorem C084_row_01 : pack 256 (C084_digit 1)=C084_rowCode 1 := by decide +kernel

private theorem C084_row_02 : pack 256 (C084_digit 2)=C084_rowCode 2 := by decide +kernel

private theorem C084_row_03 : pack 256 (C084_digit 3)=C084_rowCode 3 := by decide +kernel

private theorem C084_row_04 : pack 256 (C084_digit 4)=C084_rowCode 4 := by decide +kernel

private theorem C084_row_05 : pack 256 (C084_digit 5)=C084_rowCode 5 := by decide +kernel

private theorem C084_row_06 : pack 256 (C084_digit 6)=C084_rowCode 6 := by decide +kernel

private theorem C084_row_07 : pack 256 (C084_digit 7)=C084_rowCode 7 := by decide +kernel

private theorem C084_row_08 : pack 256 (C084_digit 8)=C084_rowCode 8 := by decide +kernel

private theorem C084_row_09 : pack 256 (C084_digit 9)=C084_rowCode 9 := by decide +kernel

private theorem C084_row_10 : pack 256 (C084_digit 10)=C084_rowCode 10 := by decide +kernel

private theorem C084_row_11 : pack 256 (C084_digit 11)=C084_rowCode 11 := by decide +kernel

private theorem C084_row_12 : pack 256 (C084_digit 12)=C084_rowCode 12 := by decide +kernel

private theorem C084_row_13 : pack 256 (C084_digit 13)=C084_rowCode 13 := by decide +kernel

theorem C084_row_binding : ∀ i : Fin 14, pack 256 (C084_digit i)=C084_rowCode i := by
  intro i
  fin_cases i
  · exact C084_row_00
  · exact C084_row_01
  · exact C084_row_02
  · exact C084_row_03
  · exact C084_row_04
  · exact C084_row_05
  · exact C084_row_06
  · exact C084_row_07
  · exact C084_row_08
  · exact C084_row_09
  · exact C084_row_10
  · exact C084_row_11
  · exact C084_row_12
  · exact C084_row_13

private theorem C084_column_00 : reversePack 256 (fun j : Fin 14 => C084_digit j 0)=C084_columnCode 0 := by decide +kernel

private theorem C084_column_01 : reversePack 256 (fun j : Fin 14 => C084_digit j 1)=C084_columnCode 1 := by decide +kernel

private theorem C084_column_02 : reversePack 256 (fun j : Fin 14 => C084_digit j 2)=C084_columnCode 2 := by decide +kernel

private theorem C084_column_03 : reversePack 256 (fun j : Fin 14 => C084_digit j 3)=C084_columnCode 3 := by decide +kernel

private theorem C084_column_04 : reversePack 256 (fun j : Fin 14 => C084_digit j 4)=C084_columnCode 4 := by decide +kernel

private theorem C084_column_05 : reversePack 256 (fun j : Fin 14 => C084_digit j 5)=C084_columnCode 5 := by decide +kernel

private theorem C084_column_06 : reversePack 256 (fun j : Fin 14 => C084_digit j 6)=C084_columnCode 6 := by decide +kernel

private theorem C084_column_07 : reversePack 256 (fun j : Fin 14 => C084_digit j 7)=C084_columnCode 7 := by decide +kernel

private theorem C084_column_08 : reversePack 256 (fun j : Fin 14 => C084_digit j 8)=C084_columnCode 8 := by decide +kernel

private theorem C084_column_09 : reversePack 256 (fun j : Fin 14 => C084_digit j 9)=C084_columnCode 9 := by decide +kernel

private theorem C084_column_10 : reversePack 256 (fun j : Fin 14 => C084_digit j 10)=C084_columnCode 10 := by decide +kernel

private theorem C084_column_11 : reversePack 256 (fun j : Fin 14 => C084_digit j 11)=C084_columnCode 11 := by decide +kernel

private theorem C084_column_12 : reversePack 256 (fun j : Fin 14 => C084_digit j 12)=C084_columnCode 12 := by decide +kernel

private theorem C084_column_13 : reversePack 256 (fun j : Fin 14 => C084_digit j 13)=C084_columnCode 13 := by decide +kernel

theorem C084_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C084_digit j i)=C084_columnCode i := by
  intro i
  fin_cases i
  · exact C084_column_00
  · exact C084_column_01
  · exact C084_column_02
  · exact C084_column_03
  · exact C084_column_04
  · exact C084_column_05
  · exact C084_column_06
  · exact C084_column_07
  · exact C084_column_08
  · exact C084_column_09
  · exact C084_column_10
  · exact C084_column_11
  · exact C084_column_12
  · exact C084_column_13

def C084_data : PackedData 14 5 256 where
  raw := C084_digit
  digit_lt := C084_bound
  rowCode := C084_rowCode
  columnCode := C084_columnCode
  row_binding := C084_row_binding
  column_binding := C084_column_binding

def C085_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 696900518411
  | 1 => 1324998493728
  | 2 => 1410972296290
  | 3 => 2499705382626
  | 4 => 1240180236544
  | 5 => 206446272660
  | 6 => 81607406656
  | 7 => 209925775435
  | 8 => 3259073233
  | 9 => 2510832842824
  | 10 => 70866964480
  | 11 => 2210873094940
  | 12 => 1884424311488
  | 13 => 1653604451618
  | _ => 0

def C085_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40566057147361289149423305228291
  | 1 => 81130566874395477761805372359681
  | 2 => 81368560846966539145220578148352
  | 3 => 40644356873735339769059065594625
  | 4 => 80157840636792397858481504256
  | 5 => 61006923080800677283486826037508
  | 6 => 317841119253837853595403289600
  | 7 => 81367941881651032365561616269316
  | 8 => 40565438182082243510148561895426
  | 9 => 14167387681184110608384
  | 10 => 81368253784530868469689485492737
  | 11 => 237993991442080570802964791809
  | 12 => 237685715358295016452670096130
  | 13 => 61086151257426555596384522863105
  | _ => 0

def C085_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60926458182468883328458257662465
  | 1 => 316916276853251168711594869506
  | 2 => 40882043769685039612706739717122
  | 3 => 40882663948649163706230223602692
  | 4 => 1237949502466215987856278018
  | 5 => 81288713719099730424623987163904
  | 6 => 311917102563453488005710080
  | 7 => 60926766467960940707089982948096
  | 8 => 20441795592690823546339843899392
  | 9 => 79542497413127070706110301188
  | 10 => 4722366482869678768384
  | 11 => 81368562065355682866308625530884
  | 12 => 929668714832695653545739011
  | 13 => 40882972215306664168122052771843
  | _ => 0

def C085_digit (i j : Fin 14) : ℕ := packedDigit 3 (C085_lowColumnCode j) i.val

private theorem C085_bound_00 : ∀ j : Fin 14, C085_digit 0 j < 5 := by decide +kernel

private theorem C085_bound_01 : ∀ j : Fin 14, C085_digit 1 j < 5 := by decide +kernel

private theorem C085_bound_02 : ∀ j : Fin 14, C085_digit 2 j < 5 := by decide +kernel

private theorem C085_bound_03 : ∀ j : Fin 14, C085_digit 3 j < 5 := by decide +kernel

private theorem C085_bound_04 : ∀ j : Fin 14, C085_digit 4 j < 5 := by decide +kernel

private theorem C085_bound_05 : ∀ j : Fin 14, C085_digit 5 j < 5 := by decide +kernel

private theorem C085_bound_06 : ∀ j : Fin 14, C085_digit 6 j < 5 := by decide +kernel

private theorem C085_bound_07 : ∀ j : Fin 14, C085_digit 7 j < 5 := by decide +kernel

private theorem C085_bound_08 : ∀ j : Fin 14, C085_digit 8 j < 5 := by decide +kernel

private theorem C085_bound_09 : ∀ j : Fin 14, C085_digit 9 j < 5 := by decide +kernel

private theorem C085_bound_10 : ∀ j : Fin 14, C085_digit 10 j < 5 := by decide +kernel

private theorem C085_bound_11 : ∀ j : Fin 14, C085_digit 11 j < 5 := by decide +kernel

private theorem C085_bound_12 : ∀ j : Fin 14, C085_digit 12 j < 5 := by decide +kernel

private theorem C085_bound_13 : ∀ j : Fin 14, C085_digit 13 j < 5 := by decide +kernel

theorem C085_bound : ∀ i j : Fin 14, C085_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C085_bound_00 j
  · exact C085_bound_01 j
  · exact C085_bound_02 j
  · exact C085_bound_03 j
  · exact C085_bound_04 j
  · exact C085_bound_05 j
  · exact C085_bound_06 j
  · exact C085_bound_07 j
  · exact C085_bound_08 j
  · exact C085_bound_09 j
  · exact C085_bound_10 j
  · exact C085_bound_11 j
  · exact C085_bound_12 j
  · exact C085_bound_13 j

private theorem C085_row_00 : pack 256 (C085_digit 0)=C085_rowCode 0 := by decide +kernel

private theorem C085_row_01 : pack 256 (C085_digit 1)=C085_rowCode 1 := by decide +kernel

private theorem C085_row_02 : pack 256 (C085_digit 2)=C085_rowCode 2 := by decide +kernel

private theorem C085_row_03 : pack 256 (C085_digit 3)=C085_rowCode 3 := by decide +kernel

private theorem C085_row_04 : pack 256 (C085_digit 4)=C085_rowCode 4 := by decide +kernel

private theorem C085_row_05 : pack 256 (C085_digit 5)=C085_rowCode 5 := by decide +kernel

private theorem C085_row_06 : pack 256 (C085_digit 6)=C085_rowCode 6 := by decide +kernel

private theorem C085_row_07 : pack 256 (C085_digit 7)=C085_rowCode 7 := by decide +kernel

private theorem C085_row_08 : pack 256 (C085_digit 8)=C085_rowCode 8 := by decide +kernel

private theorem C085_row_09 : pack 256 (C085_digit 9)=C085_rowCode 9 := by decide +kernel

private theorem C085_row_10 : pack 256 (C085_digit 10)=C085_rowCode 10 := by decide +kernel

private theorem C085_row_11 : pack 256 (C085_digit 11)=C085_rowCode 11 := by decide +kernel

private theorem C085_row_12 : pack 256 (C085_digit 12)=C085_rowCode 12 := by decide +kernel

private theorem C085_row_13 : pack 256 (C085_digit 13)=C085_rowCode 13 := by decide +kernel

theorem C085_row_binding : ∀ i : Fin 14, pack 256 (C085_digit i)=C085_rowCode i := by
  intro i
  fin_cases i
  · exact C085_row_00
  · exact C085_row_01
  · exact C085_row_02
  · exact C085_row_03
  · exact C085_row_04
  · exact C085_row_05
  · exact C085_row_06
  · exact C085_row_07
  · exact C085_row_08
  · exact C085_row_09
  · exact C085_row_10
  · exact C085_row_11
  · exact C085_row_12
  · exact C085_row_13

private theorem C085_column_00 : reversePack 256 (fun j : Fin 14 => C085_digit j 0)=C085_columnCode 0 := by decide +kernel

private theorem C085_column_01 : reversePack 256 (fun j : Fin 14 => C085_digit j 1)=C085_columnCode 1 := by decide +kernel

private theorem C085_column_02 : reversePack 256 (fun j : Fin 14 => C085_digit j 2)=C085_columnCode 2 := by decide +kernel

private theorem C085_column_03 : reversePack 256 (fun j : Fin 14 => C085_digit j 3)=C085_columnCode 3 := by decide +kernel

private theorem C085_column_04 : reversePack 256 (fun j : Fin 14 => C085_digit j 4)=C085_columnCode 4 := by decide +kernel

private theorem C085_column_05 : reversePack 256 (fun j : Fin 14 => C085_digit j 5)=C085_columnCode 5 := by decide +kernel

private theorem C085_column_06 : reversePack 256 (fun j : Fin 14 => C085_digit j 6)=C085_columnCode 6 := by decide +kernel

private theorem C085_column_07 : reversePack 256 (fun j : Fin 14 => C085_digit j 7)=C085_columnCode 7 := by decide +kernel

private theorem C085_column_08 : reversePack 256 (fun j : Fin 14 => C085_digit j 8)=C085_columnCode 8 := by decide +kernel

private theorem C085_column_09 : reversePack 256 (fun j : Fin 14 => C085_digit j 9)=C085_columnCode 9 := by decide +kernel

private theorem C085_column_10 : reversePack 256 (fun j : Fin 14 => C085_digit j 10)=C085_columnCode 10 := by decide +kernel

private theorem C085_column_11 : reversePack 256 (fun j : Fin 14 => C085_digit j 11)=C085_columnCode 11 := by decide +kernel

private theorem C085_column_12 : reversePack 256 (fun j : Fin 14 => C085_digit j 12)=C085_columnCode 12 := by decide +kernel

private theorem C085_column_13 : reversePack 256 (fun j : Fin 14 => C085_digit j 13)=C085_columnCode 13 := by decide +kernel

theorem C085_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C085_digit j i)=C085_columnCode i := by
  intro i
  fin_cases i
  · exact C085_column_00
  · exact C085_column_01
  · exact C085_column_02
  · exact C085_column_03
  · exact C085_column_04
  · exact C085_column_05
  · exact C085_column_06
  · exact C085_column_07
  · exact C085_column_08
  · exact C085_column_09
  · exact C085_column_10
  · exact C085_column_11
  · exact C085_column_12
  · exact C085_column_13

def C085_data : PackedData 14 5 256 where
  raw := C085_digit
  digit_lt := C085_bound
  rowCode := C085_rowCode
  columnCode := C085_columnCode
  row_binding := C085_row_binding
  column_binding := C085_column_binding

def C086_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 300667646723
  | 1 => 1856523618403
  | 2 => 2510482416132
  | 3 => 1857575596096
  | 4 => 1264904341282
  | 5 => 3259073233
  | 6 => 206446272660
  | 7 => 70866964480
  | 8 => 81607406656
  | 9 => 209925775435
  | 10 => 2510832842824
  | 11 => 1653604451618
  | 12 => 2210873094940
  | 13 => 1884424311488
  | _ => 0

def C086_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 317531634243800616128569672451
  | 1 => 238923641230265055720507442176
  | 2 => 61165380614717987410329043206404
  | 3 => 20362261571925749399454759322625
  | 4 => 20520097727472068099119868150787
  | 5 => 40882661530834201793441053213696
  | 6 => 81367326543149373796250063864580
  | 7 => 61006925512782377515792692609793
  | 8 => 159076503973991263636302332161
  | 9 => 3645666925338316058394624
  | 10 => 61086153670629759437554642452736
  | 11 => 60926461809191000812038591348739
  | 12 => 60847233660843908825068706464516
  | 13 => 61165074751744811115947443356416
  | _ => 0

def C086_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60848467974087504228305403577344
  | 1 => 61164455800688638351881344647939
  | 2 => 81129639633032719472389685249028
  | 3 => 309499250708051447508894467
  | 4 => 40882973424195805622960958669314
  | 5 => 20441795592690823546339843899392
  | 6 => 81288713719099730424623987163904
  | 7 => 4722366482869678768384
  | 8 => 311917102563453488005710080
  | 9 => 60926766467960940707089982948096
  | 10 => 79542497413127070706110301188
  | 11 => 40882972215306664168122052771843
  | 12 => 81368562065355682866308625530884
  | 13 => 929668714832695653545739011
  | _ => 0

def C086_digit (i j : Fin 14) : ℕ := packedDigit 3 (C086_lowColumnCode j) i.val

private theorem C086_bound_00 : ∀ j : Fin 14, C086_digit 0 j < 5 := by decide +kernel

private theorem C086_bound_01 : ∀ j : Fin 14, C086_digit 1 j < 5 := by decide +kernel

private theorem C086_bound_02 : ∀ j : Fin 14, C086_digit 2 j < 5 := by decide +kernel

private theorem C086_bound_03 : ∀ j : Fin 14, C086_digit 3 j < 5 := by decide +kernel

private theorem C086_bound_04 : ∀ j : Fin 14, C086_digit 4 j < 5 := by decide +kernel

private theorem C086_bound_05 : ∀ j : Fin 14, C086_digit 5 j < 5 := by decide +kernel

private theorem C086_bound_06 : ∀ j : Fin 14, C086_digit 6 j < 5 := by decide +kernel

private theorem C086_bound_07 : ∀ j : Fin 14, C086_digit 7 j < 5 := by decide +kernel

private theorem C086_bound_08 : ∀ j : Fin 14, C086_digit 8 j < 5 := by decide +kernel

private theorem C086_bound_09 : ∀ j : Fin 14, C086_digit 9 j < 5 := by decide +kernel

private theorem C086_bound_10 : ∀ j : Fin 14, C086_digit 10 j < 5 := by decide +kernel

private theorem C086_bound_11 : ∀ j : Fin 14, C086_digit 11 j < 5 := by decide +kernel

private theorem C086_bound_12 : ∀ j : Fin 14, C086_digit 12 j < 5 := by decide +kernel

private theorem C086_bound_13 : ∀ j : Fin 14, C086_digit 13 j < 5 := by decide +kernel

theorem C086_bound : ∀ i j : Fin 14, C086_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C086_bound_00 j
  · exact C086_bound_01 j
  · exact C086_bound_02 j
  · exact C086_bound_03 j
  · exact C086_bound_04 j
  · exact C086_bound_05 j
  · exact C086_bound_06 j
  · exact C086_bound_07 j
  · exact C086_bound_08 j
  · exact C086_bound_09 j
  · exact C086_bound_10 j
  · exact C086_bound_11 j
  · exact C086_bound_12 j
  · exact C086_bound_13 j

private theorem C086_row_00 : pack 256 (C086_digit 0)=C086_rowCode 0 := by decide +kernel

private theorem C086_row_01 : pack 256 (C086_digit 1)=C086_rowCode 1 := by decide +kernel

private theorem C086_row_02 : pack 256 (C086_digit 2)=C086_rowCode 2 := by decide +kernel

private theorem C086_row_03 : pack 256 (C086_digit 3)=C086_rowCode 3 := by decide +kernel

private theorem C086_row_04 : pack 256 (C086_digit 4)=C086_rowCode 4 := by decide +kernel

private theorem C086_row_05 : pack 256 (C086_digit 5)=C086_rowCode 5 := by decide +kernel

private theorem C086_row_06 : pack 256 (C086_digit 6)=C086_rowCode 6 := by decide +kernel

private theorem C086_row_07 : pack 256 (C086_digit 7)=C086_rowCode 7 := by decide +kernel

private theorem C086_row_08 : pack 256 (C086_digit 8)=C086_rowCode 8 := by decide +kernel

private theorem C086_row_09 : pack 256 (C086_digit 9)=C086_rowCode 9 := by decide +kernel

private theorem C086_row_10 : pack 256 (C086_digit 10)=C086_rowCode 10 := by decide +kernel

private theorem C086_row_11 : pack 256 (C086_digit 11)=C086_rowCode 11 := by decide +kernel

private theorem C086_row_12 : pack 256 (C086_digit 12)=C086_rowCode 12 := by decide +kernel

private theorem C086_row_13 : pack 256 (C086_digit 13)=C086_rowCode 13 := by decide +kernel

theorem C086_row_binding : ∀ i : Fin 14, pack 256 (C086_digit i)=C086_rowCode i := by
  intro i
  fin_cases i
  · exact C086_row_00
  · exact C086_row_01
  · exact C086_row_02
  · exact C086_row_03
  · exact C086_row_04
  · exact C086_row_05
  · exact C086_row_06
  · exact C086_row_07
  · exact C086_row_08
  · exact C086_row_09
  · exact C086_row_10
  · exact C086_row_11
  · exact C086_row_12
  · exact C086_row_13

private theorem C086_column_00 : reversePack 256 (fun j : Fin 14 => C086_digit j 0)=C086_columnCode 0 := by decide +kernel

private theorem C086_column_01 : reversePack 256 (fun j : Fin 14 => C086_digit j 1)=C086_columnCode 1 := by decide +kernel

private theorem C086_column_02 : reversePack 256 (fun j : Fin 14 => C086_digit j 2)=C086_columnCode 2 := by decide +kernel

private theorem C086_column_03 : reversePack 256 (fun j : Fin 14 => C086_digit j 3)=C086_columnCode 3 := by decide +kernel

private theorem C086_column_04 : reversePack 256 (fun j : Fin 14 => C086_digit j 4)=C086_columnCode 4 := by decide +kernel

private theorem C086_column_05 : reversePack 256 (fun j : Fin 14 => C086_digit j 5)=C086_columnCode 5 := by decide +kernel

private theorem C086_column_06 : reversePack 256 (fun j : Fin 14 => C086_digit j 6)=C086_columnCode 6 := by decide +kernel

private theorem C086_column_07 : reversePack 256 (fun j : Fin 14 => C086_digit j 7)=C086_columnCode 7 := by decide +kernel

private theorem C086_column_08 : reversePack 256 (fun j : Fin 14 => C086_digit j 8)=C086_columnCode 8 := by decide +kernel

private theorem C086_column_09 : reversePack 256 (fun j : Fin 14 => C086_digit j 9)=C086_columnCode 9 := by decide +kernel

private theorem C086_column_10 : reversePack 256 (fun j : Fin 14 => C086_digit j 10)=C086_columnCode 10 := by decide +kernel

private theorem C086_column_11 : reversePack 256 (fun j : Fin 14 => C086_digit j 11)=C086_columnCode 11 := by decide +kernel

private theorem C086_column_12 : reversePack 256 (fun j : Fin 14 => C086_digit j 12)=C086_columnCode 12 := by decide +kernel

private theorem C086_column_13 : reversePack 256 (fun j : Fin 14 => C086_digit j 13)=C086_columnCode 13 := by decide +kernel

theorem C086_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C086_digit j i)=C086_columnCode i := by
  intro i
  fin_cases i
  · exact C086_column_00
  · exact C086_column_01
  · exact C086_column_02
  · exact C086_column_03
  · exact C086_column_04
  · exact C086_column_05
  · exact C086_column_06
  · exact C086_column_07
  · exact C086_column_08
  · exact C086_column_09
  · exact C086_column_10
  · exact C086_column_11
  · exact C086_column_12
  · exact C086_column_13

def C086_data : PackedData 14 5 256 where
  raw := C086_digit
  digit_lt := C086_bound
  rowCode := C086_rowCode
  columnCode := C086_columnCode
  row_binding := C086_row_binding
  column_binding := C086_column_binding

def C087_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 86202224652
  | 1 => 699144347779
  | 2 => 78721462370
  | 3 => 2225867985633
  | 4 => 1386218340892
  | 5 => 225542477468
  | 6 => 1195094640290
  | 7 => 1873948816410
  | 8 => 767863882786
  | 9 => 551903313920
  | 10 => 240594339921
  | 11 => 1169779082521
  | 12 => 2210873094940
  | 13 => 1884424311488
  | _ => 0

def C087_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 317223344029736480772766958340
  | 1 => 238615360497900555533501595649
  | 2 => 61165380609977174182269030564352
  | 3 => 20362261571925894361258215342080
  | 4 => 20521336885826709380896884195841
  | 5 => 40881736693100786882872544067587
  | 6 => 81367634805011152581591683956739
  | 7 => 61006308941743354868603920908800
  | 8 => 159699100771092798756492673026
  | 9 => 928455048054894467959881986
  | 10 => 61085222793007771168932469211904
  | 11 => 60926461809191145773842080792834
  | 12 => 60847541922797848150591936725505
  | 13 => 61164760435772741275037458235648
  | _ => 0

def C087_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81208866581898868923463050068224
  | 1 => 60847847790419387490672792633857
  | 2 => 40882041356611250369310882857216
  | 3 => 20600251922460453113697428242436
  | 4 => 81367324130001869916706487469058
  | 5 => 81367945503705837061335173694208
  | 6 => 40882354454194681733391728181506
  | 7 => 40802506126920428943554268758787
  | 8 => 40881734275248931478628745675521
  | 9 => 18889465931478614409217
  | 10 => 20441180268356697055979211326208
  | 11 => 20521334467974926602694652068098
  | 12 => 81368562065355682866308625530884
  | 13 => 929668714832695653545739011
  | _ => 0

def C087_digit (i j : Fin 14) : ℕ := packedDigit 3 (C087_lowColumnCode j) i.val

private theorem C087_bound_00 : ∀ j : Fin 14, C087_digit 0 j < 5 := by decide +kernel

private theorem C087_bound_01 : ∀ j : Fin 14, C087_digit 1 j < 5 := by decide +kernel

private theorem C087_bound_02 : ∀ j : Fin 14, C087_digit 2 j < 5 := by decide +kernel

private theorem C087_bound_03 : ∀ j : Fin 14, C087_digit 3 j < 5 := by decide +kernel

private theorem C087_bound_04 : ∀ j : Fin 14, C087_digit 4 j < 5 := by decide +kernel

private theorem C087_bound_05 : ∀ j : Fin 14, C087_digit 5 j < 5 := by decide +kernel

private theorem C087_bound_06 : ∀ j : Fin 14, C087_digit 6 j < 5 := by decide +kernel

private theorem C087_bound_07 : ∀ j : Fin 14, C087_digit 7 j < 5 := by decide +kernel

private theorem C087_bound_08 : ∀ j : Fin 14, C087_digit 8 j < 5 := by decide +kernel

private theorem C087_bound_09 : ∀ j : Fin 14, C087_digit 9 j < 5 := by decide +kernel

private theorem C087_bound_10 : ∀ j : Fin 14, C087_digit 10 j < 5 := by decide +kernel

private theorem C087_bound_11 : ∀ j : Fin 14, C087_digit 11 j < 5 := by decide +kernel

private theorem C087_bound_12 : ∀ j : Fin 14, C087_digit 12 j < 5 := by decide +kernel

private theorem C087_bound_13 : ∀ j : Fin 14, C087_digit 13 j < 5 := by decide +kernel

theorem C087_bound : ∀ i j : Fin 14, C087_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C087_bound_00 j
  · exact C087_bound_01 j
  · exact C087_bound_02 j
  · exact C087_bound_03 j
  · exact C087_bound_04 j
  · exact C087_bound_05 j
  · exact C087_bound_06 j
  · exact C087_bound_07 j
  · exact C087_bound_08 j
  · exact C087_bound_09 j
  · exact C087_bound_10 j
  · exact C087_bound_11 j
  · exact C087_bound_12 j
  · exact C087_bound_13 j

private theorem C087_row_00 : pack 256 (C087_digit 0)=C087_rowCode 0 := by decide +kernel

private theorem C087_row_01 : pack 256 (C087_digit 1)=C087_rowCode 1 := by decide +kernel

private theorem C087_row_02 : pack 256 (C087_digit 2)=C087_rowCode 2 := by decide +kernel

private theorem C087_row_03 : pack 256 (C087_digit 3)=C087_rowCode 3 := by decide +kernel

private theorem C087_row_04 : pack 256 (C087_digit 4)=C087_rowCode 4 := by decide +kernel

private theorem C087_row_05 : pack 256 (C087_digit 5)=C087_rowCode 5 := by decide +kernel

private theorem C087_row_06 : pack 256 (C087_digit 6)=C087_rowCode 6 := by decide +kernel

private theorem C087_row_07 : pack 256 (C087_digit 7)=C087_rowCode 7 := by decide +kernel

private theorem C087_row_08 : pack 256 (C087_digit 8)=C087_rowCode 8 := by decide +kernel

private theorem C087_row_09 : pack 256 (C087_digit 9)=C087_rowCode 9 := by decide +kernel

private theorem C087_row_10 : pack 256 (C087_digit 10)=C087_rowCode 10 := by decide +kernel

private theorem C087_row_11 : pack 256 (C087_digit 11)=C087_rowCode 11 := by decide +kernel

private theorem C087_row_12 : pack 256 (C087_digit 12)=C087_rowCode 12 := by decide +kernel

private theorem C087_row_13 : pack 256 (C087_digit 13)=C087_rowCode 13 := by decide +kernel

theorem C087_row_binding : ∀ i : Fin 14, pack 256 (C087_digit i)=C087_rowCode i := by
  intro i
  fin_cases i
  · exact C087_row_00
  · exact C087_row_01
  · exact C087_row_02
  · exact C087_row_03
  · exact C087_row_04
  · exact C087_row_05
  · exact C087_row_06
  · exact C087_row_07
  · exact C087_row_08
  · exact C087_row_09
  · exact C087_row_10
  · exact C087_row_11
  · exact C087_row_12
  · exact C087_row_13

private theorem C087_column_00 : reversePack 256 (fun j : Fin 14 => C087_digit j 0)=C087_columnCode 0 := by decide +kernel

private theorem C087_column_01 : reversePack 256 (fun j : Fin 14 => C087_digit j 1)=C087_columnCode 1 := by decide +kernel

private theorem C087_column_02 : reversePack 256 (fun j : Fin 14 => C087_digit j 2)=C087_columnCode 2 := by decide +kernel

private theorem C087_column_03 : reversePack 256 (fun j : Fin 14 => C087_digit j 3)=C087_columnCode 3 := by decide +kernel

private theorem C087_column_04 : reversePack 256 (fun j : Fin 14 => C087_digit j 4)=C087_columnCode 4 := by decide +kernel

private theorem C087_column_05 : reversePack 256 (fun j : Fin 14 => C087_digit j 5)=C087_columnCode 5 := by decide +kernel

private theorem C087_column_06 : reversePack 256 (fun j : Fin 14 => C087_digit j 6)=C087_columnCode 6 := by decide +kernel

private theorem C087_column_07 : reversePack 256 (fun j : Fin 14 => C087_digit j 7)=C087_columnCode 7 := by decide +kernel

private theorem C087_column_08 : reversePack 256 (fun j : Fin 14 => C087_digit j 8)=C087_columnCode 8 := by decide +kernel

private theorem C087_column_09 : reversePack 256 (fun j : Fin 14 => C087_digit j 9)=C087_columnCode 9 := by decide +kernel

private theorem C087_column_10 : reversePack 256 (fun j : Fin 14 => C087_digit j 10)=C087_columnCode 10 := by decide +kernel

private theorem C087_column_11 : reversePack 256 (fun j : Fin 14 => C087_digit j 11)=C087_columnCode 11 := by decide +kernel

private theorem C087_column_12 : reversePack 256 (fun j : Fin 14 => C087_digit j 12)=C087_columnCode 12 := by decide +kernel

private theorem C087_column_13 : reversePack 256 (fun j : Fin 14 => C087_digit j 13)=C087_columnCode 13 := by decide +kernel

theorem C087_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C087_digit j i)=C087_columnCode i := by
  intro i
  fin_cases i
  · exact C087_column_00
  · exact C087_column_01
  · exact C087_column_02
  · exact C087_column_03
  · exact C087_column_04
  · exact C087_column_05
  · exact C087_column_06
  · exact C087_column_07
  · exact C087_column_08
  · exact C087_column_09
  · exact C087_column_10
  · exact C087_column_11
  · exact C087_column_12
  · exact C087_column_13

def C087_data : PackedData 14 5 256 where
  raw := C087_digit
  digit_lt := C087_bound
  rowCode := C087_rowCode
  columnCode := C087_columnCode
  row_binding := C087_row_binding
  column_binding := C087_column_binding

def C088_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2434752610584
  | 1 => 1745423058506
  | 2 => 1659220833859
  | 3 => 1952080572579
  | 4 => 571230963852
  | 5 => 1195094640290
  | 6 => 767863882786
  | 7 => 551903313920
  | 8 => 225542477468
  | 9 => 240594339921
  | 10 => 1873948816410
  | 11 => 2210873094940
  | 12 => 1884424311488
  | 13 => 1169779082521
  | _ => 0

def C088_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20283649966338749057811190317568
  | 1 => 60848160902262008479198186832131
  | 2 => 81368560846948020062069247246596
  | 3 => 40644359291623872489780498596608
  | 4 => 81209798677836069818421920072704
  | 5 => 159697910771632884128833143809
  | 6 => 20600254344960383623556824630276
  | 7 => 40803122683810583278561758675460
  | 8 => 81130257403571130550725692687106
  | 9 => 60847231228806650782575080113156
  | 10 => 20521023755186785535440382394627
  | 11 => 237996409330613291515857928963
  | 12 => 20520097732194362806969980420355
  | 13 => 40803745261662950426109941056260
  | _ => 0

def C088_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 238922427600814495621552734980
  | 1 => 40644360500568427078859551342851
  | 2 => 60847541936927910275132757704707
  | 3 => 61164760445254439224659140609027
  | 4 => 81209490401751851915183093055489
  | 5 => 40882354454194681733391728181506
  | 6 => 40881734275248931478628745675521
  | 7 => 18889465931478614409217
  | 8 => 81367945503705837061335173694208
  | 9 => 20441180268356697055979211326208
  | 10 => 40802506126920428943554268758787
  | 11 => 81368562065355682866308625530884
  | 12 => 929668714832695653545739011
  | 13 => 20521334467974926602694652068098
  | _ => 0

def C088_digit (i j : Fin 14) : ℕ := packedDigit 3 (C088_lowColumnCode j) i.val

private theorem C088_bound_00 : ∀ j : Fin 14, C088_digit 0 j < 5 := by decide +kernel

private theorem C088_bound_01 : ∀ j : Fin 14, C088_digit 1 j < 5 := by decide +kernel

private theorem C088_bound_02 : ∀ j : Fin 14, C088_digit 2 j < 5 := by decide +kernel

private theorem C088_bound_03 : ∀ j : Fin 14, C088_digit 3 j < 5 := by decide +kernel

private theorem C088_bound_04 : ∀ j : Fin 14, C088_digit 4 j < 5 := by decide +kernel

private theorem C088_bound_05 : ∀ j : Fin 14, C088_digit 5 j < 5 := by decide +kernel

private theorem C088_bound_06 : ∀ j : Fin 14, C088_digit 6 j < 5 := by decide +kernel

private theorem C088_bound_07 : ∀ j : Fin 14, C088_digit 7 j < 5 := by decide +kernel

private theorem C088_bound_08 : ∀ j : Fin 14, C088_digit 8 j < 5 := by decide +kernel

private theorem C088_bound_09 : ∀ j : Fin 14, C088_digit 9 j < 5 := by decide +kernel

private theorem C088_bound_10 : ∀ j : Fin 14, C088_digit 10 j < 5 := by decide +kernel

private theorem C088_bound_11 : ∀ j : Fin 14, C088_digit 11 j < 5 := by decide +kernel

private theorem C088_bound_12 : ∀ j : Fin 14, C088_digit 12 j < 5 := by decide +kernel

private theorem C088_bound_13 : ∀ j : Fin 14, C088_digit 13 j < 5 := by decide +kernel

theorem C088_bound : ∀ i j : Fin 14, C088_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C088_bound_00 j
  · exact C088_bound_01 j
  · exact C088_bound_02 j
  · exact C088_bound_03 j
  · exact C088_bound_04 j
  · exact C088_bound_05 j
  · exact C088_bound_06 j
  · exact C088_bound_07 j
  · exact C088_bound_08 j
  · exact C088_bound_09 j
  · exact C088_bound_10 j
  · exact C088_bound_11 j
  · exact C088_bound_12 j
  · exact C088_bound_13 j

private theorem C088_row_00 : pack 256 (C088_digit 0)=C088_rowCode 0 := by decide +kernel

private theorem C088_row_01 : pack 256 (C088_digit 1)=C088_rowCode 1 := by decide +kernel

private theorem C088_row_02 : pack 256 (C088_digit 2)=C088_rowCode 2 := by decide +kernel

private theorem C088_row_03 : pack 256 (C088_digit 3)=C088_rowCode 3 := by decide +kernel

private theorem C088_row_04 : pack 256 (C088_digit 4)=C088_rowCode 4 := by decide +kernel

private theorem C088_row_05 : pack 256 (C088_digit 5)=C088_rowCode 5 := by decide +kernel

private theorem C088_row_06 : pack 256 (C088_digit 6)=C088_rowCode 6 := by decide +kernel

private theorem C088_row_07 : pack 256 (C088_digit 7)=C088_rowCode 7 := by decide +kernel

private theorem C088_row_08 : pack 256 (C088_digit 8)=C088_rowCode 8 := by decide +kernel

private theorem C088_row_09 : pack 256 (C088_digit 9)=C088_rowCode 9 := by decide +kernel

private theorem C088_row_10 : pack 256 (C088_digit 10)=C088_rowCode 10 := by decide +kernel

private theorem C088_row_11 : pack 256 (C088_digit 11)=C088_rowCode 11 := by decide +kernel

private theorem C088_row_12 : pack 256 (C088_digit 12)=C088_rowCode 12 := by decide +kernel

private theorem C088_row_13 : pack 256 (C088_digit 13)=C088_rowCode 13 := by decide +kernel

theorem C088_row_binding : ∀ i : Fin 14, pack 256 (C088_digit i)=C088_rowCode i := by
  intro i
  fin_cases i
  · exact C088_row_00
  · exact C088_row_01
  · exact C088_row_02
  · exact C088_row_03
  · exact C088_row_04
  · exact C088_row_05
  · exact C088_row_06
  · exact C088_row_07
  · exact C088_row_08
  · exact C088_row_09
  · exact C088_row_10
  · exact C088_row_11
  · exact C088_row_12
  · exact C088_row_13

private theorem C088_column_00 : reversePack 256 (fun j : Fin 14 => C088_digit j 0)=C088_columnCode 0 := by decide +kernel

private theorem C088_column_01 : reversePack 256 (fun j : Fin 14 => C088_digit j 1)=C088_columnCode 1 := by decide +kernel

private theorem C088_column_02 : reversePack 256 (fun j : Fin 14 => C088_digit j 2)=C088_columnCode 2 := by decide +kernel

private theorem C088_column_03 : reversePack 256 (fun j : Fin 14 => C088_digit j 3)=C088_columnCode 3 := by decide +kernel

private theorem C088_column_04 : reversePack 256 (fun j : Fin 14 => C088_digit j 4)=C088_columnCode 4 := by decide +kernel

private theorem C088_column_05 : reversePack 256 (fun j : Fin 14 => C088_digit j 5)=C088_columnCode 5 := by decide +kernel

private theorem C088_column_06 : reversePack 256 (fun j : Fin 14 => C088_digit j 6)=C088_columnCode 6 := by decide +kernel

private theorem C088_column_07 : reversePack 256 (fun j : Fin 14 => C088_digit j 7)=C088_columnCode 7 := by decide +kernel

private theorem C088_column_08 : reversePack 256 (fun j : Fin 14 => C088_digit j 8)=C088_columnCode 8 := by decide +kernel

private theorem C088_column_09 : reversePack 256 (fun j : Fin 14 => C088_digit j 9)=C088_columnCode 9 := by decide +kernel

private theorem C088_column_10 : reversePack 256 (fun j : Fin 14 => C088_digit j 10)=C088_columnCode 10 := by decide +kernel

private theorem C088_column_11 : reversePack 256 (fun j : Fin 14 => C088_digit j 11)=C088_columnCode 11 := by decide +kernel

private theorem C088_column_12 : reversePack 256 (fun j : Fin 14 => C088_digit j 12)=C088_columnCode 12 := by decide +kernel

private theorem C088_column_13 : reversePack 256 (fun j : Fin 14 => C088_digit j 13)=C088_columnCode 13 := by decide +kernel

theorem C088_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C088_digit j i)=C088_columnCode i := by
  intro i
  fin_cases i
  · exact C088_column_00
  · exact C088_column_01
  · exact C088_column_02
  · exact C088_column_03
  · exact C088_column_04
  · exact C088_column_05
  · exact C088_column_06
  · exact C088_column_07
  · exact C088_column_08
  · exact C088_column_09
  · exact C088_column_10
  · exact C088_column_11
  · exact C088_column_12
  · exact C088_column_13

def C088_data : PackedData 14 5 256 where
  raw := C088_digit
  digit_lt := C088_bound
  rowCode := C088_rowCode
  columnCode := C088_columnCode
  row_binding := C088_row_binding
  column_binding := C088_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches09

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches10
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C089_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1189203161185
  | 1 => 1178184517914
  | 2 => 147648299236
  | 3 => 2484711044113
  | 4 => 2233976537624
  | 5 => 2276523574033
  | 6 => 310320342784
  | 7 => 1396005709922
  | 8 => 2484839956641
  | 9 => 2499807912539
  | 10 => 2510832842824
  | 11 => 1961207052481
  | 12 => 1884424311488
  | 13 => 1169779082521
  | _ => 0

def C089_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20282719102847182077986225783297
  | 1 => 60847230034122005543962796098308
  | 2 => 81368252570864091517314041840641
  | 3 => 40645290150282824583054211679232
  | 4 => 81209798668446533532665635930115
  | 5 => 158767033149788168840016036352
  | 6 => 20600254344960600354886550356226
  | 7 => 40802506117420356874796603277824
  | 8 => 81129949108616109635093229732098
  | 9 => 60848470382512640781658261553668
  | 10 => 20520715479102927356122263257347
  | 11 => 238927277471048286459566031106
  | 12 => 20521336885900569540668537569537
  | 13 => 40803437004542273381774795997698
  | _ => 0

def C089_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599631752885792685403416953090
  | 1 => 40803746470625663809266261229826
  | 2 => 81447479538656529172653915832832
  | 3 => 20440868360754566806946938160132
  | 4 => 237685715376526150702742110212
  | 5 => 20442105077682198429913592168708
  | 6 => 1241576280069175063422960640
  | 7 => 40882046187536894728878508082178
  | 8 => 20599941242636283144413542155268
  | 9 => 61085224001933662838948052009988
  | 10 => 79542497413127070706110301188
  | 11 => 20283342908570175284251608744963
  | 12 => 929668714832695653545739011
  | 13 => 20521334467974926602694652068098
  | _ => 0

def C089_digit (i j : Fin 14) : ℕ := packedDigit 3 (C089_lowColumnCode j) i.val

private theorem C089_bound_00 : ∀ j : Fin 14, C089_digit 0 j < 5 := by decide +kernel

private theorem C089_bound_01 : ∀ j : Fin 14, C089_digit 1 j < 5 := by decide +kernel

private theorem C089_bound_02 : ∀ j : Fin 14, C089_digit 2 j < 5 := by decide +kernel

private theorem C089_bound_03 : ∀ j : Fin 14, C089_digit 3 j < 5 := by decide +kernel

private theorem C089_bound_04 : ∀ j : Fin 14, C089_digit 4 j < 5 := by decide +kernel

private theorem C089_bound_05 : ∀ j : Fin 14, C089_digit 5 j < 5 := by decide +kernel

private theorem C089_bound_06 : ∀ j : Fin 14, C089_digit 6 j < 5 := by decide +kernel

private theorem C089_bound_07 : ∀ j : Fin 14, C089_digit 7 j < 5 := by decide +kernel

private theorem C089_bound_08 : ∀ j : Fin 14, C089_digit 8 j < 5 := by decide +kernel

private theorem C089_bound_09 : ∀ j : Fin 14, C089_digit 9 j < 5 := by decide +kernel

private theorem C089_bound_10 : ∀ j : Fin 14, C089_digit 10 j < 5 := by decide +kernel

private theorem C089_bound_11 : ∀ j : Fin 14, C089_digit 11 j < 5 := by decide +kernel

private theorem C089_bound_12 : ∀ j : Fin 14, C089_digit 12 j < 5 := by decide +kernel

private theorem C089_bound_13 : ∀ j : Fin 14, C089_digit 13 j < 5 := by decide +kernel

theorem C089_bound : ∀ i j : Fin 14, C089_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C089_bound_00 j
  · exact C089_bound_01 j
  · exact C089_bound_02 j
  · exact C089_bound_03 j
  · exact C089_bound_04 j
  · exact C089_bound_05 j
  · exact C089_bound_06 j
  · exact C089_bound_07 j
  · exact C089_bound_08 j
  · exact C089_bound_09 j
  · exact C089_bound_10 j
  · exact C089_bound_11 j
  · exact C089_bound_12 j
  · exact C089_bound_13 j

private theorem C089_row_00 : pack 256 (C089_digit 0)=C089_rowCode 0 := by decide +kernel

private theorem C089_row_01 : pack 256 (C089_digit 1)=C089_rowCode 1 := by decide +kernel

private theorem C089_row_02 : pack 256 (C089_digit 2)=C089_rowCode 2 := by decide +kernel

private theorem C089_row_03 : pack 256 (C089_digit 3)=C089_rowCode 3 := by decide +kernel

private theorem C089_row_04 : pack 256 (C089_digit 4)=C089_rowCode 4 := by decide +kernel

private theorem C089_row_05 : pack 256 (C089_digit 5)=C089_rowCode 5 := by decide +kernel

private theorem C089_row_06 : pack 256 (C089_digit 6)=C089_rowCode 6 := by decide +kernel

private theorem C089_row_07 : pack 256 (C089_digit 7)=C089_rowCode 7 := by decide +kernel

private theorem C089_row_08 : pack 256 (C089_digit 8)=C089_rowCode 8 := by decide +kernel

private theorem C089_row_09 : pack 256 (C089_digit 9)=C089_rowCode 9 := by decide +kernel

private theorem C089_row_10 : pack 256 (C089_digit 10)=C089_rowCode 10 := by decide +kernel

private theorem C089_row_11 : pack 256 (C089_digit 11)=C089_rowCode 11 := by decide +kernel

private theorem C089_row_12 : pack 256 (C089_digit 12)=C089_rowCode 12 := by decide +kernel

private theorem C089_row_13 : pack 256 (C089_digit 13)=C089_rowCode 13 := by decide +kernel

theorem C089_row_binding : ∀ i : Fin 14, pack 256 (C089_digit i)=C089_rowCode i := by
  intro i
  fin_cases i
  · exact C089_row_00
  · exact C089_row_01
  · exact C089_row_02
  · exact C089_row_03
  · exact C089_row_04
  · exact C089_row_05
  · exact C089_row_06
  · exact C089_row_07
  · exact C089_row_08
  · exact C089_row_09
  · exact C089_row_10
  · exact C089_row_11
  · exact C089_row_12
  · exact C089_row_13

private theorem C089_column_00 : reversePack 256 (fun j : Fin 14 => C089_digit j 0)=C089_columnCode 0 := by decide +kernel

private theorem C089_column_01 : reversePack 256 (fun j : Fin 14 => C089_digit j 1)=C089_columnCode 1 := by decide +kernel

private theorem C089_column_02 : reversePack 256 (fun j : Fin 14 => C089_digit j 2)=C089_columnCode 2 := by decide +kernel

private theorem C089_column_03 : reversePack 256 (fun j : Fin 14 => C089_digit j 3)=C089_columnCode 3 := by decide +kernel

private theorem C089_column_04 : reversePack 256 (fun j : Fin 14 => C089_digit j 4)=C089_columnCode 4 := by decide +kernel

private theorem C089_column_05 : reversePack 256 (fun j : Fin 14 => C089_digit j 5)=C089_columnCode 5 := by decide +kernel

private theorem C089_column_06 : reversePack 256 (fun j : Fin 14 => C089_digit j 6)=C089_columnCode 6 := by decide +kernel

private theorem C089_column_07 : reversePack 256 (fun j : Fin 14 => C089_digit j 7)=C089_columnCode 7 := by decide +kernel

private theorem C089_column_08 : reversePack 256 (fun j : Fin 14 => C089_digit j 8)=C089_columnCode 8 := by decide +kernel

private theorem C089_column_09 : reversePack 256 (fun j : Fin 14 => C089_digit j 9)=C089_columnCode 9 := by decide +kernel

private theorem C089_column_10 : reversePack 256 (fun j : Fin 14 => C089_digit j 10)=C089_columnCode 10 := by decide +kernel

private theorem C089_column_11 : reversePack 256 (fun j : Fin 14 => C089_digit j 11)=C089_columnCode 11 := by decide +kernel

private theorem C089_column_12 : reversePack 256 (fun j : Fin 14 => C089_digit j 12)=C089_columnCode 12 := by decide +kernel

private theorem C089_column_13 : reversePack 256 (fun j : Fin 14 => C089_digit j 13)=C089_columnCode 13 := by decide +kernel

theorem C089_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C089_digit j i)=C089_columnCode i := by
  intro i
  fin_cases i
  · exact C089_column_00
  · exact C089_column_01
  · exact C089_column_02
  · exact C089_column_03
  · exact C089_column_04
  · exact C089_column_05
  · exact C089_column_06
  · exact C089_column_07
  · exact C089_column_08
  · exact C089_column_09
  · exact C089_column_10
  · exact C089_column_11
  · exact C089_column_12
  · exact C089_column_13

def C089_data : PackedData 14 5 256 where
  raw := C089_digit
  digit_lt := C089_bound
  rowCode := C089_rowCode
  columnCode := C089_columnCode
  row_binding := C089_row_binding
  column_binding := C089_column_binding

def C090_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 578114360017
  | 1 => 1258851438788
  | 2 => 70404583563
  | 3 => 98316949516
  | 4 => 656079660572
  | 5 => 310320342784
  | 6 => 2484839956641
  | 7 => 2499807912539
  | 8 => 2276523574033
  | 9 => 2510832842824
  | 10 => 1396005709922
  | 11 => 1884424311488
  | 12 => 1169779082521
  | 13 => 1961207052481
  | _ => 0

def C090_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20361640184036237189147191870465
  | 1 => 237689328005548741009317363714
  | 2 => 61165071129763578356157800121091
  | 3 => 81288409079256294911019331878913
  | 4 => 61164453378040773888447552356609
  | 5 => 20283029787356609155096182325506
  | 6 => 60927698554453263399598067810563
  | 7 => 159388416335596814246191760130
  | 8 => 20599322258486435615316470137090
  | 9 => 81367324125260912854950538904323
  | 10 => 40644980669995081209012610466818
  | 11 => 81130569306395914094478186512899
  | 12 => 81209799886761890563336129544704
  | 13 => 61006616027828185475547138097665
  | _ => 0

def C090_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20441795597394959457930761666561
  | 1 => 81130566874377031861069966082562
  | 2 => 60927075957674753571471717564672
  | 3 => 81208871417602003550474313335040
  | 4 => 81367326538408632909462400925953
  | 5 => 1241576280069175063422960640
  | 6 => 20599941242636283144413542155268
  | 7 => 61085224001933662838948052009988
  | 8 => 20442105077682198429913592168708
  | 9 => 79542497413127070706110301188
  | 10 => 40882046187536894728878508082178
  | 11 => 929668714832695653545739011
  | 12 => 20521334467974926602694652068098
  | 13 => 20283342908570175284251608744963
  | _ => 0

def C090_digit (i j : Fin 14) : ℕ := packedDigit 3 (C090_lowColumnCode j) i.val

private theorem C090_bound_00 : ∀ j : Fin 14, C090_digit 0 j < 5 := by decide +kernel

private theorem C090_bound_01 : ∀ j : Fin 14, C090_digit 1 j < 5 := by decide +kernel

private theorem C090_bound_02 : ∀ j : Fin 14, C090_digit 2 j < 5 := by decide +kernel

private theorem C090_bound_03 : ∀ j : Fin 14, C090_digit 3 j < 5 := by decide +kernel

private theorem C090_bound_04 : ∀ j : Fin 14, C090_digit 4 j < 5 := by decide +kernel

private theorem C090_bound_05 : ∀ j : Fin 14, C090_digit 5 j < 5 := by decide +kernel

private theorem C090_bound_06 : ∀ j : Fin 14, C090_digit 6 j < 5 := by decide +kernel

private theorem C090_bound_07 : ∀ j : Fin 14, C090_digit 7 j < 5 := by decide +kernel

private theorem C090_bound_08 : ∀ j : Fin 14, C090_digit 8 j < 5 := by decide +kernel

private theorem C090_bound_09 : ∀ j : Fin 14, C090_digit 9 j < 5 := by decide +kernel

private theorem C090_bound_10 : ∀ j : Fin 14, C090_digit 10 j < 5 := by decide +kernel

private theorem C090_bound_11 : ∀ j : Fin 14, C090_digit 11 j < 5 := by decide +kernel

private theorem C090_bound_12 : ∀ j : Fin 14, C090_digit 12 j < 5 := by decide +kernel

private theorem C090_bound_13 : ∀ j : Fin 14, C090_digit 13 j < 5 := by decide +kernel

theorem C090_bound : ∀ i j : Fin 14, C090_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C090_bound_00 j
  · exact C090_bound_01 j
  · exact C090_bound_02 j
  · exact C090_bound_03 j
  · exact C090_bound_04 j
  · exact C090_bound_05 j
  · exact C090_bound_06 j
  · exact C090_bound_07 j
  · exact C090_bound_08 j
  · exact C090_bound_09 j
  · exact C090_bound_10 j
  · exact C090_bound_11 j
  · exact C090_bound_12 j
  · exact C090_bound_13 j

private theorem C090_row_00 : pack 256 (C090_digit 0)=C090_rowCode 0 := by decide +kernel

private theorem C090_row_01 : pack 256 (C090_digit 1)=C090_rowCode 1 := by decide +kernel

private theorem C090_row_02 : pack 256 (C090_digit 2)=C090_rowCode 2 := by decide +kernel

private theorem C090_row_03 : pack 256 (C090_digit 3)=C090_rowCode 3 := by decide +kernel

private theorem C090_row_04 : pack 256 (C090_digit 4)=C090_rowCode 4 := by decide +kernel

private theorem C090_row_05 : pack 256 (C090_digit 5)=C090_rowCode 5 := by decide +kernel

private theorem C090_row_06 : pack 256 (C090_digit 6)=C090_rowCode 6 := by decide +kernel

private theorem C090_row_07 : pack 256 (C090_digit 7)=C090_rowCode 7 := by decide +kernel

private theorem C090_row_08 : pack 256 (C090_digit 8)=C090_rowCode 8 := by decide +kernel

private theorem C090_row_09 : pack 256 (C090_digit 9)=C090_rowCode 9 := by decide +kernel

private theorem C090_row_10 : pack 256 (C090_digit 10)=C090_rowCode 10 := by decide +kernel

private theorem C090_row_11 : pack 256 (C090_digit 11)=C090_rowCode 11 := by decide +kernel

private theorem C090_row_12 : pack 256 (C090_digit 12)=C090_rowCode 12 := by decide +kernel

private theorem C090_row_13 : pack 256 (C090_digit 13)=C090_rowCode 13 := by decide +kernel

theorem C090_row_binding : ∀ i : Fin 14, pack 256 (C090_digit i)=C090_rowCode i := by
  intro i
  fin_cases i
  · exact C090_row_00
  · exact C090_row_01
  · exact C090_row_02
  · exact C090_row_03
  · exact C090_row_04
  · exact C090_row_05
  · exact C090_row_06
  · exact C090_row_07
  · exact C090_row_08
  · exact C090_row_09
  · exact C090_row_10
  · exact C090_row_11
  · exact C090_row_12
  · exact C090_row_13

private theorem C090_column_00 : reversePack 256 (fun j : Fin 14 => C090_digit j 0)=C090_columnCode 0 := by decide +kernel

private theorem C090_column_01 : reversePack 256 (fun j : Fin 14 => C090_digit j 1)=C090_columnCode 1 := by decide +kernel

private theorem C090_column_02 : reversePack 256 (fun j : Fin 14 => C090_digit j 2)=C090_columnCode 2 := by decide +kernel

private theorem C090_column_03 : reversePack 256 (fun j : Fin 14 => C090_digit j 3)=C090_columnCode 3 := by decide +kernel

private theorem C090_column_04 : reversePack 256 (fun j : Fin 14 => C090_digit j 4)=C090_columnCode 4 := by decide +kernel

private theorem C090_column_05 : reversePack 256 (fun j : Fin 14 => C090_digit j 5)=C090_columnCode 5 := by decide +kernel

private theorem C090_column_06 : reversePack 256 (fun j : Fin 14 => C090_digit j 6)=C090_columnCode 6 := by decide +kernel

private theorem C090_column_07 : reversePack 256 (fun j : Fin 14 => C090_digit j 7)=C090_columnCode 7 := by decide +kernel

private theorem C090_column_08 : reversePack 256 (fun j : Fin 14 => C090_digit j 8)=C090_columnCode 8 := by decide +kernel

private theorem C090_column_09 : reversePack 256 (fun j : Fin 14 => C090_digit j 9)=C090_columnCode 9 := by decide +kernel

private theorem C090_column_10 : reversePack 256 (fun j : Fin 14 => C090_digit j 10)=C090_columnCode 10 := by decide +kernel

private theorem C090_column_11 : reversePack 256 (fun j : Fin 14 => C090_digit j 11)=C090_columnCode 11 := by decide +kernel

private theorem C090_column_12 : reversePack 256 (fun j : Fin 14 => C090_digit j 12)=C090_columnCode 12 := by decide +kernel

private theorem C090_column_13 : reversePack 256 (fun j : Fin 14 => C090_digit j 13)=C090_columnCode 13 := by decide +kernel

theorem C090_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C090_digit j i)=C090_columnCode i := by
  intro i
  fin_cases i
  · exact C090_column_00
  · exact C090_column_01
  · exact C090_column_02
  · exact C090_column_03
  · exact C090_column_04
  · exact C090_column_05
  · exact C090_column_06
  · exact C090_column_07
  · exact C090_column_08
  · exact C090_column_09
  · exact C090_column_10
  · exact C090_column_11
  · exact C090_column_12
  · exact C090_column_13

def C090_data : PackedData 14 5 256 where
  raw := C090_digit
  digit_lt := C090_bound
  rowCode := C090_rowCode
  columnCode := C090_columnCode
  row_binding := C090_row_binding
  column_binding := C090_column_binding

def C091_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 647521707265
  | 1 => 563116885530
  | 2 => 156953355268
  | 3 => 636752082696
  | 4 => 1868737431624
  | 5 => 1804163220692
  | 6 => 166467847377
  | 7 => 1731182766083
  | 8 => 1410920658978
  | 9 => 1258765423769
  | 10 => 1873948816410
  | 11 => 1401773098760
  | 12 => 1169779082521
  | 13 => 1961207052481
  | _ => 0

def C091_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20361640188777050420471346233857
  | 1 => 237997613570960191793943020288
  | 2 => 61165379410496087815957946302468
  | 3 => 81289025622035122373017104155394
  | 4 => 61164145092567379422299440677890
  | 5 => 20282413230447648918342729990914
  | 6 => 60927698545063870663889455742979
  | 7 => 158765819538712015953318707970
  | 8 => 20599322272616785128016058713091
  | 9 => 81368563269485276401242160038656
  | 10 => 40644358082679894639630224589827
  | 11 => 81130569297006377806509977501955
  | 12 => 81210108153456282822335017385985
  | 13 => 61006307742262484111034075316481
  | _ => 0

def C091_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20283649971024438226397861970177
  | 1 => 40802507340568399717098296770561
  | 2 => 81129640841976913209453361365504
  | 3 => 80469743553449088110490157313
  | 4 => 79542502190834067271894237955
  | 5 => 81289025612590101737643951915523
  | 6 => 20441796820506109092447599657472
  | 7 => 60847233656121614683467115725059
  | 8 => 40881736707249439867774611751938
  | 9 => 20520715483788184463944022360578
  | 10 => 40802506126920428943554268758787
  | 11 => 80469729331297073624292459522
  | 12 => 20521334467974926602694652068098
  | 13 => 20283342908570175284251608744963
  | _ => 0

def C091_digit (i j : Fin 14) : ℕ := packedDigit 3 (C091_lowColumnCode j) i.val

private theorem C091_bound_00 : ∀ j : Fin 14, C091_digit 0 j < 5 := by decide +kernel

private theorem C091_bound_01 : ∀ j : Fin 14, C091_digit 1 j < 5 := by decide +kernel

private theorem C091_bound_02 : ∀ j : Fin 14, C091_digit 2 j < 5 := by decide +kernel

private theorem C091_bound_03 : ∀ j : Fin 14, C091_digit 3 j < 5 := by decide +kernel

private theorem C091_bound_04 : ∀ j : Fin 14, C091_digit 4 j < 5 := by decide +kernel

private theorem C091_bound_05 : ∀ j : Fin 14, C091_digit 5 j < 5 := by decide +kernel

private theorem C091_bound_06 : ∀ j : Fin 14, C091_digit 6 j < 5 := by decide +kernel

private theorem C091_bound_07 : ∀ j : Fin 14, C091_digit 7 j < 5 := by decide +kernel

private theorem C091_bound_08 : ∀ j : Fin 14, C091_digit 8 j < 5 := by decide +kernel

private theorem C091_bound_09 : ∀ j : Fin 14, C091_digit 9 j < 5 := by decide +kernel

private theorem C091_bound_10 : ∀ j : Fin 14, C091_digit 10 j < 5 := by decide +kernel

private theorem C091_bound_11 : ∀ j : Fin 14, C091_digit 11 j < 5 := by decide +kernel

private theorem C091_bound_12 : ∀ j : Fin 14, C091_digit 12 j < 5 := by decide +kernel

private theorem C091_bound_13 : ∀ j : Fin 14, C091_digit 13 j < 5 := by decide +kernel

theorem C091_bound : ∀ i j : Fin 14, C091_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C091_bound_00 j
  · exact C091_bound_01 j
  · exact C091_bound_02 j
  · exact C091_bound_03 j
  · exact C091_bound_04 j
  · exact C091_bound_05 j
  · exact C091_bound_06 j
  · exact C091_bound_07 j
  · exact C091_bound_08 j
  · exact C091_bound_09 j
  · exact C091_bound_10 j
  · exact C091_bound_11 j
  · exact C091_bound_12 j
  · exact C091_bound_13 j

private theorem C091_row_00 : pack 256 (C091_digit 0)=C091_rowCode 0 := by decide +kernel

private theorem C091_row_01 : pack 256 (C091_digit 1)=C091_rowCode 1 := by decide +kernel

private theorem C091_row_02 : pack 256 (C091_digit 2)=C091_rowCode 2 := by decide +kernel

private theorem C091_row_03 : pack 256 (C091_digit 3)=C091_rowCode 3 := by decide +kernel

private theorem C091_row_04 : pack 256 (C091_digit 4)=C091_rowCode 4 := by decide +kernel

private theorem C091_row_05 : pack 256 (C091_digit 5)=C091_rowCode 5 := by decide +kernel

private theorem C091_row_06 : pack 256 (C091_digit 6)=C091_rowCode 6 := by decide +kernel

private theorem C091_row_07 : pack 256 (C091_digit 7)=C091_rowCode 7 := by decide +kernel

private theorem C091_row_08 : pack 256 (C091_digit 8)=C091_rowCode 8 := by decide +kernel

private theorem C091_row_09 : pack 256 (C091_digit 9)=C091_rowCode 9 := by decide +kernel

private theorem C091_row_10 : pack 256 (C091_digit 10)=C091_rowCode 10 := by decide +kernel

private theorem C091_row_11 : pack 256 (C091_digit 11)=C091_rowCode 11 := by decide +kernel

private theorem C091_row_12 : pack 256 (C091_digit 12)=C091_rowCode 12 := by decide +kernel

private theorem C091_row_13 : pack 256 (C091_digit 13)=C091_rowCode 13 := by decide +kernel

theorem C091_row_binding : ∀ i : Fin 14, pack 256 (C091_digit i)=C091_rowCode i := by
  intro i
  fin_cases i
  · exact C091_row_00
  · exact C091_row_01
  · exact C091_row_02
  · exact C091_row_03
  · exact C091_row_04
  · exact C091_row_05
  · exact C091_row_06
  · exact C091_row_07
  · exact C091_row_08
  · exact C091_row_09
  · exact C091_row_10
  · exact C091_row_11
  · exact C091_row_12
  · exact C091_row_13

private theorem C091_column_00 : reversePack 256 (fun j : Fin 14 => C091_digit j 0)=C091_columnCode 0 := by decide +kernel

private theorem C091_column_01 : reversePack 256 (fun j : Fin 14 => C091_digit j 1)=C091_columnCode 1 := by decide +kernel

private theorem C091_column_02 : reversePack 256 (fun j : Fin 14 => C091_digit j 2)=C091_columnCode 2 := by decide +kernel

private theorem C091_column_03 : reversePack 256 (fun j : Fin 14 => C091_digit j 3)=C091_columnCode 3 := by decide +kernel

private theorem C091_column_04 : reversePack 256 (fun j : Fin 14 => C091_digit j 4)=C091_columnCode 4 := by decide +kernel

private theorem C091_column_05 : reversePack 256 (fun j : Fin 14 => C091_digit j 5)=C091_columnCode 5 := by decide +kernel

private theorem C091_column_06 : reversePack 256 (fun j : Fin 14 => C091_digit j 6)=C091_columnCode 6 := by decide +kernel

private theorem C091_column_07 : reversePack 256 (fun j : Fin 14 => C091_digit j 7)=C091_columnCode 7 := by decide +kernel

private theorem C091_column_08 : reversePack 256 (fun j : Fin 14 => C091_digit j 8)=C091_columnCode 8 := by decide +kernel

private theorem C091_column_09 : reversePack 256 (fun j : Fin 14 => C091_digit j 9)=C091_columnCode 9 := by decide +kernel

private theorem C091_column_10 : reversePack 256 (fun j : Fin 14 => C091_digit j 10)=C091_columnCode 10 := by decide +kernel

private theorem C091_column_11 : reversePack 256 (fun j : Fin 14 => C091_digit j 11)=C091_columnCode 11 := by decide +kernel

private theorem C091_column_12 : reversePack 256 (fun j : Fin 14 => C091_digit j 12)=C091_columnCode 12 := by decide +kernel

private theorem C091_column_13 : reversePack 256 (fun j : Fin 14 => C091_digit j 13)=C091_columnCode 13 := by decide +kernel

theorem C091_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C091_digit j i)=C091_columnCode i := by
  intro i
  fin_cases i
  · exact C091_column_00
  · exact C091_column_01
  · exact C091_column_02
  · exact C091_column_03
  · exact C091_column_04
  · exact C091_column_05
  · exact C091_column_06
  · exact C091_column_07
  · exact C091_column_08
  · exact C091_column_09
  · exact C091_column_10
  · exact C091_column_11
  · exact C091_column_12
  · exact C091_column_13

def C091_data : PackedData 14 5 256 where
  raw := C091_digit
  digit_lt := C091_bound
  rowCode := C091_rowCode
  columnCode := C091_columnCode
  row_binding := C091_row_binding
  column_binding := C091_column_binding

def C092_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 792712061467
  | 1 => 716782318304
  | 2 => 1721382217876
  | 3 => 1272724362016
  | 4 => 1866432399552
  | 5 => 1410920658978
  | 6 => 1804163220692
  | 7 => 1873948816410
  | 8 => 166467847377
  | 9 => 1731182766083
  | 10 => 1258765423769
  | 11 => 1961207052481
  | 12 => 1401773098760
  | 13 => 1169779082521
  | _ => 0

def C092_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20282720311773002819614802182147
  | 1 => 60926460600283844681600421987331
  | 2 => 81447481937600183387286715630336
  | 3 => 40803744071663562572387655614721
  | 4 => 81130568088080701463756328272642
  | 5 => 309489787745359958227551236
  | 6 => 20600251927108960565985338721028
  | 7 => 40644049806595604963570871370754
  | 8 => 81129952744801407954360717148929
  | 9 => 61165381828347870875635121456130
  | 10 => 20362261590833734133696321225474
  | 11 => 238924850211569019945092121348
  | 12 => 20600562616359129095014772179459
  | 13 => 40724206419380289255574035693825
  | _ => 0

def C092_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61084914516942432635719929561857
  | 1 => 317842328253444727111084605953
  | 2 => 81288718554802865331997830545667
  | 3 => 318151803763120254766287159810
  | 4 => 933309696139516692991640323
  | 5 => 40881736707249439867774611751938
  | 6 => 81289025612590101737643951915523
  | 7 => 40802506126920428943554268758787
  | 8 => 20441796820506109092447599657472
  | 9 => 60847233656121614683467115725059
  | 10 => 20520715483788184463944022360578
  | 11 => 20283342908570175284251608744963
  | 12 => 80469729331297073624292459522
  | 13 => 20521334467974926602694652068098
  | _ => 0

def C092_digit (i j : Fin 14) : ℕ := packedDigit 3 (C092_lowColumnCode j) i.val

private theorem C092_bound_00 : ∀ j : Fin 14, C092_digit 0 j < 5 := by decide +kernel

private theorem C092_bound_01 : ∀ j : Fin 14, C092_digit 1 j < 5 := by decide +kernel

private theorem C092_bound_02 : ∀ j : Fin 14, C092_digit 2 j < 5 := by decide +kernel

private theorem C092_bound_03 : ∀ j : Fin 14, C092_digit 3 j < 5 := by decide +kernel

private theorem C092_bound_04 : ∀ j : Fin 14, C092_digit 4 j < 5 := by decide +kernel

private theorem C092_bound_05 : ∀ j : Fin 14, C092_digit 5 j < 5 := by decide +kernel

private theorem C092_bound_06 : ∀ j : Fin 14, C092_digit 6 j < 5 := by decide +kernel

private theorem C092_bound_07 : ∀ j : Fin 14, C092_digit 7 j < 5 := by decide +kernel

private theorem C092_bound_08 : ∀ j : Fin 14, C092_digit 8 j < 5 := by decide +kernel

private theorem C092_bound_09 : ∀ j : Fin 14, C092_digit 9 j < 5 := by decide +kernel

private theorem C092_bound_10 : ∀ j : Fin 14, C092_digit 10 j < 5 := by decide +kernel

private theorem C092_bound_11 : ∀ j : Fin 14, C092_digit 11 j < 5 := by decide +kernel

private theorem C092_bound_12 : ∀ j : Fin 14, C092_digit 12 j < 5 := by decide +kernel

private theorem C092_bound_13 : ∀ j : Fin 14, C092_digit 13 j < 5 := by decide +kernel

theorem C092_bound : ∀ i j : Fin 14, C092_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C092_bound_00 j
  · exact C092_bound_01 j
  · exact C092_bound_02 j
  · exact C092_bound_03 j
  · exact C092_bound_04 j
  · exact C092_bound_05 j
  · exact C092_bound_06 j
  · exact C092_bound_07 j
  · exact C092_bound_08 j
  · exact C092_bound_09 j
  · exact C092_bound_10 j
  · exact C092_bound_11 j
  · exact C092_bound_12 j
  · exact C092_bound_13 j

private theorem C092_row_00 : pack 256 (C092_digit 0)=C092_rowCode 0 := by decide +kernel

private theorem C092_row_01 : pack 256 (C092_digit 1)=C092_rowCode 1 := by decide +kernel

private theorem C092_row_02 : pack 256 (C092_digit 2)=C092_rowCode 2 := by decide +kernel

private theorem C092_row_03 : pack 256 (C092_digit 3)=C092_rowCode 3 := by decide +kernel

private theorem C092_row_04 : pack 256 (C092_digit 4)=C092_rowCode 4 := by decide +kernel

private theorem C092_row_05 : pack 256 (C092_digit 5)=C092_rowCode 5 := by decide +kernel

private theorem C092_row_06 : pack 256 (C092_digit 6)=C092_rowCode 6 := by decide +kernel

private theorem C092_row_07 : pack 256 (C092_digit 7)=C092_rowCode 7 := by decide +kernel

private theorem C092_row_08 : pack 256 (C092_digit 8)=C092_rowCode 8 := by decide +kernel

private theorem C092_row_09 : pack 256 (C092_digit 9)=C092_rowCode 9 := by decide +kernel

private theorem C092_row_10 : pack 256 (C092_digit 10)=C092_rowCode 10 := by decide +kernel

private theorem C092_row_11 : pack 256 (C092_digit 11)=C092_rowCode 11 := by decide +kernel

private theorem C092_row_12 : pack 256 (C092_digit 12)=C092_rowCode 12 := by decide +kernel

private theorem C092_row_13 : pack 256 (C092_digit 13)=C092_rowCode 13 := by decide +kernel

theorem C092_row_binding : ∀ i : Fin 14, pack 256 (C092_digit i)=C092_rowCode i := by
  intro i
  fin_cases i
  · exact C092_row_00
  · exact C092_row_01
  · exact C092_row_02
  · exact C092_row_03
  · exact C092_row_04
  · exact C092_row_05
  · exact C092_row_06
  · exact C092_row_07
  · exact C092_row_08
  · exact C092_row_09
  · exact C092_row_10
  · exact C092_row_11
  · exact C092_row_12
  · exact C092_row_13

private theorem C092_column_00 : reversePack 256 (fun j : Fin 14 => C092_digit j 0)=C092_columnCode 0 := by decide +kernel

private theorem C092_column_01 : reversePack 256 (fun j : Fin 14 => C092_digit j 1)=C092_columnCode 1 := by decide +kernel

private theorem C092_column_02 : reversePack 256 (fun j : Fin 14 => C092_digit j 2)=C092_columnCode 2 := by decide +kernel

private theorem C092_column_03 : reversePack 256 (fun j : Fin 14 => C092_digit j 3)=C092_columnCode 3 := by decide +kernel

private theorem C092_column_04 : reversePack 256 (fun j : Fin 14 => C092_digit j 4)=C092_columnCode 4 := by decide +kernel

private theorem C092_column_05 : reversePack 256 (fun j : Fin 14 => C092_digit j 5)=C092_columnCode 5 := by decide +kernel

private theorem C092_column_06 : reversePack 256 (fun j : Fin 14 => C092_digit j 6)=C092_columnCode 6 := by decide +kernel

private theorem C092_column_07 : reversePack 256 (fun j : Fin 14 => C092_digit j 7)=C092_columnCode 7 := by decide +kernel

private theorem C092_column_08 : reversePack 256 (fun j : Fin 14 => C092_digit j 8)=C092_columnCode 8 := by decide +kernel

private theorem C092_column_09 : reversePack 256 (fun j : Fin 14 => C092_digit j 9)=C092_columnCode 9 := by decide +kernel

private theorem C092_column_10 : reversePack 256 (fun j : Fin 14 => C092_digit j 10)=C092_columnCode 10 := by decide +kernel

private theorem C092_column_11 : reversePack 256 (fun j : Fin 14 => C092_digit j 11)=C092_columnCode 11 := by decide +kernel

private theorem C092_column_12 : reversePack 256 (fun j : Fin 14 => C092_digit j 12)=C092_columnCode 12 := by decide +kernel

private theorem C092_column_13 : reversePack 256 (fun j : Fin 14 => C092_digit j 13)=C092_columnCode 13 := by decide +kernel

theorem C092_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C092_digit j i)=C092_columnCode i := by
  intro i
  fin_cases i
  · exact C092_column_00
  · exact C092_column_01
  · exact C092_column_02
  · exact C092_column_03
  · exact C092_column_04
  · exact C092_column_05
  · exact C092_column_06
  · exact C092_column_07
  · exact C092_column_08
  · exact C092_column_09
  · exact C092_column_10
  · exact C092_column_11
  · exact C092_column_12
  · exact C092_column_13

def C092_data : PackedData 14 5 256 where
  raw := C092_digit
  digit_lt := C092_bound
  rowCode := C092_rowCode
  columnCode := C092_columnCode
  row_binding := C092_row_binding
  column_binding := C092_column_binding

def C093_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 567242260611
  | 1 => 2362439963236
  | 2 => 647505264898
  | 3 => 576776450723
  | 4 => 1101981057536
  | 5 => 1788908807394
  | 6 => 2212451431050
  | 7 => 1127431931492
  | 8 => 656610037964
  | 9 => 2220653888545
  | 10 => 1396005709922
  | 11 => 1823222277408
  | 12 => 1401773098760
  | 13 => 1169779082521
  | _ => 0

def C093_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20282412026299751907895262970883
  | 1 => 60927699768120040640028428207104
  | 2 => 81447790213684256897130943480066
  | 3 => 40803127510014004431528998732032
  | 4 => 81130259821385877137361098506496
  | 5 => 1218444628635866794033668
  | 6 => 20599635374940957102915822289153
  | 7 => 40645288946079155279612113715970
  | 8 => 81129638419347494926043813381122
  | 9 => 61164142674734042821918101340418
  | 10 => 20362261590833807317190265995264
  | 11 => 238924854952454018605150044930
  | 12 => 20599946059450095669248308347392
  | 13 => 40724206424121030707493528994817
  | _ => 0

def C093_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60847847781048513561025646297089
  | 1 => 81446861763358712883299454484996
  | 2 => 40566057166306167931467999674625
  | 3 => 61164761654198634652771683598337
  | 4 => 1208944554873861171052546
  | 5 => 40882662739760094028609890550275
  | 6 => 40644667562985508015526912262148
  | 7 => 81446864176525022665671392296962
  | 8 => 81209795036946563528869948948737
  | 9 => 20599324690486871102447679569924
  | 10 => 40882046187536894728878508082178
  | 11 => 318153017392788109140693352963
  | 12 => 80469729331297073624292459522
  | 13 => 20521334467974926602694652068098
  | _ => 0

def C093_digit (i j : Fin 14) : ℕ := packedDigit 3 (C093_lowColumnCode j) i.val

private theorem C093_bound_00 : ∀ j : Fin 14, C093_digit 0 j < 5 := by decide +kernel

private theorem C093_bound_01 : ∀ j : Fin 14, C093_digit 1 j < 5 := by decide +kernel

private theorem C093_bound_02 : ∀ j : Fin 14, C093_digit 2 j < 5 := by decide +kernel

private theorem C093_bound_03 : ∀ j : Fin 14, C093_digit 3 j < 5 := by decide +kernel

private theorem C093_bound_04 : ∀ j : Fin 14, C093_digit 4 j < 5 := by decide +kernel

private theorem C093_bound_05 : ∀ j : Fin 14, C093_digit 5 j < 5 := by decide +kernel

private theorem C093_bound_06 : ∀ j : Fin 14, C093_digit 6 j < 5 := by decide +kernel

private theorem C093_bound_07 : ∀ j : Fin 14, C093_digit 7 j < 5 := by decide +kernel

private theorem C093_bound_08 : ∀ j : Fin 14, C093_digit 8 j < 5 := by decide +kernel

private theorem C093_bound_09 : ∀ j : Fin 14, C093_digit 9 j < 5 := by decide +kernel

private theorem C093_bound_10 : ∀ j : Fin 14, C093_digit 10 j < 5 := by decide +kernel

private theorem C093_bound_11 : ∀ j : Fin 14, C093_digit 11 j < 5 := by decide +kernel

private theorem C093_bound_12 : ∀ j : Fin 14, C093_digit 12 j < 5 := by decide +kernel

private theorem C093_bound_13 : ∀ j : Fin 14, C093_digit 13 j < 5 := by decide +kernel

theorem C093_bound : ∀ i j : Fin 14, C093_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C093_bound_00 j
  · exact C093_bound_01 j
  · exact C093_bound_02 j
  · exact C093_bound_03 j
  · exact C093_bound_04 j
  · exact C093_bound_05 j
  · exact C093_bound_06 j
  · exact C093_bound_07 j
  · exact C093_bound_08 j
  · exact C093_bound_09 j
  · exact C093_bound_10 j
  · exact C093_bound_11 j
  · exact C093_bound_12 j
  · exact C093_bound_13 j

private theorem C093_row_00 : pack 256 (C093_digit 0)=C093_rowCode 0 := by decide +kernel

private theorem C093_row_01 : pack 256 (C093_digit 1)=C093_rowCode 1 := by decide +kernel

private theorem C093_row_02 : pack 256 (C093_digit 2)=C093_rowCode 2 := by decide +kernel

private theorem C093_row_03 : pack 256 (C093_digit 3)=C093_rowCode 3 := by decide +kernel

private theorem C093_row_04 : pack 256 (C093_digit 4)=C093_rowCode 4 := by decide +kernel

private theorem C093_row_05 : pack 256 (C093_digit 5)=C093_rowCode 5 := by decide +kernel

private theorem C093_row_06 : pack 256 (C093_digit 6)=C093_rowCode 6 := by decide +kernel

private theorem C093_row_07 : pack 256 (C093_digit 7)=C093_rowCode 7 := by decide +kernel

private theorem C093_row_08 : pack 256 (C093_digit 8)=C093_rowCode 8 := by decide +kernel

private theorem C093_row_09 : pack 256 (C093_digit 9)=C093_rowCode 9 := by decide +kernel

private theorem C093_row_10 : pack 256 (C093_digit 10)=C093_rowCode 10 := by decide +kernel

private theorem C093_row_11 : pack 256 (C093_digit 11)=C093_rowCode 11 := by decide +kernel

private theorem C093_row_12 : pack 256 (C093_digit 12)=C093_rowCode 12 := by decide +kernel

private theorem C093_row_13 : pack 256 (C093_digit 13)=C093_rowCode 13 := by decide +kernel

theorem C093_row_binding : ∀ i : Fin 14, pack 256 (C093_digit i)=C093_rowCode i := by
  intro i
  fin_cases i
  · exact C093_row_00
  · exact C093_row_01
  · exact C093_row_02
  · exact C093_row_03
  · exact C093_row_04
  · exact C093_row_05
  · exact C093_row_06
  · exact C093_row_07
  · exact C093_row_08
  · exact C093_row_09
  · exact C093_row_10
  · exact C093_row_11
  · exact C093_row_12
  · exact C093_row_13

private theorem C093_column_00 : reversePack 256 (fun j : Fin 14 => C093_digit j 0)=C093_columnCode 0 := by decide +kernel

private theorem C093_column_01 : reversePack 256 (fun j : Fin 14 => C093_digit j 1)=C093_columnCode 1 := by decide +kernel

private theorem C093_column_02 : reversePack 256 (fun j : Fin 14 => C093_digit j 2)=C093_columnCode 2 := by decide +kernel

private theorem C093_column_03 : reversePack 256 (fun j : Fin 14 => C093_digit j 3)=C093_columnCode 3 := by decide +kernel

private theorem C093_column_04 : reversePack 256 (fun j : Fin 14 => C093_digit j 4)=C093_columnCode 4 := by decide +kernel

private theorem C093_column_05 : reversePack 256 (fun j : Fin 14 => C093_digit j 5)=C093_columnCode 5 := by decide +kernel

private theorem C093_column_06 : reversePack 256 (fun j : Fin 14 => C093_digit j 6)=C093_columnCode 6 := by decide +kernel

private theorem C093_column_07 : reversePack 256 (fun j : Fin 14 => C093_digit j 7)=C093_columnCode 7 := by decide +kernel

private theorem C093_column_08 : reversePack 256 (fun j : Fin 14 => C093_digit j 8)=C093_columnCode 8 := by decide +kernel

private theorem C093_column_09 : reversePack 256 (fun j : Fin 14 => C093_digit j 9)=C093_columnCode 9 := by decide +kernel

private theorem C093_column_10 : reversePack 256 (fun j : Fin 14 => C093_digit j 10)=C093_columnCode 10 := by decide +kernel

private theorem C093_column_11 : reversePack 256 (fun j : Fin 14 => C093_digit j 11)=C093_columnCode 11 := by decide +kernel

private theorem C093_column_12 : reversePack 256 (fun j : Fin 14 => C093_digit j 12)=C093_columnCode 12 := by decide +kernel

private theorem C093_column_13 : reversePack 256 (fun j : Fin 14 => C093_digit j 13)=C093_columnCode 13 := by decide +kernel

theorem C093_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C093_digit j i)=C093_columnCode i := by
  intro i
  fin_cases i
  · exact C093_column_00
  · exact C093_column_01
  · exact C093_column_02
  · exact C093_column_03
  · exact C093_column_04
  · exact C093_column_05
  · exact C093_column_06
  · exact C093_column_07
  · exact C093_column_08
  · exact C093_column_09
  · exact C093_column_10
  · exact C093_column_11
  · exact C093_column_12
  · exact C093_column_13

def C093_data : PackedData 14 5 256 where
  raw := C093_digit
  digit_lt := C093_bound
  rowCode := C093_rowCode
  columnCode := C093_columnCode
  row_binding := C093_row_binding
  column_binding := C093_column_binding

def C094_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 853914794056
  | 1 => 690742102024
  | 2 => 166449678538
  | 3 => 568164950218
  | 4 => 2221087959242
  | 5 => 2212451431050
  | 6 => 656610037964
  | 7 => 2220653888545
  | 8 => 1788908807394
  | 9 => 1396005709922
  | 10 => 1127431931492
  | 11 => 1401773098760
  | 12 => 1169779082521
  | 13 => 1823222277408
  | _ => 0

def C094_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 79233007699242435698543951872
  | 1 => 81367637241826115932883431522561
  | 2 => 81447790218406551602794917462017
  | 3 => 40724207633065295938106056508420
  | 4 => 40881731866842313167313674698755
  | 5 => 4840499577162072028413955
  | 6 => 20362879347168369293582546437122
  | 7 => 81288405447774988385921286603522
  | 8 => 316912650112469921677220840193
  | 9 => 238922432304518063834364117506
  | 10 => 40644359291605714258657445872387
  | 11 => 81130570505858482782818112045059
  | 12 => 40645285328783250266863922446852
  | 13 => 61006306533355183580651431395585
  | _ => 0

def C094_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 79542497449948501255213220865
  | 1 => 79232998217831874218499768833
  | 2 => 40644980660569010878641281892864
  | 3 => 40644975834328768296228745248769
  | 4 => 40644980670013671789002754228228
  | 5 => 40644667562985508015526912262148
  | 6 => 81209795036946563528869948948737
  | 7 => 20599324690486871102447679569924
  | 8 => 40882662739760094028609890550275
  | 9 => 40882046187536894728878508082178
  | 10 => 81446864176525022665671392296962
  | 11 => 80469729331297073624292459522
  | 12 => 20521334467974926602694652068098
  | 13 => 318153017392788109140693352963
  | _ => 0

def C094_digit (i j : Fin 14) : ℕ := packedDigit 3 (C094_lowColumnCode j) i.val

private theorem C094_bound_00 : ∀ j : Fin 14, C094_digit 0 j < 5 := by decide +kernel

private theorem C094_bound_01 : ∀ j : Fin 14, C094_digit 1 j < 5 := by decide +kernel

private theorem C094_bound_02 : ∀ j : Fin 14, C094_digit 2 j < 5 := by decide +kernel

private theorem C094_bound_03 : ∀ j : Fin 14, C094_digit 3 j < 5 := by decide +kernel

private theorem C094_bound_04 : ∀ j : Fin 14, C094_digit 4 j < 5 := by decide +kernel

private theorem C094_bound_05 : ∀ j : Fin 14, C094_digit 5 j < 5 := by decide +kernel

private theorem C094_bound_06 : ∀ j : Fin 14, C094_digit 6 j < 5 := by decide +kernel

private theorem C094_bound_07 : ∀ j : Fin 14, C094_digit 7 j < 5 := by decide +kernel

private theorem C094_bound_08 : ∀ j : Fin 14, C094_digit 8 j < 5 := by decide +kernel

private theorem C094_bound_09 : ∀ j : Fin 14, C094_digit 9 j < 5 := by decide +kernel

private theorem C094_bound_10 : ∀ j : Fin 14, C094_digit 10 j < 5 := by decide +kernel

private theorem C094_bound_11 : ∀ j : Fin 14, C094_digit 11 j < 5 := by decide +kernel

private theorem C094_bound_12 : ∀ j : Fin 14, C094_digit 12 j < 5 := by decide +kernel

private theorem C094_bound_13 : ∀ j : Fin 14, C094_digit 13 j < 5 := by decide +kernel

theorem C094_bound : ∀ i j : Fin 14, C094_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C094_bound_00 j
  · exact C094_bound_01 j
  · exact C094_bound_02 j
  · exact C094_bound_03 j
  · exact C094_bound_04 j
  · exact C094_bound_05 j
  · exact C094_bound_06 j
  · exact C094_bound_07 j
  · exact C094_bound_08 j
  · exact C094_bound_09 j
  · exact C094_bound_10 j
  · exact C094_bound_11 j
  · exact C094_bound_12 j
  · exact C094_bound_13 j

private theorem C094_row_00 : pack 256 (C094_digit 0)=C094_rowCode 0 := by decide +kernel

private theorem C094_row_01 : pack 256 (C094_digit 1)=C094_rowCode 1 := by decide +kernel

private theorem C094_row_02 : pack 256 (C094_digit 2)=C094_rowCode 2 := by decide +kernel

private theorem C094_row_03 : pack 256 (C094_digit 3)=C094_rowCode 3 := by decide +kernel

private theorem C094_row_04 : pack 256 (C094_digit 4)=C094_rowCode 4 := by decide +kernel

private theorem C094_row_05 : pack 256 (C094_digit 5)=C094_rowCode 5 := by decide +kernel

private theorem C094_row_06 : pack 256 (C094_digit 6)=C094_rowCode 6 := by decide +kernel

private theorem C094_row_07 : pack 256 (C094_digit 7)=C094_rowCode 7 := by decide +kernel

private theorem C094_row_08 : pack 256 (C094_digit 8)=C094_rowCode 8 := by decide +kernel

private theorem C094_row_09 : pack 256 (C094_digit 9)=C094_rowCode 9 := by decide +kernel

private theorem C094_row_10 : pack 256 (C094_digit 10)=C094_rowCode 10 := by decide +kernel

private theorem C094_row_11 : pack 256 (C094_digit 11)=C094_rowCode 11 := by decide +kernel

private theorem C094_row_12 : pack 256 (C094_digit 12)=C094_rowCode 12 := by decide +kernel

private theorem C094_row_13 : pack 256 (C094_digit 13)=C094_rowCode 13 := by decide +kernel

theorem C094_row_binding : ∀ i : Fin 14, pack 256 (C094_digit i)=C094_rowCode i := by
  intro i
  fin_cases i
  · exact C094_row_00
  · exact C094_row_01
  · exact C094_row_02
  · exact C094_row_03
  · exact C094_row_04
  · exact C094_row_05
  · exact C094_row_06
  · exact C094_row_07
  · exact C094_row_08
  · exact C094_row_09
  · exact C094_row_10
  · exact C094_row_11
  · exact C094_row_12
  · exact C094_row_13

private theorem C094_column_00 : reversePack 256 (fun j : Fin 14 => C094_digit j 0)=C094_columnCode 0 := by decide +kernel

private theorem C094_column_01 : reversePack 256 (fun j : Fin 14 => C094_digit j 1)=C094_columnCode 1 := by decide +kernel

private theorem C094_column_02 : reversePack 256 (fun j : Fin 14 => C094_digit j 2)=C094_columnCode 2 := by decide +kernel

private theorem C094_column_03 : reversePack 256 (fun j : Fin 14 => C094_digit j 3)=C094_columnCode 3 := by decide +kernel

private theorem C094_column_04 : reversePack 256 (fun j : Fin 14 => C094_digit j 4)=C094_columnCode 4 := by decide +kernel

private theorem C094_column_05 : reversePack 256 (fun j : Fin 14 => C094_digit j 5)=C094_columnCode 5 := by decide +kernel

private theorem C094_column_06 : reversePack 256 (fun j : Fin 14 => C094_digit j 6)=C094_columnCode 6 := by decide +kernel

private theorem C094_column_07 : reversePack 256 (fun j : Fin 14 => C094_digit j 7)=C094_columnCode 7 := by decide +kernel

private theorem C094_column_08 : reversePack 256 (fun j : Fin 14 => C094_digit j 8)=C094_columnCode 8 := by decide +kernel

private theorem C094_column_09 : reversePack 256 (fun j : Fin 14 => C094_digit j 9)=C094_columnCode 9 := by decide +kernel

private theorem C094_column_10 : reversePack 256 (fun j : Fin 14 => C094_digit j 10)=C094_columnCode 10 := by decide +kernel

private theorem C094_column_11 : reversePack 256 (fun j : Fin 14 => C094_digit j 11)=C094_columnCode 11 := by decide +kernel

private theorem C094_column_12 : reversePack 256 (fun j : Fin 14 => C094_digit j 12)=C094_columnCode 12 := by decide +kernel

private theorem C094_column_13 : reversePack 256 (fun j : Fin 14 => C094_digit j 13)=C094_columnCode 13 := by decide +kernel

theorem C094_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C094_digit j i)=C094_columnCode i := by
  intro i
  fin_cases i
  · exact C094_column_00
  · exact C094_column_01
  · exact C094_column_02
  · exact C094_column_03
  · exact C094_column_04
  · exact C094_column_05
  · exact C094_column_06
  · exact C094_column_07
  · exact C094_column_08
  · exact C094_column_09
  · exact C094_column_10
  · exact C094_column_11
  · exact C094_column_12
  · exact C094_column_13

def C094_data : PackedData 14 5 256 where
  raw := C094_digit
  digit_lt := C094_bound
  rowCode := C094_rowCode
  columnCode := C094_columnCode
  row_binding := C094_row_binding
  column_binding := C094_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches10

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches11
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C095_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 860673278108
  | 1 => 1817367872768
  | 2 => 1718008459491
  | 3 => 1652488679424
  | 4 => 645319627456
  | 5 => 138513231872
  | 6 => 767863882786
  | 7 => 551903313920
  | 8 => 16777216
  | 9 => 134217728
  | 10 => 138800005268
  | 11 => 140661243904
  | 12 => 2476082991360
  | 13 => 549755813888
  | _ => 0

def C095_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 4835703279021466652442628
  | 1 => 2417851640355158256517123
  | 2 => 316915067908696579645410313218
  | 3 => 562954248389120
  | 4 => 80466102553837951547475165184
  | 5 => 562949953487360
  | 6 => 238922427582078395267439264768
  | 7 => 1208925820177579128259585
  | 8 => 158457533972795033889972224772
  | 9 => 2422574005993602971337732
  | 10 => 159385988983957285739299865601
  | 11 => 281487861613316
  | 12 => 317534037928340116398223196676
  | 13 => 20599322253708800113394787222273
  | _ => 0

def C095_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81367941872169117684597306688513
  | 1 => 1240357928107457272508252675
  | 2 => 61165069930227223529342290100483
  | 3 => 14167099448608985972739
  | 4 => 929668677866305487125020929
  | 5 => 14167243563797028274688
  | 6 => 40881734275248931478628745675521
  | 7 => 18889465931478614409217
  | 8 => 1099511627776
  | 9 => 4294967296
  | 10 => 81288713709654853343696637657600
  | 11 => 18889754161854782898688
  | 12 => 1237944761868038125714932740
  | 13 => 1
  | _ => 0

def C095_digit (i j : Fin 14) : ℕ := packedDigit 3 (C095_lowColumnCode j) i.val

private theorem C095_bound_00 : ∀ j : Fin 14, C095_digit 0 j < 5 := by decide +kernel

private theorem C095_bound_01 : ∀ j : Fin 14, C095_digit 1 j < 5 := by decide +kernel

private theorem C095_bound_02 : ∀ j : Fin 14, C095_digit 2 j < 5 := by decide +kernel

private theorem C095_bound_03 : ∀ j : Fin 14, C095_digit 3 j < 5 := by decide +kernel

private theorem C095_bound_04 : ∀ j : Fin 14, C095_digit 4 j < 5 := by decide +kernel

private theorem C095_bound_05 : ∀ j : Fin 14, C095_digit 5 j < 5 := by decide +kernel

private theorem C095_bound_06 : ∀ j : Fin 14, C095_digit 6 j < 5 := by decide +kernel

private theorem C095_bound_07 : ∀ j : Fin 14, C095_digit 7 j < 5 := by decide +kernel

private theorem C095_bound_08 : ∀ j : Fin 14, C095_digit 8 j < 5 := by decide +kernel

private theorem C095_bound_09 : ∀ j : Fin 14, C095_digit 9 j < 5 := by decide +kernel

private theorem C095_bound_10 : ∀ j : Fin 14, C095_digit 10 j < 5 := by decide +kernel

private theorem C095_bound_11 : ∀ j : Fin 14, C095_digit 11 j < 5 := by decide +kernel

private theorem C095_bound_12 : ∀ j : Fin 14, C095_digit 12 j < 5 := by decide +kernel

private theorem C095_bound_13 : ∀ j : Fin 14, C095_digit 13 j < 5 := by decide +kernel

theorem C095_bound : ∀ i j : Fin 14, C095_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C095_bound_00 j
  · exact C095_bound_01 j
  · exact C095_bound_02 j
  · exact C095_bound_03 j
  · exact C095_bound_04 j
  · exact C095_bound_05 j
  · exact C095_bound_06 j
  · exact C095_bound_07 j
  · exact C095_bound_08 j
  · exact C095_bound_09 j
  · exact C095_bound_10 j
  · exact C095_bound_11 j
  · exact C095_bound_12 j
  · exact C095_bound_13 j

private theorem C095_row_00 : pack 256 (C095_digit 0)=C095_rowCode 0 := by decide +kernel

private theorem C095_row_01 : pack 256 (C095_digit 1)=C095_rowCode 1 := by decide +kernel

private theorem C095_row_02 : pack 256 (C095_digit 2)=C095_rowCode 2 := by decide +kernel

private theorem C095_row_03 : pack 256 (C095_digit 3)=C095_rowCode 3 := by decide +kernel

private theorem C095_row_04 : pack 256 (C095_digit 4)=C095_rowCode 4 := by decide +kernel

private theorem C095_row_05 : pack 256 (C095_digit 5)=C095_rowCode 5 := by decide +kernel

private theorem C095_row_06 : pack 256 (C095_digit 6)=C095_rowCode 6 := by decide +kernel

private theorem C095_row_07 : pack 256 (C095_digit 7)=C095_rowCode 7 := by decide +kernel

private theorem C095_row_08 : pack 256 (C095_digit 8)=C095_rowCode 8 := by decide +kernel

private theorem C095_row_09 : pack 256 (C095_digit 9)=C095_rowCode 9 := by decide +kernel

private theorem C095_row_10 : pack 256 (C095_digit 10)=C095_rowCode 10 := by decide +kernel

private theorem C095_row_11 : pack 256 (C095_digit 11)=C095_rowCode 11 := by decide +kernel

private theorem C095_row_12 : pack 256 (C095_digit 12)=C095_rowCode 12 := by decide +kernel

private theorem C095_row_13 : pack 256 (C095_digit 13)=C095_rowCode 13 := by decide +kernel

theorem C095_row_binding : ∀ i : Fin 14, pack 256 (C095_digit i)=C095_rowCode i := by
  intro i
  fin_cases i
  · exact C095_row_00
  · exact C095_row_01
  · exact C095_row_02
  · exact C095_row_03
  · exact C095_row_04
  · exact C095_row_05
  · exact C095_row_06
  · exact C095_row_07
  · exact C095_row_08
  · exact C095_row_09
  · exact C095_row_10
  · exact C095_row_11
  · exact C095_row_12
  · exact C095_row_13

private theorem C095_column_00 : reversePack 256 (fun j : Fin 14 => C095_digit j 0)=C095_columnCode 0 := by decide +kernel

private theorem C095_column_01 : reversePack 256 (fun j : Fin 14 => C095_digit j 1)=C095_columnCode 1 := by decide +kernel

private theorem C095_column_02 : reversePack 256 (fun j : Fin 14 => C095_digit j 2)=C095_columnCode 2 := by decide +kernel

private theorem C095_column_03 : reversePack 256 (fun j : Fin 14 => C095_digit j 3)=C095_columnCode 3 := by decide +kernel

private theorem C095_column_04 : reversePack 256 (fun j : Fin 14 => C095_digit j 4)=C095_columnCode 4 := by decide +kernel

private theorem C095_column_05 : reversePack 256 (fun j : Fin 14 => C095_digit j 5)=C095_columnCode 5 := by decide +kernel

private theorem C095_column_06 : reversePack 256 (fun j : Fin 14 => C095_digit j 6)=C095_columnCode 6 := by decide +kernel

private theorem C095_column_07 : reversePack 256 (fun j : Fin 14 => C095_digit j 7)=C095_columnCode 7 := by decide +kernel

private theorem C095_column_08 : reversePack 256 (fun j : Fin 14 => C095_digit j 8)=C095_columnCode 8 := by decide +kernel

private theorem C095_column_09 : reversePack 256 (fun j : Fin 14 => C095_digit j 9)=C095_columnCode 9 := by decide +kernel

private theorem C095_column_10 : reversePack 256 (fun j : Fin 14 => C095_digit j 10)=C095_columnCode 10 := by decide +kernel

private theorem C095_column_11 : reversePack 256 (fun j : Fin 14 => C095_digit j 11)=C095_columnCode 11 := by decide +kernel

private theorem C095_column_12 : reversePack 256 (fun j : Fin 14 => C095_digit j 12)=C095_columnCode 12 := by decide +kernel

private theorem C095_column_13 : reversePack 256 (fun j : Fin 14 => C095_digit j 13)=C095_columnCode 13 := by decide +kernel

theorem C095_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C095_digit j i)=C095_columnCode i := by
  intro i
  fin_cases i
  · exact C095_column_00
  · exact C095_column_01
  · exact C095_column_02
  · exact C095_column_03
  · exact C095_column_04
  · exact C095_column_05
  · exact C095_column_06
  · exact C095_column_07
  · exact C095_column_08
  · exact C095_column_09
  · exact C095_column_10
  · exact C095_column_11
  · exact C095_column_12
  · exact C095_column_13

def C095_data : PackedData 14 5 256 where
  raw := C095_digit
  digit_lt := C095_bound
  rowCode := C095_rowCode
  columnCode := C095_columnCode
  row_binding := C095_row_binding
  column_binding := C095_column_binding

def C096_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1104346710801
  | 1 => 1271444620993
  | 2 => 1855434539296
  | 3 => 860259104266
  | 4 => 558370002124
  | 5 => 1937567253763
  | 6 => 2351802064
  | 7 => 224987203683
  | 8 => 16777216
  | 9 => 134217728
  | 10 => 159321467025
  | 11 => 561603515472
  | 12 => 833511760913
  | 13 => 549755813888
  | _ => 0

def C096_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 79229371440300128320580747521
  | 1 => 159077712900099387913304014850
  | 2 => 311902861533480756973929220
  | 3 => 159080130751738900849981653761
  | 4 => 158768227890278042844612789248
  | 5 => 929663955284498675505562115
  | 6 => 238616569349860851504583344132
  | 7 => 79540065375869308596606205953
  | 8 => 79847132552499012897031061504
  | 9 => 158459956528642518193448943876
  | 10 => 933290732815118664927805444
  | 11 => 79540065375869028212567704576
  | 12 => 316915067908912756812752814592
  | 13 => 20361947251175756109912366842370
  | _ => 0

def C096_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20442105077700932838127917072386
  | 1 => 20283341704384952722671244935682
  | 2 => 318150608985881845621600551683
  | 3 => 40644051010762452556088435016705
  | 4 => 81209797454798491832912149807105
  | 5 => 60848469168919722857687087645699
  | 6 => 159388416335741210900670971904
  | 7 => 61164455800614779037634183430912
  | 8 => 1099511627776
  | 9 => 4294967296
  | 10 => 20441489743866516693346506899968
  | 11 => 158768232667912421061100109825
  | 12 => 20440868355976787749497171149825
  | 13 => 1
  | _ => 0

def C096_digit (i j : Fin 14) : ℕ := packedDigit 3 (C096_lowColumnCode j) i.val

private theorem C096_bound_00 : ∀ j : Fin 14, C096_digit 0 j < 5 := by decide +kernel

private theorem C096_bound_01 : ∀ j : Fin 14, C096_digit 1 j < 5 := by decide +kernel

private theorem C096_bound_02 : ∀ j : Fin 14, C096_digit 2 j < 5 := by decide +kernel

private theorem C096_bound_03 : ∀ j : Fin 14, C096_digit 3 j < 5 := by decide +kernel

private theorem C096_bound_04 : ∀ j : Fin 14, C096_digit 4 j < 5 := by decide +kernel

private theorem C096_bound_05 : ∀ j : Fin 14, C096_digit 5 j < 5 := by decide +kernel

private theorem C096_bound_06 : ∀ j : Fin 14, C096_digit 6 j < 5 := by decide +kernel

private theorem C096_bound_07 : ∀ j : Fin 14, C096_digit 7 j < 5 := by decide +kernel

private theorem C096_bound_08 : ∀ j : Fin 14, C096_digit 8 j < 5 := by decide +kernel

private theorem C096_bound_09 : ∀ j : Fin 14, C096_digit 9 j < 5 := by decide +kernel

private theorem C096_bound_10 : ∀ j : Fin 14, C096_digit 10 j < 5 := by decide +kernel

private theorem C096_bound_11 : ∀ j : Fin 14, C096_digit 11 j < 5 := by decide +kernel

private theorem C096_bound_12 : ∀ j : Fin 14, C096_digit 12 j < 5 := by decide +kernel

private theorem C096_bound_13 : ∀ j : Fin 14, C096_digit 13 j < 5 := by decide +kernel

theorem C096_bound : ∀ i j : Fin 14, C096_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C096_bound_00 j
  · exact C096_bound_01 j
  · exact C096_bound_02 j
  · exact C096_bound_03 j
  · exact C096_bound_04 j
  · exact C096_bound_05 j
  · exact C096_bound_06 j
  · exact C096_bound_07 j
  · exact C096_bound_08 j
  · exact C096_bound_09 j
  · exact C096_bound_10 j
  · exact C096_bound_11 j
  · exact C096_bound_12 j
  · exact C096_bound_13 j

private theorem C096_row_00 : pack 256 (C096_digit 0)=C096_rowCode 0 := by decide +kernel

private theorem C096_row_01 : pack 256 (C096_digit 1)=C096_rowCode 1 := by decide +kernel

private theorem C096_row_02 : pack 256 (C096_digit 2)=C096_rowCode 2 := by decide +kernel

private theorem C096_row_03 : pack 256 (C096_digit 3)=C096_rowCode 3 := by decide +kernel

private theorem C096_row_04 : pack 256 (C096_digit 4)=C096_rowCode 4 := by decide +kernel

private theorem C096_row_05 : pack 256 (C096_digit 5)=C096_rowCode 5 := by decide +kernel

private theorem C096_row_06 : pack 256 (C096_digit 6)=C096_rowCode 6 := by decide +kernel

private theorem C096_row_07 : pack 256 (C096_digit 7)=C096_rowCode 7 := by decide +kernel

private theorem C096_row_08 : pack 256 (C096_digit 8)=C096_rowCode 8 := by decide +kernel

private theorem C096_row_09 : pack 256 (C096_digit 9)=C096_rowCode 9 := by decide +kernel

private theorem C096_row_10 : pack 256 (C096_digit 10)=C096_rowCode 10 := by decide +kernel

private theorem C096_row_11 : pack 256 (C096_digit 11)=C096_rowCode 11 := by decide +kernel

private theorem C096_row_12 : pack 256 (C096_digit 12)=C096_rowCode 12 := by decide +kernel

private theorem C096_row_13 : pack 256 (C096_digit 13)=C096_rowCode 13 := by decide +kernel

theorem C096_row_binding : ∀ i : Fin 14, pack 256 (C096_digit i)=C096_rowCode i := by
  intro i
  fin_cases i
  · exact C096_row_00
  · exact C096_row_01
  · exact C096_row_02
  · exact C096_row_03
  · exact C096_row_04
  · exact C096_row_05
  · exact C096_row_06
  · exact C096_row_07
  · exact C096_row_08
  · exact C096_row_09
  · exact C096_row_10
  · exact C096_row_11
  · exact C096_row_12
  · exact C096_row_13

private theorem C096_column_00 : reversePack 256 (fun j : Fin 14 => C096_digit j 0)=C096_columnCode 0 := by decide +kernel

private theorem C096_column_01 : reversePack 256 (fun j : Fin 14 => C096_digit j 1)=C096_columnCode 1 := by decide +kernel

private theorem C096_column_02 : reversePack 256 (fun j : Fin 14 => C096_digit j 2)=C096_columnCode 2 := by decide +kernel

private theorem C096_column_03 : reversePack 256 (fun j : Fin 14 => C096_digit j 3)=C096_columnCode 3 := by decide +kernel

private theorem C096_column_04 : reversePack 256 (fun j : Fin 14 => C096_digit j 4)=C096_columnCode 4 := by decide +kernel

private theorem C096_column_05 : reversePack 256 (fun j : Fin 14 => C096_digit j 5)=C096_columnCode 5 := by decide +kernel

private theorem C096_column_06 : reversePack 256 (fun j : Fin 14 => C096_digit j 6)=C096_columnCode 6 := by decide +kernel

private theorem C096_column_07 : reversePack 256 (fun j : Fin 14 => C096_digit j 7)=C096_columnCode 7 := by decide +kernel

private theorem C096_column_08 : reversePack 256 (fun j : Fin 14 => C096_digit j 8)=C096_columnCode 8 := by decide +kernel

private theorem C096_column_09 : reversePack 256 (fun j : Fin 14 => C096_digit j 9)=C096_columnCode 9 := by decide +kernel

private theorem C096_column_10 : reversePack 256 (fun j : Fin 14 => C096_digit j 10)=C096_columnCode 10 := by decide +kernel

private theorem C096_column_11 : reversePack 256 (fun j : Fin 14 => C096_digit j 11)=C096_columnCode 11 := by decide +kernel

private theorem C096_column_12 : reversePack 256 (fun j : Fin 14 => C096_digit j 12)=C096_columnCode 12 := by decide +kernel

private theorem C096_column_13 : reversePack 256 (fun j : Fin 14 => C096_digit j 13)=C096_columnCode 13 := by decide +kernel

theorem C096_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C096_digit j i)=C096_columnCode i := by
  intro i
  fin_cases i
  · exact C096_column_00
  · exact C096_column_01
  · exact C096_column_02
  · exact C096_column_03
  · exact C096_column_04
  · exact C096_column_05
  · exact C096_column_06
  · exact C096_column_07
  · exact C096_column_08
  · exact C096_column_09
  · exact C096_column_10
  · exact C096_column_11
  · exact C096_column_12
  · exact C096_column_13

def C096_data : PackedData 14 5 256 where
  raw := C096_digit
  digit_lt := C096_bound
  rowCode := C096_rowCode
  columnCode := C096_columnCode
  row_binding := C096_row_binding
  column_binding := C096_column_binding

def C098_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 208734529313
  | 1 => 1273509066777
  | 2 => 284877193376
  | 3 => 621764151384
  | 4 => 862385227844
  | 5 => 4872029906
  | 6 => 1383182893576
  | 7 => 157211735697
  | 8 => 16777216
  | 9 => 134217728
  | 10 => 165912621836
  | 11 => 654177473664
  | 12 => 619622760586
  | 13 => 549755813888
  | _ => 0

def C098_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 158461160731879193514027778305
  | 1 => 79229371440228351084845073156
  | 2 => 159080130751593942332158902276
  | 3 => 620178945678762339496625155
  | 4 => 313111787496366153589064450
  | 5 => 158459951806059578884853203968
  | 6 => 79540065375941085810867045123
  | 7 => 237685696468901142563764830212
  | 8 => 316913859001468952372723319553
  | 9 => 623810445504090183225704451
  | 10 => 79540065375869031519675810306
  | 11 => 1241566816888620842655745024
  | 12 => 79540065375870153025797751299
  | 13 => 20361947251175756669563785183744
  | _ => 0

def C098_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20600563829970422264017591468800
  | 1 => 20520098941138844496229038293506
  | 2 => 317531620113593533065697756160
  | 3 => 237998808256036935952228155649
  | 4 => 81129952754283178806014269195265
  | 5 => 40724207633065224726036527185920
  | 6 => 79229371440084238100036912130
  | 7 => 20441488539663064126735920529920
  | 8 => 1099511627776
  | 9 => 4294967296
  | 10 => 81210105740308635106896465035776
  | 11 => 621392593720459868089090305
  | 12 => 40644666339874214270189946536193
  | 13 => 1
  | _ => 0

def C098_digit (i j : Fin 14) : ℕ := packedDigit 3 (C098_lowColumnCode j) i.val

private theorem C098_bound_00 : ∀ j : Fin 14, C098_digit 0 j < 5 := by decide +kernel

private theorem C098_bound_01 : ∀ j : Fin 14, C098_digit 1 j < 5 := by decide +kernel

private theorem C098_bound_02 : ∀ j : Fin 14, C098_digit 2 j < 5 := by decide +kernel

private theorem C098_bound_03 : ∀ j : Fin 14, C098_digit 3 j < 5 := by decide +kernel

private theorem C098_bound_04 : ∀ j : Fin 14, C098_digit 4 j < 5 := by decide +kernel

private theorem C098_bound_05 : ∀ j : Fin 14, C098_digit 5 j < 5 := by decide +kernel

private theorem C098_bound_06 : ∀ j : Fin 14, C098_digit 6 j < 5 := by decide +kernel

private theorem C098_bound_07 : ∀ j : Fin 14, C098_digit 7 j < 5 := by decide +kernel

private theorem C098_bound_08 : ∀ j : Fin 14, C098_digit 8 j < 5 := by decide +kernel

private theorem C098_bound_09 : ∀ j : Fin 14, C098_digit 9 j < 5 := by decide +kernel

private theorem C098_bound_10 : ∀ j : Fin 14, C098_digit 10 j < 5 := by decide +kernel

private theorem C098_bound_11 : ∀ j : Fin 14, C098_digit 11 j < 5 := by decide +kernel

private theorem C098_bound_12 : ∀ j : Fin 14, C098_digit 12 j < 5 := by decide +kernel

private theorem C098_bound_13 : ∀ j : Fin 14, C098_digit 13 j < 5 := by decide +kernel

theorem C098_bound : ∀ i j : Fin 14, C098_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C098_bound_00 j
  · exact C098_bound_01 j
  · exact C098_bound_02 j
  · exact C098_bound_03 j
  · exact C098_bound_04 j
  · exact C098_bound_05 j
  · exact C098_bound_06 j
  · exact C098_bound_07 j
  · exact C098_bound_08 j
  · exact C098_bound_09 j
  · exact C098_bound_10 j
  · exact C098_bound_11 j
  · exact C098_bound_12 j
  · exact C098_bound_13 j

private theorem C098_row_00 : pack 256 (C098_digit 0)=C098_rowCode 0 := by decide +kernel

private theorem C098_row_01 : pack 256 (C098_digit 1)=C098_rowCode 1 := by decide +kernel

private theorem C098_row_02 : pack 256 (C098_digit 2)=C098_rowCode 2 := by decide +kernel

private theorem C098_row_03 : pack 256 (C098_digit 3)=C098_rowCode 3 := by decide +kernel

private theorem C098_row_04 : pack 256 (C098_digit 4)=C098_rowCode 4 := by decide +kernel

private theorem C098_row_05 : pack 256 (C098_digit 5)=C098_rowCode 5 := by decide +kernel

private theorem C098_row_06 : pack 256 (C098_digit 6)=C098_rowCode 6 := by decide +kernel

private theorem C098_row_07 : pack 256 (C098_digit 7)=C098_rowCode 7 := by decide +kernel

private theorem C098_row_08 : pack 256 (C098_digit 8)=C098_rowCode 8 := by decide +kernel

private theorem C098_row_09 : pack 256 (C098_digit 9)=C098_rowCode 9 := by decide +kernel

private theorem C098_row_10 : pack 256 (C098_digit 10)=C098_rowCode 10 := by decide +kernel

private theorem C098_row_11 : pack 256 (C098_digit 11)=C098_rowCode 11 := by decide +kernel

private theorem C098_row_12 : pack 256 (C098_digit 12)=C098_rowCode 12 := by decide +kernel

private theorem C098_row_13 : pack 256 (C098_digit 13)=C098_rowCode 13 := by decide +kernel

theorem C098_row_binding : ∀ i : Fin 14, pack 256 (C098_digit i)=C098_rowCode i := by
  intro i
  fin_cases i
  · exact C098_row_00
  · exact C098_row_01
  · exact C098_row_02
  · exact C098_row_03
  · exact C098_row_04
  · exact C098_row_05
  · exact C098_row_06
  · exact C098_row_07
  · exact C098_row_08
  · exact C098_row_09
  · exact C098_row_10
  · exact C098_row_11
  · exact C098_row_12
  · exact C098_row_13

private theorem C098_column_00 : reversePack 256 (fun j : Fin 14 => C098_digit j 0)=C098_columnCode 0 := by decide +kernel

private theorem C098_column_01 : reversePack 256 (fun j : Fin 14 => C098_digit j 1)=C098_columnCode 1 := by decide +kernel

private theorem C098_column_02 : reversePack 256 (fun j : Fin 14 => C098_digit j 2)=C098_columnCode 2 := by decide +kernel

private theorem C098_column_03 : reversePack 256 (fun j : Fin 14 => C098_digit j 3)=C098_columnCode 3 := by decide +kernel

private theorem C098_column_04 : reversePack 256 (fun j : Fin 14 => C098_digit j 4)=C098_columnCode 4 := by decide +kernel

private theorem C098_column_05 : reversePack 256 (fun j : Fin 14 => C098_digit j 5)=C098_columnCode 5 := by decide +kernel

private theorem C098_column_06 : reversePack 256 (fun j : Fin 14 => C098_digit j 6)=C098_columnCode 6 := by decide +kernel

private theorem C098_column_07 : reversePack 256 (fun j : Fin 14 => C098_digit j 7)=C098_columnCode 7 := by decide +kernel

private theorem C098_column_08 : reversePack 256 (fun j : Fin 14 => C098_digit j 8)=C098_columnCode 8 := by decide +kernel

private theorem C098_column_09 : reversePack 256 (fun j : Fin 14 => C098_digit j 9)=C098_columnCode 9 := by decide +kernel

private theorem C098_column_10 : reversePack 256 (fun j : Fin 14 => C098_digit j 10)=C098_columnCode 10 := by decide +kernel

private theorem C098_column_11 : reversePack 256 (fun j : Fin 14 => C098_digit j 11)=C098_columnCode 11 := by decide +kernel

private theorem C098_column_12 : reversePack 256 (fun j : Fin 14 => C098_digit j 12)=C098_columnCode 12 := by decide +kernel

private theorem C098_column_13 : reversePack 256 (fun j : Fin 14 => C098_digit j 13)=C098_columnCode 13 := by decide +kernel

theorem C098_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C098_digit j i)=C098_columnCode i := by
  intro i
  fin_cases i
  · exact C098_column_00
  · exact C098_column_01
  · exact C098_column_02
  · exact C098_column_03
  · exact C098_column_04
  · exact C098_column_05
  · exact C098_column_06
  · exact C098_column_07
  · exact C098_column_08
  · exact C098_column_09
  · exact C098_column_10
  · exact C098_column_11
  · exact C098_column_12
  · exact C098_column_13

def C098_data : PackedData 14 5 256 where
  raw := C098_digit
  digit_lt := C098_bound
  rowCode := C098_rowCode
  columnCode := C098_columnCode
  row_binding := C098_row_binding
  column_binding := C098_column_binding

def C101_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2503035887684
  | 1 => 1391988885529
  | 2 => 1110283141656
  | 3 => 1342454501459
  | 4 => 623173322444
  | 5 => 163482538264
  | 6 => 69131413196
  | 7 => 73089955905
  | 8 => 1264868657188
  | 9 => 95062078539
  | 10 => 17255993874
  | 11 => 1137114653986
  | 12 => 2491518325384
  | 13 => 640391594532
  | _ => 0

def C101_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81130259816718923223599752937732
  | 1 => 81210106939808024386858121364224
  | 2 => 159694269790253444761548488705
  | 3 => 20362257954630206083155514950656
  | 4 => 81209486770233724523606884746242
  | 5 => 79541274301545374290504843521
  | 6 => 81447791427332371219614491869188
  | 7 => 40565443017748917837893445091332
  | 8 => 40723589862489990522782456348928
  | 9 => 61084913317387271062737838408449
  | 10 => 81130566869673327449535963856899
  | 11 => 40724515904445233816743505363459
  | 12 => 20599322258468060086610874598404
  | 13 => 20599941223765263952610624406020
  | _ => 0

def C101_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81129947909079972106951133955076
  | 1 => 20520098945805654571909269029890
  | 2 => 237685715358222676275520143362
  | 3 => 61005994625789587934764618482434
  | 4 => 81209798677891193877856656556289
  | 5 => 238922432360073901481000108544
  | 6 => 81209798668428159409131572166912
  | 7 => 20282723938531870806439630995712
  | 8 => 81446555900367233677462027305474
  | 9 => 60926768890497907973656525603072
  | 10 => 40723276746035541098287568388096
  | 11 => 40882972224714791312040594243586
  | 12 => 79848346200828101891582985220
  | 13 => 81446552292479313387809017037057
  | _ => 0

def C101_digit (i j : Fin 14) : ℕ := packedDigit 3 (C101_lowColumnCode j) i.val

private theorem C101_bound_00 : ∀ j : Fin 14, C101_digit 0 j < 5 := by decide +kernel

private theorem C101_bound_01 : ∀ j : Fin 14, C101_digit 1 j < 5 := by decide +kernel

private theorem C101_bound_02 : ∀ j : Fin 14, C101_digit 2 j < 5 := by decide +kernel

private theorem C101_bound_03 : ∀ j : Fin 14, C101_digit 3 j < 5 := by decide +kernel

private theorem C101_bound_04 : ∀ j : Fin 14, C101_digit 4 j < 5 := by decide +kernel

private theorem C101_bound_05 : ∀ j : Fin 14, C101_digit 5 j < 5 := by decide +kernel

private theorem C101_bound_06 : ∀ j : Fin 14, C101_digit 6 j < 5 := by decide +kernel

private theorem C101_bound_07 : ∀ j : Fin 14, C101_digit 7 j < 5 := by decide +kernel

private theorem C101_bound_08 : ∀ j : Fin 14, C101_digit 8 j < 5 := by decide +kernel

private theorem C101_bound_09 : ∀ j : Fin 14, C101_digit 9 j < 5 := by decide +kernel

private theorem C101_bound_10 : ∀ j : Fin 14, C101_digit 10 j < 5 := by decide +kernel

private theorem C101_bound_11 : ∀ j : Fin 14, C101_digit 11 j < 5 := by decide +kernel

private theorem C101_bound_12 : ∀ j : Fin 14, C101_digit 12 j < 5 := by decide +kernel

private theorem C101_bound_13 : ∀ j : Fin 14, C101_digit 13 j < 5 := by decide +kernel

theorem C101_bound : ∀ i j : Fin 14, C101_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C101_bound_00 j
  · exact C101_bound_01 j
  · exact C101_bound_02 j
  · exact C101_bound_03 j
  · exact C101_bound_04 j
  · exact C101_bound_05 j
  · exact C101_bound_06 j
  · exact C101_bound_07 j
  · exact C101_bound_08 j
  · exact C101_bound_09 j
  · exact C101_bound_10 j
  · exact C101_bound_11 j
  · exact C101_bound_12 j
  · exact C101_bound_13 j

private theorem C101_row_00 : pack 256 (C101_digit 0)=C101_rowCode 0 := by decide +kernel

private theorem C101_row_01 : pack 256 (C101_digit 1)=C101_rowCode 1 := by decide +kernel

private theorem C101_row_02 : pack 256 (C101_digit 2)=C101_rowCode 2 := by decide +kernel

private theorem C101_row_03 : pack 256 (C101_digit 3)=C101_rowCode 3 := by decide +kernel

private theorem C101_row_04 : pack 256 (C101_digit 4)=C101_rowCode 4 := by decide +kernel

private theorem C101_row_05 : pack 256 (C101_digit 5)=C101_rowCode 5 := by decide +kernel

private theorem C101_row_06 : pack 256 (C101_digit 6)=C101_rowCode 6 := by decide +kernel

private theorem C101_row_07 : pack 256 (C101_digit 7)=C101_rowCode 7 := by decide +kernel

private theorem C101_row_08 : pack 256 (C101_digit 8)=C101_rowCode 8 := by decide +kernel

private theorem C101_row_09 : pack 256 (C101_digit 9)=C101_rowCode 9 := by decide +kernel

private theorem C101_row_10 : pack 256 (C101_digit 10)=C101_rowCode 10 := by decide +kernel

private theorem C101_row_11 : pack 256 (C101_digit 11)=C101_rowCode 11 := by decide +kernel

private theorem C101_row_12 : pack 256 (C101_digit 12)=C101_rowCode 12 := by decide +kernel

private theorem C101_row_13 : pack 256 (C101_digit 13)=C101_rowCode 13 := by decide +kernel

theorem C101_row_binding : ∀ i : Fin 14, pack 256 (C101_digit i)=C101_rowCode i := by
  intro i
  fin_cases i
  · exact C101_row_00
  · exact C101_row_01
  · exact C101_row_02
  · exact C101_row_03
  · exact C101_row_04
  · exact C101_row_05
  · exact C101_row_06
  · exact C101_row_07
  · exact C101_row_08
  · exact C101_row_09
  · exact C101_row_10
  · exact C101_row_11
  · exact C101_row_12
  · exact C101_row_13

private theorem C101_column_00 : reversePack 256 (fun j : Fin 14 => C101_digit j 0)=C101_columnCode 0 := by decide +kernel

private theorem C101_column_01 : reversePack 256 (fun j : Fin 14 => C101_digit j 1)=C101_columnCode 1 := by decide +kernel

private theorem C101_column_02 : reversePack 256 (fun j : Fin 14 => C101_digit j 2)=C101_columnCode 2 := by decide +kernel

private theorem C101_column_03 : reversePack 256 (fun j : Fin 14 => C101_digit j 3)=C101_columnCode 3 := by decide +kernel

private theorem C101_column_04 : reversePack 256 (fun j : Fin 14 => C101_digit j 4)=C101_columnCode 4 := by decide +kernel

private theorem C101_column_05 : reversePack 256 (fun j : Fin 14 => C101_digit j 5)=C101_columnCode 5 := by decide +kernel

private theorem C101_column_06 : reversePack 256 (fun j : Fin 14 => C101_digit j 6)=C101_columnCode 6 := by decide +kernel

private theorem C101_column_07 : reversePack 256 (fun j : Fin 14 => C101_digit j 7)=C101_columnCode 7 := by decide +kernel

private theorem C101_column_08 : reversePack 256 (fun j : Fin 14 => C101_digit j 8)=C101_columnCode 8 := by decide +kernel

private theorem C101_column_09 : reversePack 256 (fun j : Fin 14 => C101_digit j 9)=C101_columnCode 9 := by decide +kernel

private theorem C101_column_10 : reversePack 256 (fun j : Fin 14 => C101_digit j 10)=C101_columnCode 10 := by decide +kernel

private theorem C101_column_11 : reversePack 256 (fun j : Fin 14 => C101_digit j 11)=C101_columnCode 11 := by decide +kernel

private theorem C101_column_12 : reversePack 256 (fun j : Fin 14 => C101_digit j 12)=C101_columnCode 12 := by decide +kernel

private theorem C101_column_13 : reversePack 256 (fun j : Fin 14 => C101_digit j 13)=C101_columnCode 13 := by decide +kernel

theorem C101_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C101_digit j i)=C101_columnCode i := by
  intro i
  fin_cases i
  · exact C101_column_00
  · exact C101_column_01
  · exact C101_column_02
  · exact C101_column_03
  · exact C101_column_04
  · exact C101_column_05
  · exact C101_column_06
  · exact C101_column_07
  · exact C101_column_08
  · exact C101_column_09
  · exact C101_column_10
  · exact C101_column_11
  · exact C101_column_12
  · exact C101_column_13

def C101_data : PackedData 14 5 256 where
  raw := C101_digit
  digit_lt := C101_bound
  rowCode := C101_rowCode
  columnCode := C101_columnCode
  row_binding := C101_row_binding
  column_binding := C101_column_binding

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedCaches11

end

end
