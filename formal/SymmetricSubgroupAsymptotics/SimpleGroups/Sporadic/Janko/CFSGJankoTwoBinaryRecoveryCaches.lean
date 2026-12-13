import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.MatrixKroneckerProductReflection
import Mathlib.Tactic.FinCases
section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches00
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C003_lowColumnCode (i : Fin 14) : ℕ :=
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

def C003_rowCode (i : Fin 14) : ℕ :=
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

def C003_columnCode (i : Fin 14) : ℕ :=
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
  | 0 => 1652488799756
  | 1 => 1112396628068
  | 2 => 1128502663168
  | 3 => 1657857476107
  | 4 => 1125281693696
  | 5 => 1666447312896
  | 6 => 1649401659392
  | 7 => 1099528404992
  | 8 => 21474836480
  | 9 => 17180000256
  | 10 => 627065225216
  | 11 => 2233385091072
  | 12 => 549755813888
  | 13 => 8589934592
  | _ => 0

def C004_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 50332676
  | 1 => 16778241
  | 2 => 256
  | 3 => 4398097104899
  | 4 => 65536
  | 5 => 18889465931478631187204
  | 6 => 4294967296
  | 7 => 309485009821345068724781056
  | 8 => 72057594037927936
  | 9 => 281474976710656
  | 10 => 73786976294838404099
  | 11 => 20283648762098401874949959778560
  | 12 => 1208925819614629174706176
  | 13 => 80467311479514295417799049731
  | _ => 0

def C004_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81208870203972191853564961751043
  | 1 => 81446860549728900623453101555714
  | 2 => 4840425644941386394566658
  | 3 => 60926460600302074685543950647299
  | 4 => 72057594038124546
  | 5 => 4835703278458516698955779
  | 6 => 4294967299
  | 7 => 1099511627778
  | 8 => 67239936
  | 9 => 73786976294838337536
  | 10 => 65793
  | 11 => 281474976972804
  | 12 => 1
  | 13 => 65536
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
  | 0 => 26843660900
  | 1 => 1675038081691
  | 2 => 562641613017
  | 3 => 1666448359424
  | 4 => 575526766091
  | 5 => 21474836480
  | 6 => 1666447312896
  | 7 => 627065225216
  | 8 => 1649401659392
  | 9 => 1099528404992
  | 10 => 17180000256
  | 11 => 8589934592
  | 12 => 2233385091072
  | 13 => 549755813888
  | _ => 0

def C005_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 12884968196
  | 1 => 4295164676
  | 2 => 197121
  | 3 => 1125912791744769
  | 4 => 197636
  | 5 => 4835703278458529583923459
  | 6 => 17247175424
  | 7 => 79228162514264337593543950336
  | 8 => 4722366482869645213696
  | 9 => 18446744073709551616
  | 10 => 4398046773249
  | 11 => 317224552918590547457183122179
  | 12 => 72057594037927936
  | 13 => 20599322263208873874305159594752
  | _ => 0

def C005_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81446861777544186169560806916096
  | 1 => 61085533496351395437723414364163
  | 2 => 20521022560446583325546302734337
  | 3 => 288230376151842819
  | 4 => 60926460600302362915920102490113
  | 5 => 67239936
  | 6 => 4835703278458516698955779
  | 7 => 65793
  | 8 => 4294967299
  | 9 => 1099511627778
  | 10 => 73786976294838337536
  | 11 => 65536
  | 12 => 281474976972804
  | 13 => 1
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

def C006_rowCode (i : Fin 14) : ℕ :=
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

def C006_columnCode (i : Fin 14) : ℕ :=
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

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches00

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches01
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C007_lowColumnCode (i : Fin 14) : ℕ :=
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

def C007_rowCode (i : Fin 14) : ℕ :=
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

def C007_columnCode (i : Fin 14) : ℕ :=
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
  | 0 => 2492743156369
  | 1 => 37883556962
  | 2 => 103404605705
  | 3 => 275452530979
  | 4 => 845106518024
  | 5 => 3779604643
  | 6 => 1308405669952
  | 7 => 138800005268
  | 8 => 67108864
  | 9 => 2199560126464
  | 10 => 224987203683
  | 11 => 210791579860
  | 12 => 1867777127443
  | 13 => 549755813888
  | _ => 0

def C008_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 238926054359825470617792086529
  | 1 => 159080130751593943431720797186
  | 2 => 929663955428048697492242690
  | 3 => 158461160731807133720966595073
  | 4 => 238927263285357417825029915392
  | 5 => 158456325028529801104174744068
  | 6 => 317534037928340116398223196676
  | 7 => 79540065375796971722303012864
  | 8 => 1240357964784488963780051459
  | 9 => 317536474669589675993001492996
  | 10 => 238923636507970631540116816641
  | 11 => 79230580365903566860483560450
  | 12 => 238616569349860851504583344132
  | 13 => 20520094110083929931160712380420
  | _ => 0

def C008_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20441486107699736613887685035012
  | 1 => 40882043774425995826747846950912
  | 2 => 20362875710964553018158851817728
  | 3 => 61165379405773721050526630544384
  | 4 => 79233003013768880216814519297
  | 5 => 61164760445198955440217085968384
  | 6 => 309494528557463200715506434
  | 7 => 81288713709654853343696637657600
  | 8 => 4398046511104
  | 9 => 17179869188
  | 10 => 61164455800614779037634183430912
  | 11 => 81289023213554284738730604364544
  | 12 => 61005687568039460624911904604931
  | 13 => 1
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

def C009_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2443224593432
  | 1 => 1728746461251
  | 2 => 1720438622340
  | 3 => 655569995296
  | 4 => 833815167747
  | 5 => 20988965016
  | 6 => 206297216155
  | 7 => 304072995419
  | 8 => 16777216
  | 9 => 134217728
  | 10 => 241733539018
  | 11 => 842124796433
  | 12 => 726185018496
  | 13 => 549755813888
  | _ => 0

def C009_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 311902861677591547003273984
  | 1 => 620178945679325272270176259
  | 2 => 158459951806060141834806624512
  | 3 => 158768227890061870062499005442
  | 4 => 620178945679325289450045699
  | 5 => 311902861677595945049785089
  | 6 => 933290732886892584965768194
  | 7 => 1241566816816844715004592644
  | 8 => 317531620095435018272956875011
  | 9 => 159076508696429806307665641475
  | 10 => 316913858983093141084032860675
  | 11 => 317536455780194674013823303940
  | 12 => 159697891845561974167789699331
  | 13 => 20361947251175756106613831959300
  | _ => 0

def C009_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 237686919580123679121079534340
  | 1 => 60847543136446106584943601713411
  | 2 => 81130262220403390104420615192835
  | 3 => 316916295724054186650067271937
  | 4 => 60848467978864922996711205438465
  | 5 => 238303471803466246325696331776
  | 6 => 61085534700591598505396535296768
  | 7 => 61085224006656029326215794066432
  | 8 => 1099511627776
  | 9 => 4294967296
  | 10 => 40644978247458257495775028445952
  | 11 => 20440867147069415724466147820545
  | 12 => 621387871281923802502791681
  | 13 => 1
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
  | 0 => 1394162348744
  | 1 => 1189895255057
  | 2 => 11332045091
  | 3 => 723708557378
  | 4 => 37045290275
  | 5 => 1666587820066
  | 6 => 3360822363
  | 7 => 165912621836
  | 8 => 67108864
  | 9 => 2199560126464
  | 10 => 18524743316
  | 11 => 1745407488642
  | 12 => 27120738458
  | 13 => 549755813888
  | _ => 0

def C010_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 159080130751738900854260039936
  | 1 => 237686905394505148473175966209
  | 2 => 159077712900099106451212206083
  | 3 => 313111787352809508897554945
  | 4 => 159387197909848393925932614403
  | 5 => 237996390404470885806906671362
  | 6 => 79540065375870153025797751299
  | 7 => 317842314012413624052101612036
  | 8 => 618970093501724026325893890
  | 9 => 159696701809207729166737473795
  | 10 => 79538856450050256913073046530
  | 11 => 238615360424112452243539689986
  | 12 => 309485009965460256834191620
  | 13 => 20283338077570600393930558145026
  | _ => 0

def C010_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 80157840673758225079210214402
  | 1 => 20440868360717529202516260159746
  | 2 => 61165384255681280958750357782528
  | 3 => 40565133542183613002107863695873
  | 4 => 61165381837866534369915962654720
  | 5 => 40881731857360399042697903603715
  | 6 => 61085225206155707111444393754624
  | 7 => 81210105740308635106896465035776
  | 8 => 4398046511104
  | 9 => 17179869188
  | 10 => 81288717345914082755559435665408
  | 11 => 40565439400434422249578960191747
  | 12 => 40803122674365922932275554746368
  | 13 => 1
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

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches01

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches02
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C011_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 2375187272283
  | 1 => 277065834650
  | 2 => 827201259616
  | 3 => 2203586725568
  | 4 => 2345344845324
  | 5 => 4603281628
  | 6 => 1670797951499
  | 7 => 1101795460352
  | 8 => 131072
  | 9 => 38654705664
  | 10 => 1791305532625
  | 11 => 1651591217931
  | 12 => 1748259840736
  | 13 => 8589934592
  | _ => 0

def C011_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 929663955284498675505562115
  | 1 => 317224552918518209479056818947
  | 2 => 238926054359825470617792086529
  | 3 => 79540065375869308596606205953
  | 4 => 158461160731807133720966595073
  | 5 => 1240357964784488963780051459
  | 6 => 158456325028529801104174744068
  | 7 => 238923636507970631540116816641
  | 8 => 317534037928340116398223196676
  | 9 => 79540065375796971722303012864
  | 10 => 317536474669589675993001492996
  | 11 => 20520094110083929931160712380420
  | 12 => 79230580365903566860483560450
  | 13 => 238616569349860851504583344132
  | _ => 0

def C011_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61085223997211440475660301369860
  | 1 => 40803122674347547966511356314624
  | 2 => 317226970825641502481234002945
  | 3 => 932081843816367249774608388
  | 4 => 81208870222861946860952675746308
  | 5 => 81368251357197386334482131320832
  | 6 => 60926458182450724252910308425731
  | 7 => 1240357909371635086263320578
  | 8 => 73786976294838206464
  | 9 => 67371008
  | 10 => 20441796820487662066907519910403
  | 11 => 60927696122508168708737468465155
  | 12 => 317842323457218929964230050051
  | 13 => 65536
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
  | 0 => 2199314899554
  | 1 => 578093682881
  | 2 => 2354741789713
  | 3 => 790748238881
  | 4 => 244884803809
  | 5 => 131072
  | 6 => 4603281628
  | 7 => 1791305532625
  | 8 => 1670797951499
  | 9 => 1101795460352
  | 10 => 38654705664
  | 11 => 8589934592
  | 12 => 1651591217931
  | 13 => 1748259840736
  | _ => 0

def C012_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 237684487598206428500017086722
  | 1 => 81208866577139537737086511742980
  | 2 => 61164141479901751570914439332609
  | 3 => 20361637775629258586541904756737
  | 4 => 40564819207303629078274966290690
  | 5 => 316912654834908466538950427396
  | 6 => 40564819207377127824193652720640
  | 7 => 61164141465771401495260585787395
  | 8 => 81288094739690695281352498020609
  | 9 => 20361637770888445922548520059650
  | 10 => 81288099584857298127820158992896
  | 11 => 60847543131705004563591843676928
  | 12 => 20282409603651814539148262506496
  | 13 => 61084913307998093655364935614724
  | _ => 0

def C012_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40882042560814559945533738188804
  | 1 => 20283338063459129405732781490177
  | 2 => 20440868365421521559652818616836
  | 3 => 20599324676301252855478054290177
  | 4 => 20600250713515971149560480531200
  | 5 => 73786976294838206464
  | 6 => 81368251357197386334482131320832
  | 7 => 20441796820487662066907519910403
  | 8 => 60926458182450724252910308425731
  | 9 => 1240357909371635086263320578
  | 10 => 67371008
  | 11 => 65536
  | 12 => 60927696122508168708737468465155
  | 13 => 317842323457218929964230050051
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
  | 0 => 72143209219
  | 1 => 1658449174600
  | 2 => 551433846816
  | 3 => 860470462113
  | 4 => 1306094216858
  | 5 => 32768
  | 6 => 141774914563
  | 7 => 1925691484305
  | 8 => 1650627190992
  | 9 => 2406430414538
  | 10 => 1073741824
  | 11 => 8589934592
  | 12 => 2347787163210
  | 13 => 1385135482897
  | _ => 0

def C013_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20440865938125004966901204385795
  | 1 => 40644047374577009271706138968320
  | 2 => 79228176736848133620307591428
  | 3 => 81367322916316862950517613002753
  | 4 => 40644047374577009271701844001280
  | 5 => 81288094758524677147979149280260
  | 6 => 79228176736849259520214499588
  | 7 => 81129638428773854046425498780160
  | 8 => 237684497006261515924032193284
  | 9 => 316912654816533494186289398785
  | 10 => 40723276745998575548148081557507
  | 11 => 20361947251175756106609587126528
  | 12 => 81288094753802598612924085829633
  | 13 => 40881731876305420534759108444928
  | _ => 0

def C013_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60848467959994191477819209416960
  | 1 => 79537657042678248556103532547
  | 2 => 316912668965042087935747293185
  | 3 => 20599944869432332843173378524161
  | 4 => 40803126301088113039689824338690
  | 5 => 18446744073709551616
  | 6 => 60847231228862279810321404133888
  | 7 => 20441489743847997614601778758659
  | 8 => 159384789502941850022784794627
  | 9 => 40644979456420898543156607320836
  | 10 => 16777216
  | 11 => 65536
  | 12 => 40644360486364217406371146039812
  | 13 => 20440870773901998625585107108866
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
  | 0 => 638395101386
  | 1 => 1134043959508
  | 2 => 1332029949524
  | 3 => 69816562816
  | 4 => 1109611783969
  | 5 => 131072
  | 6 => 164685153428
  | 7 => 139756844288
  | 8 => 1416636618
  | 9 => 1310137815818
  | 10 => 38654705664
  | 11 => 8589934592
  | 12 => 786400875652
  | 13 => 208862447257
  | _ => 0

def C014_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599322263190355354112338691074
  | 1 => 60847228815695825061752242045441
  | 2 => 40723275551276964480124618605315
  | 3 => 61005685140779838084344273108992
  | 4 => 79228167273740481401362317571
  | 5 => 158456329750895162454779626240
  | 6 => 60926456987710306149531459453444
  | 7 => 20361637775666080017095302644226
  | 8 => 20361637775684598818771606635011
  | 9 => 81367322906908807581618554536196
  | 10 => 40881736711971733729005031915522
  | 11 => 237998808255893660795280753666
  | 12 => 61084913312665048411369367601153
  | 13 => 79228171958997303341424443905
  | _ => 0

def C014_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40644975839014457465945010077953
  | 1 => 81289023199442525801614389018626
  | 2 => 81288407851422707017505147388674
  | 3 => 621402038454271123231080704
  | 4 => 20600563829970277024029103685634
  | 5 => 73786976294838206464
  | 6 => 81288716127506492290384793895424
  | 7 => 1240372058168457008588521984
  | 8 => 40644980669995369724157945184256
  | 9 => 40645286523523740145270927655682
  | 10 => 67371008
  | 11 => 65536
  | 12 => 81130259807237295926383346909953
  | 13 => 20520716687991781426126672364288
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

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches02

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches03
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C016_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1333755782338
  | 1 => 549941260320
  | 2 => 2492293227554
  | 3 => 172393235732
  | 4 => 137982133450
  | 5 => 26843545600
  | 6 => 223641085219
  | 7 => 654216073496
  | 8 => 1237353795584
  | 9 => 68736262292
  | 10 => 17179901952
  | 11 => 8589934592
  | 12 => 309523921044
  | 13 => 208862447257
  | _ => 0

def C016_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599322272598194550233595248642
  | 1 => 61005685145428490211454481597440
  | 2 => 40723275541776891845109891465219
  | 3 => 61164141461012069185174506700802
  | 4 => 237684497006045343154803180290
  | 5 => 1208944410473890960179972
  | 6 => 61164141461049251185164497715970
  | 7 => 20282409603651814539148262506496
  | 8 => 20361637770888445922548520059650
  | 9 => 81288094739690695281352498020609
  | 10 => 40564819207303412906588052193282
  | 11 => 317224552918806721325957251075
  | 12 => 61164141465771401495260585787395
  | 13 => 36965545741457293570
  | _ => 0

def C016_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40565750089703108171784582791938
  | 1 => 316912664279713207289183731713
  | 2 => 40881734284675217700294293062660
  | 3 => 81289335097526424058626138440192
  | 4 => 40644978261588175225873261134336
  | 5 => 16973824
  | 6 => 61165381828347942372478195729152
  | 7 => 238922432341627159606330654977
  | 8 => 4740957342144315523586
  | 9 => 81288713719099586027952344662272
  | 10 => 18446744073709682688
  | 11 => 65536
  | 12 => 81288718559525519199723430609920
  | 13 => 20520716687991781426126672364288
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
  | 0 => 1108657686561
  | 1 => 713435390488
  | 2 => 4899737804
  | 3 => 551962415112
  | 4 => 1804077144320
  | 5 => 21474836480
  | 6 => 215021791442
  | 7 => 649135961179
  | 8 => 28085887184
  | 9 => 1323142321866
  | 10 => 17180000256
  | 11 => 8589934592
  | 12 => 580295098496
  | 13 => 1385135482897
  | _ => 0

def C017_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20282409613096620125418609180673
  | 1 => 40564819212062817554643650937604
  | 2 => 158456339251041258053300322304
  | 3 => 81129638428773926385503103353092
  | 4 => 40564819212062817554647945904644
  | 5 => 81208871427009842742180293115907
  | 6 => 158456339251041258036137231361
  | 7 => 81288094753802598612924085829633
  | 8 => 316912654816533494186289398785
  | 9 => 237684497006261515924032193284
  | 10 => 40881731857397579921190329516032
  | 11 => 20520406003556213665480080098049
  | 12 => 81129638428773854046425498780160
  | 13 => 40644047379262410208834276557058
  | _ => 0

def C017_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20599327108356884736723541622786
  | 1 => 237685705913633827936180306433
  | 2 => 81209795036872992728655775924224
  | 3 => 79228167310490983550540578817
  | 4 => 1242780483377913462712828419
  | 5 => 67239936
  | 6 => 40724208832509561718284411273984
  | 7 => 61085225215544884238441831923969
  | 8 => 159384789521388595191727980544
  | 9 => 40644979456402451797987664462594
  | 10 => 73786976294838337536
  | 11 => 65536
  | 12 => 618970038234116760187109377
  | 13 => 20440870773901998625585107108866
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
  | 0 => 150796867291
  | 1 => 1790213928083
  | 2 => 1189108590147
  | 3 => 2417129559649
  | 4 => 2210080628801
  | 5 => 26843545600
  | 6 => 1668649452316
  | 7 => 654198842499
  | 8 => 795139674320
  | 9 => 2364671903331
  | 10 => 17179901952
  | 11 => 8589934592
  | 12 => 77501112857
  | 13 => 1748259840736
  | _ => 0

def C018_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 79228176681581084888812159747
  | 1 => 81367322921075834972620634194435
  | 2 => 60847228815732863228024822235651
  | 3 => 20361637780333178606812833972739
  | 4 => 40723275551239926313830563578625
  | 5 => 158457548140183838792213463299
  | 6 => 40802503709031824168563052184580
  | 7 => 61084913312665048411369367601153
  | 8 => 81367322906908807581618554536196
  | 9 => 20361637775684598818771606635011
  | 10 => 81129638424125274259475277218564
  | 11 => 60926768890571911405295097741313
  | 12 => 20361637775666080017095302644226
  | 13 => 60847228829862996849430259434240
  | _ => 0

def C018_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61085845385082722395068985049600
  | 1 => 61006306538040656290591589532163
  | 2 => 60847541932223990821114662224130
  | 3 => 20599635370292233761515519410948
  | 4 => 20282719098180299944733414850564
  | 5 => 16973824
  | 6 => 81368562051188367246017071022083
  | 7 => 60847850208344957812517829345537
  | 8 => 159384784798877997146925433601
  | 9 => 61164454591744371993187067298308
  | 10 => 18446744073709682688
  | 11 => 65536
  | 12 => 20520095309602126525753641206016
  | 13 => 317842323457218929964230050051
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
  | 0 => 2431243257992
  | 1 => 1240377923330
  | 2 => 284827399394
  | 3 => 1929027564769
  | 4 => 2236655206682
  | 5 => 268968084
  | 6 => 842889703585
  | 7 => 1823555831585
  | 8 => 1126395349026
  | 9 => 296775201992
  | 10 => 1791305532625
  | 11 => 1332975113884
  | 12 => 77501112857
  | 13 => 1748259840736
  | _ => 0

def C019_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 80467311516335164120704877056
  | 1 => 81368253779827020790686678253569
  | 2 => 60847851421919501050018021966850
  | 3 => 20362568648565774140821595095812
  | 4 => 40723589867212357852276105347328
  | 5 => 159696701846028877145646957056
  | 6 => 40802503709031752394634407576065
  | 7 => 61086152452240832448874323902979
  | 8 => 81368253779790126174440312079361
  | 9 => 20362568653214281592001420984578
  | 10 => 81129952754227838571602723799808
  | 11 => 60927385437999101635945176301571
  | 12 => 20362568657936649198571949916675
  | 13 => 60847851407789222748288467337732
  | _ => 0

def C019_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 79851968237258389374762156804
  | 1 => 40566060778879489725614411219458
  | 2 => 40882662744445638515785751135232
  | 3 => 20600253140775377234784377897987
  | 4 => 40803741634959350335731533086724
  | 5 => 81288713719099730142049498824704
  | 6 => 20599941237895542252136843838465
  | 7 => 20600563839470351068609198162435
  | 8 => 40881736693100643049150804590594
  | 9 => 80159049636470482331395818496
  | 10 => 20441796820487662066907519910403
  | 11 => 81367945503742730830970437698306
  | 12 => 20520095309602126525753641206016
  | 13 => 317842323457218929964230050051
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

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches03

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches04
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C020_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 157173548131
  | 1 => 1102924317337
  | 2 => 2347233986338
  | 3 => 2363776714467
  | 4 => 2444025958680
  | 5 => 836580029634
  | 6 => 2276523574033
  | 7 => 1875963613700
  | 8 => 1670797951499
  | 9 => 1101795460352
  | 10 => 1177935488258
  | 11 => 716243616897
  | 12 => 558959265304
  | 13 => 1748259840736
  | _ => 0

def C020_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 311902917089320598404989187
  | 1 => 81367322902167922015606252241668
  | 2 => 60847852635567399481190155289089
  | 3 => 20520715488528997407204770513154
  | 4 => 40566059565194337518324686258176
  | 5 => 238924850211569019945092121348
  | 6 => 40882973424251001459631464841729
  | 7 => 61165073547578324374354250433282
  | 8 => 81447481937600183387286715630336
  | 9 => 20599322258431166597363943866627
  | 10 => 81130568088080701463756328272642
  | 11 => 60927386637461597145197860421634
  | 12 => 20283029782597349187381931147266
  | 13 => 60926768885831026681521570578944
  | _ => 0

def C020_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61164453363947388793394751996416
  | 1 => 20520714270195410936631522230274
  | 2 => 40882973443066824528890853130756
  | 3 => 61165073561782532643870147281412
  | 4 => 238922432323108359033850168068
  | 5 => 40565750094425546710049259324417
  | 6 => 20442105077682198429913592168708
  | 7 => 81129639628291833620508604236547
  | 8 => 60926458182450724252910308425731
  | 9 => 1240357909371635086263320578
  | 10 => 40566059574676108930720544653570
  | 11 => 20283031010486494329216136577537
  | 12 => 237688114375881449580569624577
  | 13 => 317842323457218929964230050051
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

def C021_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 218120652058
  | 1 => 2233584886874
  | 2 => 1404647815392
  | 3 => 1206085796609
  | 4 => 2237952820962
  | 5 => 206231868416
  | 6 => 1118906222620
  | 7 => 225502630417
  | 8 => 795139674320
  | 9 => 2364671903331
  | 10 => 553532916800
  | 11 => 716243616897
  | 12 => 2208737363467
  | 13 => 1748259840736
  | _ => 0

def C021_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 237993986719786989960843756034
  | 1 => 81208866596047450412638735172355
  | 2 => 60847848994678180291712104202500
  | 3 => 20520715493232917990438487720450
  | 4 => 40566057166250610962415308964352
  | 5 => 238927277471048286459566031106
  | 6 => 40566057161528172420852114129408
  | 7 => 60848158489077394373597492150272
  | 8 => 81368252570864091517314041840641
  | 9 => 20282414448873468824506702299393
  | 10 => 81209798668446533532665635930115
  | 11 => 60927385442739770747700522451969
  | 12 => 20283028583171602488125785636867
  | 13 => 61164452173855622820433286530048
  | _ => 0

def C021_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40803744052773951959459659055872
  | 1 => 40802815607170918264405626191876
  | 2 => 317845954975491281170574017538
  | 3 => 20283648771524976887738361184514
  | 4 => 40882663939241108898090802479108
  | 5 => 2422592453305024680821504
  | 6 => 81367327737926540147779254222850
  | 7 => 20440867142365278685880123523840
  | 8 => 159384784798877997146925433601
  | 9 => 61164454591744371993187067298308
  | 10 => 311902935247833213630939137
  | 11 => 20283031010486494329216136577537
  | 12 => 60926460600302074688842502307844
  | 13 => 317842323457218929964230050051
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
  | 0 => 2414850623633
  | 1 => 2217331509474
  | 2 => 1864302113872
  | 3 => 644841353242
  | 4 => 1120215901473
  | 5 => 137460073984
  | 6 => 1172962295819
  | 7 => 311928946756
  | 8 => 1169574180556
  | 9 => 2413831127297
  | 10 => 1877054132868
  | 11 => 716243616897
  | 12 => 631553209481
  | 13 => 2199074472483
  | _ => 0

def C022_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60926771298978817946990615200257
  | 1 => 81208866577139393058948465689602
  | 2 => 159077731844688815893814248194
  | 3 => 20441486107681001639429217059844
  | 4 => 238923636563239370212428153860
  | 5 => 61006925493930093023574664217344
  | 6 => 60848467974142700062781181526020
  | 7 => 317842332902023106669309854210
  | 8 => 61085842976620187947124775781120
  | 9 => 79229371477266515179876777984
  | 10 => 317845940808391829271626121473
  | 11 => 80159040118022315312504963585
  | 12 => 79850773497200578351331475459
  | 13 => 81209179707834586204923358282756
  | _ => 0

def C022_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20441489753292874972593190404868
  | 1 => 40882665167037947421939766263812
  | 2 => 158768242075823673681060627203
  | 3 => 40802503709087165529982605918465
  | 4 => 20600562621118460558472619622402
  | 5 => 3645740712315710408229376
  | 6 => 60926456992358741543125853929730
  | 7 => 81129947899690434976782787806208
  | 8 => 81209798673150524766097032347906
  | 9 => 20283647543691173106202705986308
  | 10 => 81130258598311476311745582203651
  | 11 => 20283031010486494329216136577537
  | 12 => 20362259168241210746895752823041
  | 13 => 61164142669993444645146881687556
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
  | 0 => 1196301780172
  | 1 => 1119261345354
  | 2 => 1266117854289
  | 3 => 859182601811
  | 4 => 2494588584225
  | 5 => 1855463657472
  | 6 => 1808517317274
  | 7 => 2424565795096
  | 8 => 2370875196504
  | 9 => 829349013650
  | 10 => 792627650816
  | 11 => 1795301389824
  | 12 => 631553209481
  | 13 => 2199074472483
  | _ => 0

def C023_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60926456982914009138128887022084
  | 1 => 81208866586621236248567225647361
  | 2 => 158461170195275636860088549635
  | 3 => 20441794402636311065817692373762
  | 4 => 238615369868630369983881544704
  | 5 => 61006308955892295519849955852545
  | 6 => 60848159698058554780103491977985
  | 7 => 317534037947002188824855183617
  | 8 => 61084918138979006759115247714561
  | 9 => 79229385607183963790214497025
  | 10 => 316915086798307752211973865986
  | 11 => 79542483301295795620492280323
  | 12 => 79850778237942030292366786561
  | 13 => 81209796245872672220499195068930
  | _ => 0

def C023_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81209797450020568382093637386498
  | 1 => 40644360500513014505366106537986
  | 2 => 20441177850468020221190688932354
  | 3 => 61005998252567046218996395541505
  | 4 => 20600560193785194874228049052676
  | 5 => 4740813792092331442947
  | 6 => 40803123892681206216515119088131
  | 7 => 238927263359144675590566707972
  | 8 => 237996390422916788737041236484
  | 9 => 40723899347555080043590735365121
  | 10 => 1237949557950004849432331009
  | 11 => 3640981668516375946134019
  | 12 => 20362259168241210746895752823041
  | 13 => 61164142669993444645146881687556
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

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches04

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches05
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C024_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1806036470040
  | 1 => 241802231940
  | 2 => 2441188214787
  | 3 => 17520207002
  | 4 => 550181602516
  | 5 => 98019315722
  | 6 => 287093821457
  | 7 => 2305514943187
  | 8 => 764546778896
  | 9 => 70079623392
  | 10 => 1272820410450
  | 11 => 2509754385995
  | 12 => 577021200611
  | 13 => 2199074472483
  | _ => 0

def C024_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61085844171379124005560236835840
  | 1 => 81446862986451703719362436268035
  | 2 => 237995195719536570177337426436
  | 3 => 20600255544496882557868090589188
  | 4 => 318153022115297863872995656704
  | 5 => 60926771313145916551178915676675
  | 6 => 60926766477405528433923117416962
  | 7 => 79228162588267771456926057473
  | 8 => 60926768881090212329764935566336
  | 9 => 238616578794521761844530774272
  | 10 => 79538861172488800666667516162
  | 11 => 238927263304092110795636474882
  | 12 => 1240362668704509217479000834
  | 13 => 81210106935030605617369954123779
  | _ => 0

def C024_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 238927263340841480456444707331
  | 1 => 81130257403552829051042795881216
  | 2 => 60847233646658434129237725414148
  | 3 => 40803125092199186916502308782080
  | 4 => 81289025612553207969125362565121
  | 5 => 40644047374540116630178361442560
  | 6 => 20440865933402565863491896411136
  | 7 => 61006614814179782927089813160196
  | 8 => 159697891919205118931355370241
  | 9 => 317841119327696041968394043648
  | 10 => 40723589862563489270913067909634
  | 11 => 60926770104164540532650288612356
  | 12 => 61165074770652796131672521375745
  | 13 => 61164142669993444645146881687556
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
  | 0 => 2363507218184
  | 1 => 1383187915788
  | 2 => 1334194348244
  | 3 => 140719687752
  | 4 => 310639147139
  | 5 => 164438583059
  | 6 => 2303180802113
  | 7 => 2440136073248
  | 8 => 2370875196504
  | 9 => 829349013650
  | 10 => 89464902875
  | 11 => 1401672221712
  | 12 => 567137896066
  | 13 => 2199074472483
  | _ => 0

def C025_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61005688772205732041442053063680
  | 1 => 81130261020904144660349589782785
  | 2 => 158459961269167514769242128388
  | 3 => 20520715497992105904965370774019
  | 4 => 1239158409982078043348402689
  | 5 => 61085227633396667582879600214276
  | 6 => 61085842976675816130446102823680
  | 7 => 314320731763285607470662400
  | 8 => 61164765271512912659855412823044
  | 9 => 80159049562755282151256883457
  | 10 => 313130676746403013663522817
  | 11 => 159387197983708275538223366403
  | 12 => 1239167891680871003401159682
  | 13 => 81209485551937031538960540762628
  | _ => 0

def C025_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 80469734127162025322809065988
  | 1 => 81208869004435981994063283946498
  | 2 => 81289023204183410806888746648322
  | 3 => 79542483227581443159573398016
  | 4 => 60847852630882070601647381545984
  | 5 => 61006926712300574105987574858240
  | 6 => 20282723924438629824371521487108
  | 7 => 316912659557419626451391742724
  | 8 => 237996390422916788737041236484
  | 9 => 40723899347555080043590735365121
  | 10 => 61085844176175134196152024563968
  | 11 => 158458761788297036466743346178
  | 12 => 40565441804155998791325060300801
  | 13 => 61164142669993444645146881687556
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
  | 0 => 1737872983755
  | 1 => 2271291652360
  | 2 => 1744182822993
  | 3 => 1403991934737
  | 4 => 1103962945792
  | 5 => 1943750198050
  | 6 => 639069329673
  | 7 => 657568876834
  | 8 => 764546778896
  | 9 => 70079623392
  | 10 => 1172567004369
  | 11 => 2277729506913
  | 12 => 1413254849036
  | 13 => 2199074472483
  | _ => 0

def C026_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61164452154947853980775921811459
  | 1 => 81210106953938518578791006208257
  | 2 => 313126028455974551374857219
  | 3 => 20362568639102667615619248292867
  | 4 => 158767033131557599756050236164
  | 5 => 61086152466426234249304864915458
  | 6 => 61084918153127586280169430647299
  | 7 => 317535246928019048594619433986
  | 8 => 61165072338652576817314885862145
  | 9 => 79847141978856449930759963140
  | 10 => 317226975492812713846579921666
  | 11 => 317222135085614235041789050882
  | 12 => 317223348770477368629977481473
  | 13 => 81289335097544654066959224341507
  | _ => 0

def C026_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60927389074202774645003788615939
  | 1 => 80470952424072869389235388676
  | 2 => 20441180268338177969550837088515
  | 3 => 20442107514405145078065411589122
  | 4 => 1242789965292314051641081858
  | 5 => 40882971025288901342042777584643
  | 6 => 20362880546630866212404825555201
  | 7 => 40882974652011019111487594823937
  | 8 => 159697891919205118931355370241
  | 9 => 317841119327696041968394043648
  | 10 => 20441796806302404667542389915906
  | 11 => 20599635370292161988699254489348
  | 12 => 81208867795547056149056572359682
  | 13 => 61164142669993444645146881687556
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

def C027_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1333659543619
  | 1 => 81101688842
  | 2 => 1194423227466
  | 3 => 147508008457
  | 4 => 1883645552836
  | 5 => 1197627709515
  | 6 => 1730235139091
  | 7 => 146298255056
  | 8 => 2510964439052
  | 9 => 1892386154242
  | 10 => 2439944351843
  | 11 => 2277729506913
  | 12 => 1936536438792
  | 13 => 1307859584650
  | _ => 0

def C027_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40565132328609141826625541898755
  | 1 => 20362880541927090023643660484864
  | 2 => 40565129920128663912965493293057
  | 3 => 61165069930282635822473221898244
  | 4 => 313121287569560806900171010
  | 5 => 61006923085486293831559587824387
  | 6 => 316913859001540729586967577091
  | 7 => 81447170034701828481473868529666
  | 8 => 40724204001546880313928953430532
  | 9 => 317535261095190272223104664576
  | 10 => 40802813189337582507362640462594
  | 11 => 79542502190689391332838015235
  | 12 => 61164454587040379633851435122947
  | 13 => 40803746484829584971007344640002
  | _ => 0

def C027_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60847543141168401013517744014082
  | 1 => 40644047374595456017983149768960
  | 2 => 40644359277401648698054253150466
  | 3 => 20361641397721244717195047535104
  | 4 => 81130571714858016191347691815683
  | 5 => 60926771298923405094234102104322
  | 6 => 61005687553872288839428682612995
  | 7 => 159388421076554151975263994368
  | 8 => 81208871427009843024767633064964
  | 9 => 40566060783601711529255088947971
  | 10 => 61164450960189061473500513174276
  | 11 => 20599635370292161988699254489348
  | 12 => 79232998254725642749973955587
  | 13 => 40644669966670048079833112511234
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

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches05

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches06
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C028_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 619989992595
  | 1 => 273781836
  | 2 => 1745252590690
  | 3 => 1307205435995
  | 4 => 1756778542336
  | 5 => 1943750198050
  | 6 => 1882472879268
  | 7 => 1745151476900
  | 8 => 2487055369985
  | 9 => 568316741316
  | 10 => 1172567004369
  | 11 => 2277729506913
  | 12 => 2511956717595
  | 13 => 1857876166939
  | _ => 0

def C028_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61085224011341647278347707876355
  | 1 => 61086153656389018254829789905154
  | 2 => 81129951540634992992202300391682
  | 3 => 81130569301710369320329740943874
  | 4 => 237995200441975396514010366208
  | 5 => 20521333249641483401776431497985
  | 6 => 61005689990631624571452880192514
  | 7 => 159078931270435518422775300610
  | 8 => 40882662739686451727154563579906
  | 9 => 40803122674347547403565714833923
  | 10 => 40802818020355459464710276055041
  | 11 => 317222144530275424679147798528
  | 12 => 61164452155021569464630027288577
  | 13 => 61165381823699363711432159068161
  | _ => 0

def C028_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 61006306523873413290848304496897
  | 1 => 81209178484760402116135092224000
  | 2 => 40882043769703629624257928167683
  | 3 => 61085223992433518431125666530050
  | 4 => 1240372095061942957018185987
  | 5 => 40882971025288901342042777584643
  | 6 => 81447172457275834478379669848835
  | 7 => 81447172471498274158114517483779
  | 8 => 20283651189394990240526445380612
  | 9 => 81130570515340252790042438795265
  | 10 => 20441796806302404667542389915906
  | 11 => 20599635370292161988699254489348
  | 12 => 61084913312720388648001461289988
  | 13 => 61086156074259031042477453738755
  | _ => 0

def C028_digit (i j : Fin 14) : ℕ := packedDigit 3 (C028_lowColumnCode j) i.val

private theorem C028_bound_00 : ∀ j : Fin 14, C028_digit 0 j < 5 := by decide +kernel

private theorem C028_bound_01 : ∀ j : Fin 14, C028_digit 1 j < 5 := by decide +kernel

private theorem C028_bound_02 : ∀ j : Fin 14, C028_digit 2 j < 5 := by decide +kernel

private theorem C028_bound_03 : ∀ j : Fin 14, C028_digit 3 j < 5 := by decide +kernel

private theorem C028_bound_04 : ∀ j : Fin 14, C028_digit 4 j < 5 := by decide +kernel

private theorem C028_bound_05 : ∀ j : Fin 14, C028_digit 5 j < 5 := by decide +kernel

private theorem C028_bound_06 : ∀ j : Fin 14, C028_digit 6 j < 5 := by decide +kernel

private theorem C028_bound_07 : ∀ j : Fin 14, C028_digit 7 j < 5 := by decide +kernel

private theorem C028_bound_08 : ∀ j : Fin 14, C028_digit 8 j < 5 := by decide +kernel

private theorem C028_bound_09 : ∀ j : Fin 14, C028_digit 9 j < 5 := by decide +kernel

private theorem C028_bound_10 : ∀ j : Fin 14, C028_digit 10 j < 5 := by decide +kernel

private theorem C028_bound_11 : ∀ j : Fin 14, C028_digit 11 j < 5 := by decide +kernel

private theorem C028_bound_12 : ∀ j : Fin 14, C028_digit 12 j < 5 := by decide +kernel

private theorem C028_bound_13 : ∀ j : Fin 14, C028_digit 13 j < 5 := by decide +kernel

theorem C028_bound : ∀ i j : Fin 14, C028_digit i j < 5 := by
  intro i j
  fin_cases i
  · exact C028_bound_00 j
  · exact C028_bound_01 j
  · exact C028_bound_02 j
  · exact C028_bound_03 j
  · exact C028_bound_04 j
  · exact C028_bound_05 j
  · exact C028_bound_06 j
  · exact C028_bound_07 j
  · exact C028_bound_08 j
  · exact C028_bound_09 j
  · exact C028_bound_10 j
  · exact C028_bound_11 j
  · exact C028_bound_12 j
  · exact C028_bound_13 j

private theorem C028_row_00 : pack 256 (C028_digit 0)=C028_rowCode 0 := by decide +kernel

private theorem C028_row_01 : pack 256 (C028_digit 1)=C028_rowCode 1 := by decide +kernel

private theorem C028_row_02 : pack 256 (C028_digit 2)=C028_rowCode 2 := by decide +kernel

private theorem C028_row_03 : pack 256 (C028_digit 3)=C028_rowCode 3 := by decide +kernel

private theorem C028_row_04 : pack 256 (C028_digit 4)=C028_rowCode 4 := by decide +kernel

private theorem C028_row_05 : pack 256 (C028_digit 5)=C028_rowCode 5 := by decide +kernel

private theorem C028_row_06 : pack 256 (C028_digit 6)=C028_rowCode 6 := by decide +kernel

private theorem C028_row_07 : pack 256 (C028_digit 7)=C028_rowCode 7 := by decide +kernel

private theorem C028_row_08 : pack 256 (C028_digit 8)=C028_rowCode 8 := by decide +kernel

private theorem C028_row_09 : pack 256 (C028_digit 9)=C028_rowCode 9 := by decide +kernel

private theorem C028_row_10 : pack 256 (C028_digit 10)=C028_rowCode 10 := by decide +kernel

private theorem C028_row_11 : pack 256 (C028_digit 11)=C028_rowCode 11 := by decide +kernel

private theorem C028_row_12 : pack 256 (C028_digit 12)=C028_rowCode 12 := by decide +kernel

private theorem C028_row_13 : pack 256 (C028_digit 13)=C028_rowCode 13 := by decide +kernel

theorem C028_row_binding : ∀ i : Fin 14, pack 256 (C028_digit i)=C028_rowCode i := by
  intro i
  fin_cases i
  · exact C028_row_00
  · exact C028_row_01
  · exact C028_row_02
  · exact C028_row_03
  · exact C028_row_04
  · exact C028_row_05
  · exact C028_row_06
  · exact C028_row_07
  · exact C028_row_08
  · exact C028_row_09
  · exact C028_row_10
  · exact C028_row_11
  · exact C028_row_12
  · exact C028_row_13

private theorem C028_column_00 : reversePack 256 (fun j : Fin 14 => C028_digit j 0)=C028_columnCode 0 := by decide +kernel

private theorem C028_column_01 : reversePack 256 (fun j : Fin 14 => C028_digit j 1)=C028_columnCode 1 := by decide +kernel

private theorem C028_column_02 : reversePack 256 (fun j : Fin 14 => C028_digit j 2)=C028_columnCode 2 := by decide +kernel

private theorem C028_column_03 : reversePack 256 (fun j : Fin 14 => C028_digit j 3)=C028_columnCode 3 := by decide +kernel

private theorem C028_column_04 : reversePack 256 (fun j : Fin 14 => C028_digit j 4)=C028_columnCode 4 := by decide +kernel

private theorem C028_column_05 : reversePack 256 (fun j : Fin 14 => C028_digit j 5)=C028_columnCode 5 := by decide +kernel

private theorem C028_column_06 : reversePack 256 (fun j : Fin 14 => C028_digit j 6)=C028_columnCode 6 := by decide +kernel

private theorem C028_column_07 : reversePack 256 (fun j : Fin 14 => C028_digit j 7)=C028_columnCode 7 := by decide +kernel

private theorem C028_column_08 : reversePack 256 (fun j : Fin 14 => C028_digit j 8)=C028_columnCode 8 := by decide +kernel

private theorem C028_column_09 : reversePack 256 (fun j : Fin 14 => C028_digit j 9)=C028_columnCode 9 := by decide +kernel

private theorem C028_column_10 : reversePack 256 (fun j : Fin 14 => C028_digit j 10)=C028_columnCode 10 := by decide +kernel

private theorem C028_column_11 : reversePack 256 (fun j : Fin 14 => C028_digit j 11)=C028_columnCode 11 := by decide +kernel

private theorem C028_column_12 : reversePack 256 (fun j : Fin 14 => C028_digit j 12)=C028_columnCode 12 := by decide +kernel

private theorem C028_column_13 : reversePack 256 (fun j : Fin 14 => C028_digit j 13)=C028_columnCode 13 := by decide +kernel

theorem C028_column_binding : ∀ i : Fin 14, reversePack 256 (fun j : Fin 14 => C028_digit j i)=C028_columnCode i := by
  intro i
  fin_cases i
  · exact C028_column_00
  · exact C028_column_01
  · exact C028_column_02
  · exact C028_column_03
  · exact C028_column_04
  · exact C028_column_05
  · exact C028_column_06
  · exact C028_column_07
  · exact C028_column_08
  · exact C028_column_09
  · exact C028_column_10
  · exact C028_column_11
  · exact C028_column_12
  · exact C028_column_13

def C028_data : PackedData 14 5 256 where
  raw := C028_digit
  digit_lt := C028_bound
  rowCode := C028_rowCode
  columnCode := C028_columnCode
  row_binding := C028_row_binding
  column_binding := C028_column_binding

def C029_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1662344048868
  | 1 => 1755757035540
  | 2 => 700239877772
  | 3 => 619855626305
  | 4 => 569284858002
  | 5 => 1197627709515
  | 6 => 2504119695138
  | 7 => 210722762848
  | 8 => 628544129316
  | 9 => 1135223023371
  | 10 => 2439944351843
  | 11 => 2277729506913
  | 12 => 635932057601
  | 13 => 2233822413834
  | _ => 0

def C029_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40644360495845772365605164549124
  | 1 => 20283652384190677079287492837892
  | 2 => 310712898967052073381789699
  | 3 => 40565747676573692156827427602432
  | 4 => 158769446334545824488383120387
  | 5 => 40724513477167597719909495276546
  | 6 => 81129639642440630725005384286467
  | 7 => 20599941242636283422585689211395
  | 8 => 40565747662332805164592867115779
  | 9 => 61006307742280859078980150558977
  | 10 => 309489750923931595279958788
  | 11 => 81288409079256223697845862073345
  | 12 => 79541274320208570405051564288
  | 13 => 81210109362326690710090388931331
  | _ => 0

def C029_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 81447479533897413038635650973699
  | 1 => 81288094758598535902596383899907
  | 2 => 81209489178659078094136771936769
  | 3 => 20282719107624817299541016445185
  | 4 => 40723894507129290990306226995201
  | 5 => 60926771298923405094234102104322
  | 6 => 40882973438418173245101801931780
  | 7 => 317222149307981293137445257984
  | 8 => 81447793859369628131810114339073
  | 9 => 60927698549749488899695386558466
  | 10 => 61164450960189061473500513174276
  | 11 => 20599635370292161988699254489348
  | 12 => 20282409613133298003742457725185
  | 13 => 40644049787706426416956851879940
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
  | 0 => 1334984615427
  | 1 => 1275104624897
  | 2 => 777949694017
  | 3 => 1737619251275
  | 4 => 1401527765249
  | 5 => 8858435584
  | 6 => 164702341396
  | 7 => 1719672094987
  | 8 => 2512833778249
  | 9 => 2220549025880
  | 10 => 1825665717280
  | 11 => 1307205543649
  | 12 => 2356870677128
  | 13 => 2233822413834
  | _ => 0

def C030_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40565128692331826235723302895875
  | 1 => 20362880556094117413559046504448
  | 2 => 159384784799095293629872276480
  | 3 => 40644978242717156319943366803459
  | 4 => 620193131297853725361831938
  | 5 => 40644975834310466231392610287873
  | 6 => 81446862977044008074392742527490
  | 7 => 20521333240233571580726105800962
  | 8 => 40565750094351832072823418978819
  | 9 => 60848159683873297101462425568258
  | 10 => 237998827219218063212817941251
  | 11 => 81288099584857009617064280851459
  | 12 => 159387197983491536507638055427
  | 13 => 81447173680424309660752327803394
  | _ => 0

def C030_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 60847232447195794506987482579714
  | 1 => 20283647543709546947175166247426
  | 2 => 20282723943328168096035858678529
  | 3 => 60926766467979386608929179042051
  | 4 => 20283652379412970364196735878146
  | 5 => 36893488156009103360
  | 6 => 81289337534341099176247561486848
  | 7 => 60927694932453656232626231443715
  | 8 => 20361948464842678304466765349892
  | 9 => 237993986756751413092389355524
  | 10 => 316915072631207461372903555587
  | 11 => 20600254345015797038180925965058
  | 12 => 79848341478462461235010077188
  | 13 => 40644049787706426416956851879940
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
  | 0 => 1391857120392
  | 1 => 1385297911899
  | 2 => 34528630468
  | 3 => 2302555530257
  | 4 => 293290903297
  | 5 => 1117095297536
  | 6 => 146637375011
  | 7 => 1737736897252
  | 8 => 2208842459428
  | 9 => 2303787648779
  | 10 => 13026501131
  | 11 => 27385731283
  | 12 => 2356870677128
  | 13 => 2233822413834
  | _ => 0

def C031_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40565751303351439226697368732416
  | 1 => 20362257949907839881747995034369
  | 2 => 159384799021461790965975154946
  | 3 => 40645286533023669508427292540930
  | 4 => 311921788109350229166326275
  | 5 => 40644667562967132769378608742660
  | 6 => 81447793859314504076756244497409
  | 7 => 20520716702195630528070382780673
  | 8 => 40564819226211326706945083179521
  | 9 => 60848467978828246244283018969346
  | 10 => 237998812996850158501781045760
  | 11 => 81289024422498551095234465628418
  | 12 => 158456329750967778617921111044
  | 13 => 81446551083627208128917804155394
  | _ => 0

def C031_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 79849564626505022070233105410
  | 1 => 61085222792971093853558590735362
  | 2 => 81130570501173152778479238119424
  | 3 => 20440868356013464785590818177284
  | 4 => 20283651170468415775113404875776
  | 5 => 1208981448077239340105730
  | 6 => 61164145106697512766614961979904
  | 7 => 81447480747527223884514379038979
  | 8 => 81447793849888001960489303212036
  | 9 => 60927698559231115076513755824388
  | 10 => 60926458191858564008682916478976
  | 11 => 61006618431475831205112081219584
  | 12 => 79848341478462461235010077188
  | 13 => 40644049787706426416956851879940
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

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches06

end

end

section

/-! Literal14/F5 selected caches; digit bounds and both pack bindings are independently kernel checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches07
open MatrixKroneckerProductReflection MatrixKroneckerDotReflection
open MatrixNaturalRowDotReflection SmallNaturalMatrixProductReflection

def C032_lowColumnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 1687960794841
  | 1 => 2217283462336
  | 2 => 300923535651
  | 3 => 96787796680
  | 4 => 68720640291
  | 5 => 1675306010624
  | 6 => 223741363274
  | 7 => 835676316899
  | 8 => 137447342080
  | 9 => 137440002048
  | 10 => 8590532756
  | 11 => 27385731283
  | 12 => 309506708116
  | 13 => 68719476736
  | _ => 0

def C032_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 317845940790016579842001272833
  | 1 => 159077712900099106451212206083
  | 2 => 159387197909848393925932614403
  | 3 => 80466102553694400404535640579
  | 4 => 79540065375870153025797751299
  | 5 => 238305875414148117882300596483
  | 6 => 159696701809207729166737473795
  | 7 => 618970093501724026325893890
  | 8 => 144115188092633090
  | 9 => 159694265067959017274033176576
  | 10 => 309485009965460256834191620
  | 11 => 317842314012413624052101612036
  | 12 => 20599322263190643303013530468352
  | 13 => 72060892572812291
  | _ => 0

def C032_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 20521026187224042734582803726339
  | 1 => 930882344355876296508702724
  | 2 => 61165379419959555752852791165952
  | 3 => 80157831210361215476088111360
  | 4 => 61165379419996448396566690005248
  | 5 => 4835740244004266745987075
  | 6 => 40644359291642390725195462738688
  | 7 => 61165072343356640110552228627457
  | 8 => 1125899906843136
  | 9 => 288230376151712256
  | 10 => 81288713719136623630188328058880
  | 11 => 61006618431475831205112081219584
  | 12 => 81288714923358523506030157235200
  | 13 => 256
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
  | 0 => 1408959910090
  | 1 => 2199464248985
  | 2 => 2210873000452
  | 3 => 36516147740
  | 4 => 1205209182992
  | 5 => 2558854930
  | 6 => 163553580249
  | 7 => 18392293410
  | 8 => 1048576
  | 9 => 274886295552
  | 10 => 1127572121697
  | 11 => 27385731283
  | 12 => 783202522640
  | 13 => 68719476736
  | _ => 0

def C033_rowCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 929663955428048697492242690
  | 1 => 159080130751738900849981653761
  | 2 => 929663955284498675505562115
  | 3 => 238927263285357417825029915392
  | 4 => 79540065375869308596606205953
  | 5 => 317534037928340116398223196676
  | 6 => 1240357964784488963780051459
  | 7 => 317536474669589675993001492996
  | 8 => 158456325028529801104174744068
  | 9 => 238923636507970631540116816641
  | 10 => 79540065375796971722303012864
  | 11 => 238616569349860851504583344132
  | 12 => 20520094110083929931160712380420
  | 13 => 79230580365903566860483560450
  | _ => 0

def C033_columnCode (i : Fin 14) : ℕ :=
  match i.val with
  | 0 => 40644975829643439982943066653698
  | 1 => 20520716688028603139250213355524
  | 2 => 81129639642440630723901611114500
  | 3 => 81367324125242539012895763857408
  | 4 => 159695488179468097560923865346
  | 5 => 40724517099185580418898296045568
  | 6 => 20521024968853490719371838030336
  | 7 => 40881731866805203784556272025600
  | 8 => 288230376151711744
  | 9 => 1125899906843648
  | 10 => 20599636583903599272885871640578
  | 11 => 61006618431475831205112081219584
  | 12 => 158459956602142106350927414017
  | 13 => 256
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

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryCaches07

end

end
