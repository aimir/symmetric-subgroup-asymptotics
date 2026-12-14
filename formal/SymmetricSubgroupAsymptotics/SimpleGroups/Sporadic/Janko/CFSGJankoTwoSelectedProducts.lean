import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoSelectedPositiveWords
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoSelectedBaseCaches
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoSelectedCaches
import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoSelectedSeedPowerPilot
section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts00
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check003_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 0 j%5 := by decide +kernel

private theorem check003_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 1 j%5 := by decide +kernel

private theorem check003_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 2 j%5 := by decide +kernel

private theorem check003_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 3 j%5 := by decide +kernel

private theorem check003_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 4 j%5 := by decide +kernel

private theorem check003_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 5 j%5 := by decide +kernel

private theorem check003_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 6 j%5 := by decide +kernel

private theorem check003_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 7 j%5 := by decide +kernel

private theorem check003_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 8 j%5 := by decide +kernel

private theorem check003_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 9 j%5 := by decide +kernel

private theorem check003_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 10 j%5 := by decide +kernel

private theorem check003_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 11 j%5 := by decide +kernel

private theorem check003_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 12 j%5 := by decide +kernel

private theorem check003_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 13 j%5 := by decide +kernel

theorem checks003 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check003_00 j
  · exact check003_01 j
  · exact check003_02 j
  · exact check003_03 j
  · exact check003_04 j
  · exact check003_05 j
  · exact check003_06 j
  · exact check003_07 j
  · exact check003_08 j
  · exact check003_09 j
  · exact check003_10 j
  · exact check003_11 j
  · exact check003_12 j
  · exact check003_13 j

theorem matrix_node003 : (node003 A B)=CFSGJankoTwoSelectedCaches00.C003_data.matrix 5 := by
  change (node000 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoSelectedCaches00.C003_data
    CFSGJankoTwoSelectedBaseCaches.A_source_binding CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks003

private theorem check004_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 0 j%5 := by decide +kernel

private theorem check004_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 1 j%5 := by decide +kernel

private theorem check004_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 2 j%5 := by decide +kernel

private theorem check004_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 3 j%5 := by decide +kernel

private theorem check004_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 4 j%5 := by decide +kernel

private theorem check004_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 5 j%5 := by decide +kernel

private theorem check004_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 6 j%5 := by decide +kernel

private theorem check004_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 7 j%5 := by decide +kernel

private theorem check004_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 8 j%5 := by decide +kernel

private theorem check004_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 9 j%5 := by decide +kernel

private theorem check004_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 10 j%5 := by decide +kernel

private theorem check004_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 11 j%5 := by decide +kernel

private theorem check004_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 12 j%5 := by decide +kernel

private theorem check004_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 13 j%5 := by decide +kernel

theorem checks004 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check004_00 j
  · exact check004_01 j
  · exact check004_02 j
  · exact check004_03 j
  · exact check004_04 j
  · exact check004_05 j
  · exact check004_06 j
  · exact check004_07 j
  · exact check004_08 j
  · exact check004_09 j
  · exact check004_10 j
  · exact check004_11 j
  · exact check004_12 j
  · exact check004_13 j

theorem matrix_node004 : (node004 A B)=CFSGJankoTwoSelectedCaches00.C004_data.matrix 5 := by
  change (node003 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C003_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoSelectedCaches00.C004_data
    CFSGJankoTwoSelectedProducts00.matrix_node003 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks004

private theorem check005_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 0*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 0 j%5 := by decide +kernel

private theorem check005_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 1*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 1 j%5 := by decide +kernel

private theorem check005_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 2*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 2 j%5 := by decide +kernel

private theorem check005_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 3*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 3 j%5 := by decide +kernel

private theorem check005_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 4*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 4 j%5 := by decide +kernel

private theorem check005_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 5*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 5 j%5 := by decide +kernel

private theorem check005_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 6*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 6 j%5 := by decide +kernel

private theorem check005_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 7*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 7 j%5 := by decide +kernel

private theorem check005_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 8*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 8 j%5 := by decide +kernel

private theorem check005_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 9*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 9 j%5 := by decide +kernel

private theorem check005_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 10*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 10 j%5 := by decide +kernel

private theorem check005_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 11*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 11 j%5 := by decide +kernel

private theorem check005_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 12*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 12 j%5 := by decide +kernel

private theorem check005_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 13*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit 13 j%5 := by decide +kernel

theorem checks005 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode i*CFSGJankoTwoSelectedCaches00.C004_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C005_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check005_00 j
  · exact check005_01 j
  · exact check005_02 j
  · exact check005_03 j
  · exact check005_04 j
  · exact check005_05 j
  · exact check005_06 j
  · exact check005_07 j
  · exact check005_08 j
  · exact check005_09 j
  · exact check005_10 j
  · exact check005_11 j
  · exact check005_12 j
  · exact check005_13 j

theorem matrix_node005 : (node005 A B)=CFSGJankoTwoSelectedCaches00.C005_data.matrix 5 := by
  change (node003 A B)*(node004 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C003_data CFSGJankoTwoSelectedCaches00.C004_data CFSGJankoTwoSelectedCaches00.C005_data
    CFSGJankoTwoSelectedProducts00.matrix_node003 CFSGJankoTwoSelectedProducts00.matrix_node004 (by decide : 14*(5-1)^2 < 256) checks005

private theorem check006_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 0*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 0 j%5 := by decide +kernel

private theorem check006_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 1*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 1 j%5 := by decide +kernel

private theorem check006_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 2*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 2 j%5 := by decide +kernel

private theorem check006_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 3*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 3 j%5 := by decide +kernel

private theorem check006_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 4*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 4 j%5 := by decide +kernel

private theorem check006_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 5*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 5 j%5 := by decide +kernel

private theorem check006_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 6*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 6 j%5 := by decide +kernel

private theorem check006_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 7*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 7 j%5 := by decide +kernel

private theorem check006_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 8*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 8 j%5 := by decide +kernel

private theorem check006_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 9*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 9 j%5 := by decide +kernel

private theorem check006_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 10*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 10 j%5 := by decide +kernel

private theorem check006_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 11*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 11 j%5 := by decide +kernel

private theorem check006_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 12*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 12 j%5 := by decide +kernel

private theorem check006_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 13*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 13 j%5 := by decide +kernel

theorem checks006 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode i*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check006_00 j
  · exact check006_01 j
  · exact check006_02 j
  · exact check006_03 j
  · exact check006_04 j
  · exact check006_05 j
  · exact check006_06 j
  · exact check006_07 j
  · exact check006_08 j
  · exact check006_09 j
  · exact check006_10 j
  · exact check006_11 j
  · exact check006_12 j
  · exact check006_13 j

theorem matrix_node006 : (node006 A B)=CFSGJankoTwoSelectedCaches00.C006_data.matrix 5 := by
  change (node003 A B)*(node005 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C003_data CFSGJankoTwoSelectedCaches00.C005_data CFSGJankoTwoSelectedCaches00.C006_data
    CFSGJankoTwoSelectedProducts00.matrix_node003 CFSGJankoTwoSelectedProducts00.matrix_node005 (by decide : 14*(5-1)^2 < 256) checks006

private theorem check007_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 0*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 0 j%5 := by decide +kernel

private theorem check007_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 1*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 1 j%5 := by decide +kernel

private theorem check007_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 2*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 2 j%5 := by decide +kernel

private theorem check007_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 3*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 3 j%5 := by decide +kernel

private theorem check007_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 4*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 4 j%5 := by decide +kernel

private theorem check007_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 5*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 5 j%5 := by decide +kernel

private theorem check007_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 6*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 6 j%5 := by decide +kernel

private theorem check007_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 7*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 7 j%5 := by decide +kernel

private theorem check007_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 8*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 8 j%5 := by decide +kernel

private theorem check007_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 9*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 9 j%5 := by decide +kernel

private theorem check007_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 10*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 10 j%5 := by decide +kernel

private theorem check007_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 11*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 11 j%5 := by decide +kernel

private theorem check007_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 12*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 12 j%5 := by decide +kernel

private theorem check007_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode 13*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit 13 j%5 := by decide +kernel

theorem checks007 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C005_rowCode i*CFSGJankoTwoSelectedCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C007_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check007_00 j
  · exact check007_01 j
  · exact check007_02 j
  · exact check007_03 j
  · exact check007_04 j
  · exact check007_05 j
  · exact check007_06 j
  · exact check007_07 j
  · exact check007_08 j
  · exact check007_09 j
  · exact check007_10 j
  · exact check007_11 j
  · exact check007_12 j
  · exact check007_13 j

theorem matrix_node007 : (node007 A B)=CFSGJankoTwoSelectedCaches00.C007_data.matrix 5 := by
  change (node005 A B)*(node005 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C005_data CFSGJankoTwoSelectedCaches00.C005_data CFSGJankoTwoSelectedCaches00.C007_data
    CFSGJankoTwoSelectedProducts00.matrix_node005 CFSGJankoTwoSelectedProducts00.matrix_node005 (by decide : 14*(5-1)^2 < 256) checks007

private theorem check008_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 0*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 0 j%5 := by decide +kernel

private theorem check008_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 1*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 1 j%5 := by decide +kernel

private theorem check008_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 2*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 2 j%5 := by decide +kernel

private theorem check008_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 3*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 3 j%5 := by decide +kernel

private theorem check008_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 4*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 4 j%5 := by decide +kernel

private theorem check008_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 5*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 5 j%5 := by decide +kernel

private theorem check008_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 6*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 6 j%5 := by decide +kernel

private theorem check008_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 7*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 7 j%5 := by decide +kernel

private theorem check008_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 8*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 8 j%5 := by decide +kernel

private theorem check008_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 9*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 9 j%5 := by decide +kernel

private theorem check008_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 10*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 10 j%5 := by decide +kernel

private theorem check008_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 11*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 11 j%5 := by decide +kernel

private theorem check008_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 12*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 12 j%5 := by decide +kernel

private theorem check008_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode 13*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit 13 j%5 := by decide +kernel

theorem checks008 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C007_rowCode i*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C008_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check008_00 j
  · exact check008_01 j
  · exact check008_02 j
  · exact check008_03 j
  · exact check008_04 j
  · exact check008_05 j
  · exact check008_06 j
  · exact check008_07 j
  · exact check008_08 j
  · exact check008_09 j
  · exact check008_10 j
  · exact check008_11 j
  · exact check008_12 j
  · exact check008_13 j

theorem matrix_node008 : (node008 A B)=CFSGJankoTwoSelectedCaches00.C008_data.matrix 5 := by
  change (node007 A B)*(node003 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C007_data CFSGJankoTwoSelectedCaches00.C003_data CFSGJankoTwoSelectedCaches00.C008_data
    CFSGJankoTwoSelectedProducts00.matrix_node007 CFSGJankoTwoSelectedProducts00.matrix_node003 (by decide : 14*(5-1)^2 < 256) checks008

private theorem check009_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 0*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 0 j%5 := by decide +kernel

private theorem check009_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 1*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 1 j%5 := by decide +kernel

private theorem check009_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 2*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 2 j%5 := by decide +kernel

private theorem check009_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 3*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 3 j%5 := by decide +kernel

private theorem check009_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 4*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 4 j%5 := by decide +kernel

private theorem check009_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 5*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 5 j%5 := by decide +kernel

private theorem check009_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 6*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 6 j%5 := by decide +kernel

private theorem check009_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 7*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 7 j%5 := by decide +kernel

private theorem check009_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 8*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 8 j%5 := by decide +kernel

private theorem check009_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 9*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 9 j%5 := by decide +kernel

private theorem check009_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 10*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 10 j%5 := by decide +kernel

private theorem check009_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 11*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 11 j%5 := by decide +kernel

private theorem check009_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 12*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 12 j%5 := by decide +kernel

private theorem check009_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 13*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit 13 j%5 := by decide +kernel

theorem checks009 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode i*CFSGJankoTwoSelectedCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C009_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check009_00 j
  · exact check009_01 j
  · exact check009_02 j
  · exact check009_03 j
  · exact check009_04 j
  · exact check009_05 j
  · exact check009_06 j
  · exact check009_07 j
  · exact check009_08 j
  · exact check009_09 j
  · exact check009_10 j
  · exact check009_11 j
  · exact check009_12 j
  · exact check009_13 j

theorem matrix_node009 : (node009 A B)=CFSGJankoTwoSelectedCaches01.C009_data.matrix 5 := by
  change (node006 A B)*(node006 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C006_data CFSGJankoTwoSelectedCaches00.C006_data CFSGJankoTwoSelectedCaches01.C009_data
    CFSGJankoTwoSelectedProducts00.matrix_node006 CFSGJankoTwoSelectedProducts00.matrix_node006 (by decide : 14*(5-1)^2 < 256) checks009

private theorem check010_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 0*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 0 j%5 := by decide +kernel

private theorem check010_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 1*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 1 j%5 := by decide +kernel

private theorem check010_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 2*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 2 j%5 := by decide +kernel

private theorem check010_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 3*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 3 j%5 := by decide +kernel

private theorem check010_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 4*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 4 j%5 := by decide +kernel

private theorem check010_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 5*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 5 j%5 := by decide +kernel

private theorem check010_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 6*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 6 j%5 := by decide +kernel

private theorem check010_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 7*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 7 j%5 := by decide +kernel

private theorem check010_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 8*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 8 j%5 := by decide +kernel

private theorem check010_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 9*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 9 j%5 := by decide +kernel

private theorem check010_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 10*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 10 j%5 := by decide +kernel

private theorem check010_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 11*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 11 j%5 := by decide +kernel

private theorem check010_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 12*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 12 j%5 := by decide +kernel

private theorem check010_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 13*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit 13 j%5 := by decide +kernel

theorem checks010 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode i*CFSGJankoTwoSelectedCaches01.C009_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C010_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check010_00 j
  · exact check010_01 j
  · exact check010_02 j
  · exact check010_03 j
  · exact check010_04 j
  · exact check010_05 j
  · exact check010_06 j
  · exact check010_07 j
  · exact check010_08 j
  · exact check010_09 j
  · exact check010_10 j
  · exact check010_11 j
  · exact check010_12 j
  · exact check010_13 j

theorem matrix_node010 : (node010 A B)=CFSGJankoTwoSelectedCaches01.C010_data.matrix 5 := by
  change (node006 A B)*(node009 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C006_data CFSGJankoTwoSelectedCaches01.C009_data CFSGJankoTwoSelectedCaches01.C010_data
    CFSGJankoTwoSelectedProducts00.matrix_node006 CFSGJankoTwoSelectedProducts00.matrix_node009 (by decide : 14*(5-1)^2 < 256) checks010

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts00

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts01
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check011_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 0*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 0 j%5 := by decide +kernel

private theorem check011_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 1*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 1 j%5 := by decide +kernel

private theorem check011_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 2*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 2 j%5 := by decide +kernel

private theorem check011_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 3*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 3 j%5 := by decide +kernel

private theorem check011_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 4*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 4 j%5 := by decide +kernel

private theorem check011_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 5*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 5 j%5 := by decide +kernel

private theorem check011_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 6*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 6 j%5 := by decide +kernel

private theorem check011_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 7*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 7 j%5 := by decide +kernel

private theorem check011_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 8*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 8 j%5 := by decide +kernel

private theorem check011_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 9*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 9 j%5 := by decide +kernel

private theorem check011_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 10*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 10 j%5 := by decide +kernel

private theorem check011_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 11*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 11 j%5 := by decide +kernel

private theorem check011_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 12*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 12 j%5 := by decide +kernel

private theorem check011_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 13*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit 13 j%5 := by decide +kernel

theorem checks011 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode i*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C011_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check011_00 j
  · exact check011_01 j
  · exact check011_02 j
  · exact check011_03 j
  · exact check011_04 j
  · exact check011_05 j
  · exact check011_06 j
  · exact check011_07 j
  · exact check011_08 j
  · exact check011_09 j
  · exact check011_10 j
  · exact check011_11 j
  · exact check011_12 j
  · exact check011_13 j

theorem matrix_node011 : (node011 A B)=CFSGJankoTwoSelectedCaches01.C011_data.matrix 5 := by
  change (node008 A B)*(node008 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C008_data CFSGJankoTwoSelectedCaches00.C008_data CFSGJankoTwoSelectedCaches01.C011_data
    CFSGJankoTwoSelectedProducts00.matrix_node008 CFSGJankoTwoSelectedProducts00.matrix_node008 (by decide : 14*(5-1)^2 < 256) checks011

private theorem check012_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 0*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 0 j%5 := by decide +kernel

private theorem check012_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 1*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 1 j%5 := by decide +kernel

private theorem check012_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 2*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 2 j%5 := by decide +kernel

private theorem check012_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 3*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 3 j%5 := by decide +kernel

private theorem check012_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 4*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 4 j%5 := by decide +kernel

private theorem check012_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 5*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 5 j%5 := by decide +kernel

private theorem check012_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 6*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 6 j%5 := by decide +kernel

private theorem check012_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 7*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 7 j%5 := by decide +kernel

private theorem check012_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 8*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 8 j%5 := by decide +kernel

private theorem check012_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 9*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 9 j%5 := by decide +kernel

private theorem check012_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 10*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 10 j%5 := by decide +kernel

private theorem check012_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 11*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 11 j%5 := by decide +kernel

private theorem check012_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 12*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 12 j%5 := by decide +kernel

private theorem check012_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode 13*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit 13 j%5 := by decide +kernel

theorem checks012 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C011_rowCode i*CFSGJankoTwoSelectedCaches01.C011_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C012_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check012_00 j
  · exact check012_01 j
  · exact check012_02 j
  · exact check012_03 j
  · exact check012_04 j
  · exact check012_05 j
  · exact check012_06 j
  · exact check012_07 j
  · exact check012_08 j
  · exact check012_09 j
  · exact check012_10 j
  · exact check012_11 j
  · exact check012_12 j
  · exact check012_13 j

theorem matrix_node012 : (node012 A B)=CFSGJankoTwoSelectedCaches01.C012_data.matrix 5 := by
  change (node011 A B)*(node011 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches01.C011_data CFSGJankoTwoSelectedCaches01.C011_data CFSGJankoTwoSelectedCaches01.C012_data
    CFSGJankoTwoSelectedProducts01.matrix_node011 CFSGJankoTwoSelectedProducts01.matrix_node011 (by decide : 14*(5-1)^2 < 256) checks012

private theorem check013_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 0*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 0 j%5 := by decide +kernel

private theorem check013_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 1*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 1 j%5 := by decide +kernel

private theorem check013_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 2*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 2 j%5 := by decide +kernel

private theorem check013_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 3*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 3 j%5 := by decide +kernel

private theorem check013_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 4*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 4 j%5 := by decide +kernel

private theorem check013_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 5*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 5 j%5 := by decide +kernel

private theorem check013_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 6*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 6 j%5 := by decide +kernel

private theorem check013_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 7*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 7 j%5 := by decide +kernel

private theorem check013_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 8*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 8 j%5 := by decide +kernel

private theorem check013_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 9*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 9 j%5 := by decide +kernel

private theorem check013_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 10*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 10 j%5 := by decide +kernel

private theorem check013_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 11*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 11 j%5 := by decide +kernel

private theorem check013_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 12*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 12 j%5 := by decide +kernel

private theorem check013_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode 13*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit 13 j%5 := by decide +kernel

theorem checks013 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C008_rowCode i*CFSGJankoTwoSelectedCaches01.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C013_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check013_00 j
  · exact check013_01 j
  · exact check013_02 j
  · exact check013_03 j
  · exact check013_04 j
  · exact check013_05 j
  · exact check013_06 j
  · exact check013_07 j
  · exact check013_08 j
  · exact check013_09 j
  · exact check013_10 j
  · exact check013_11 j
  · exact check013_12 j
  · exact check013_13 j

theorem matrix_node013 : (node013 A B)=CFSGJankoTwoSelectedCaches01.C013_data.matrix 5 := by
  change (node008 A B)*(node012 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C008_data CFSGJankoTwoSelectedCaches01.C012_data CFSGJankoTwoSelectedCaches01.C013_data
    CFSGJankoTwoSelectedProducts00.matrix_node008 CFSGJankoTwoSelectedProducts01.matrix_node012 (by decide : 14*(5-1)^2 < 256) checks013

private theorem check014_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 0*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 0 j%5 := by decide +kernel

private theorem check014_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 1*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 1 j%5 := by decide +kernel

private theorem check014_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 2*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 2 j%5 := by decide +kernel

private theorem check014_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 3*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 3 j%5 := by decide +kernel

private theorem check014_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 4*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 4 j%5 := by decide +kernel

private theorem check014_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 5*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 5 j%5 := by decide +kernel

private theorem check014_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 6*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 6 j%5 := by decide +kernel

private theorem check014_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 7*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 7 j%5 := by decide +kernel

private theorem check014_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 8*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 8 j%5 := by decide +kernel

private theorem check014_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 9*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 9 j%5 := by decide +kernel

private theorem check014_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 10*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 10 j%5 := by decide +kernel

private theorem check014_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 11*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 11 j%5 := by decide +kernel

private theorem check014_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 12*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 12 j%5 := by decide +kernel

private theorem check014_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode 13*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit 13 j%5 := by decide +kernel

theorem checks014 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C013_rowCode i*CFSGJankoTwoSelectedCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches01.C014_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check014_00 j
  · exact check014_01 j
  · exact check014_02 j
  · exact check014_03 j
  · exact check014_04 j
  · exact check014_05 j
  · exact check014_06 j
  · exact check014_07 j
  · exact check014_08 j
  · exact check014_09 j
  · exact check014_10 j
  · exact check014_11 j
  · exact check014_12 j
  · exact check014_13 j

theorem matrix_node014 : (node014 A B)=CFSGJankoTwoSelectedCaches01.C014_data.matrix 5 := by
  change (node013 A B)*(node010 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches01.C013_data CFSGJankoTwoSelectedCaches01.C010_data CFSGJankoTwoSelectedCaches01.C014_data
    CFSGJankoTwoSelectedProducts01.matrix_node013 CFSGJankoTwoSelectedProducts00.matrix_node010 (by decide : 14*(5-1)^2 < 256) checks014

private theorem check015_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 0*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 0 j%5 := by decide +kernel

private theorem check015_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 1*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 1 j%5 := by decide +kernel

private theorem check015_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 2*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 2 j%5 := by decide +kernel

private theorem check015_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 3*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 3 j%5 := by decide +kernel

private theorem check015_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 4*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 4 j%5 := by decide +kernel

private theorem check015_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 5*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 5 j%5 := by decide +kernel

private theorem check015_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 6*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 6 j%5 := by decide +kernel

private theorem check015_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 7*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 7 j%5 := by decide +kernel

private theorem check015_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 8*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 8 j%5 := by decide +kernel

private theorem check015_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 9*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 9 j%5 := by decide +kernel

private theorem check015_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 10*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 10 j%5 := by decide +kernel

private theorem check015_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 11*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 11 j%5 := by decide +kernel

private theorem check015_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 12*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 12 j%5 := by decide +kernel

private theorem check015_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode 13*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit 13 j%5 := by decide +kernel

theorem checks015 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches01.C014_rowCode i*CFSGJankoTwoSelectedCaches00.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C015_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check015_00 j
  · exact check015_01 j
  · exact check015_02 j
  · exact check015_03 j
  · exact check015_04 j
  · exact check015_05 j
  · exact check015_06 j
  · exact check015_07 j
  · exact check015_08 j
  · exact check015_09 j
  · exact check015_10 j
  · exact check015_11 j
  · exact check015_12 j
  · exact check015_13 j

theorem matrix_node015 : (node015 A B)=CFSGJankoTwoSelectedCaches02.C015_data.matrix 5 := by
  change (node014 A B)*(node008 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches01.C014_data CFSGJankoTwoSelectedCaches00.C008_data CFSGJankoTwoSelectedCaches02.C015_data
    CFSGJankoTwoSelectedProducts01.matrix_node014 CFSGJankoTwoSelectedProducts00.matrix_node008 (by decide : 14*(5-1)^2 < 256) checks015

private theorem check016_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 0*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 0 j%5 := by decide +kernel

private theorem check016_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 1*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 1 j%5 := by decide +kernel

private theorem check016_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 2*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 2 j%5 := by decide +kernel

private theorem check016_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 3*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 3 j%5 := by decide +kernel

private theorem check016_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 4*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 4 j%5 := by decide +kernel

private theorem check016_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 5*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 5 j%5 := by decide +kernel

private theorem check016_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 6*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 6 j%5 := by decide +kernel

private theorem check016_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 7*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 7 j%5 := by decide +kernel

private theorem check016_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 8*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 8 j%5 := by decide +kernel

private theorem check016_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 9*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 9 j%5 := by decide +kernel

private theorem check016_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 10*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 10 j%5 := by decide +kernel

private theorem check016_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 11*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 11 j%5 := by decide +kernel

private theorem check016_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 12*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 12 j%5 := by decide +kernel

private theorem check016_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 13*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 13 j%5 := by decide +kernel

theorem checks016 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode i*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check016_00 j
  · exact check016_01 j
  · exact check016_02 j
  · exact check016_03 j
  · exact check016_04 j
  · exact check016_05 j
  · exact check016_06 j
  · exact check016_07 j
  · exact check016_08 j
  · exact check016_09 j
  · exact check016_10 j
  · exact check016_11 j
  · exact check016_12 j
  · exact check016_13 j

theorem matrix_node016 : (node016 A B)=CFSGJankoTwoSelectedCaches02.C016_data.matrix 5 := by
  change (node015 A B)*(node015 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches02.C015_data CFSGJankoTwoSelectedCaches02.C015_data CFSGJankoTwoSelectedCaches02.C016_data
    CFSGJankoTwoSelectedProducts01.matrix_node015 CFSGJankoTwoSelectedProducts01.matrix_node015 (by decide : 14*(5-1)^2 < 256) checks016

private theorem check017_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 0*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 0 j%5 := by decide +kernel

private theorem check017_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 1*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 1 j%5 := by decide +kernel

private theorem check017_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 2*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 2 j%5 := by decide +kernel

private theorem check017_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 3*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 3 j%5 := by decide +kernel

private theorem check017_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 4*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 4 j%5 := by decide +kernel

private theorem check017_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 5*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 5 j%5 := by decide +kernel

private theorem check017_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 6*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 6 j%5 := by decide +kernel

private theorem check017_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 7*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 7 j%5 := by decide +kernel

private theorem check017_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 8*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 8 j%5 := by decide +kernel

private theorem check017_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 9*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 9 j%5 := by decide +kernel

private theorem check017_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 10*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 10 j%5 := by decide +kernel

private theorem check017_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 11*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 11 j%5 := by decide +kernel

private theorem check017_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 12*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 12 j%5 := by decide +kernel

private theorem check017_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 13*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit 13 j%5 := by decide +kernel

theorem checks017 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode i*CFSGJankoTwoSelectedCaches02.C016_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C017_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check017_00 j
  · exact check017_01 j
  · exact check017_02 j
  · exact check017_03 j
  · exact check017_04 j
  · exact check017_05 j
  · exact check017_06 j
  · exact check017_07 j
  · exact check017_08 j
  · exact check017_09 j
  · exact check017_10 j
  · exact check017_11 j
  · exact check017_12 j
  · exact check017_13 j

theorem matrix_node017 : (node017 A B)=CFSGJankoTwoSelectedCaches02.C017_data.matrix 5 := by
  change (node015 A B)*(node016 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches02.C015_data CFSGJankoTwoSelectedCaches02.C016_data CFSGJankoTwoSelectedCaches02.C017_data
    CFSGJankoTwoSelectedProducts01.matrix_node015 CFSGJankoTwoSelectedProducts01.matrix_node016 (by decide : 14*(5-1)^2 < 256) checks017

private theorem check018_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 0 j%5 := by decide +kernel

private theorem check018_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 1 j%5 := by decide +kernel

private theorem check018_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 2 j%5 := by decide +kernel

private theorem check018_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 3 j%5 := by decide +kernel

private theorem check018_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 4 j%5 := by decide +kernel

private theorem check018_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 5 j%5 := by decide +kernel

private theorem check018_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 6 j%5 := by decide +kernel

private theorem check018_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 7 j%5 := by decide +kernel

private theorem check018_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 8 j%5 := by decide +kernel

private theorem check018_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 9 j%5 := by decide +kernel

private theorem check018_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 10 j%5 := by decide +kernel

private theorem check018_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 11 j%5 := by decide +kernel

private theorem check018_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 12 j%5 := by decide +kernel

private theorem check018_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit 13 j%5 := by decide +kernel

theorem checks018 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C017_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C018_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check018_00 j
  · exact check018_01 j
  · exact check018_02 j
  · exact check018_03 j
  · exact check018_04 j
  · exact check018_05 j
  · exact check018_06 j
  · exact check018_07 j
  · exact check018_08 j
  · exact check018_09 j
  · exact check018_10 j
  · exact check018_11 j
  · exact check018_12 j
  · exact check018_13 j

theorem matrix_node018 : (node018 A B)=CFSGJankoTwoSelectedCaches02.C018_data.matrix 5 := by
  change (node017 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches02.C017_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches02.C018_data
    CFSGJankoTwoSelectedProducts01.matrix_node017 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks018

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts01

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts02
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check019_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 0*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 0 j%5 := by decide +kernel

private theorem check019_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 1*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 1 j%5 := by decide +kernel

private theorem check019_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 2*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 2 j%5 := by decide +kernel

private theorem check019_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 3*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 3 j%5 := by decide +kernel

private theorem check019_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 4*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 4 j%5 := by decide +kernel

private theorem check019_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 5*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 5 j%5 := by decide +kernel

private theorem check019_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 6*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 6 j%5 := by decide +kernel

private theorem check019_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 7*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 7 j%5 := by decide +kernel

private theorem check019_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 8*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 8 j%5 := by decide +kernel

private theorem check019_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 9*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 9 j%5 := by decide +kernel

private theorem check019_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 10*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 10 j%5 := by decide +kernel

private theorem check019_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 11*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 11 j%5 := by decide +kernel

private theorem check019_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 12*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 12 j%5 := by decide +kernel

private theorem check019_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode 13*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit 13 j%5 := by decide +kernel

theorem checks019 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C018_rowCode i*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C019_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check019_00 j
  · exact check019_01 j
  · exact check019_02 j
  · exact check019_03 j
  · exact check019_04 j
  · exact check019_05 j
  · exact check019_06 j
  · exact check019_07 j
  · exact check019_08 j
  · exact check019_09 j
  · exact check019_10 j
  · exact check019_11 j
  · exact check019_12 j
  · exact check019_13 j

theorem matrix_node019 : (node019 A B)=CFSGJankoTwoSelectedCaches02.C019_data.matrix 5 := by
  change (node018 A B)*(node015 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches02.C018_data CFSGJankoTwoSelectedCaches02.C015_data CFSGJankoTwoSelectedCaches02.C019_data
    CFSGJankoTwoSelectedProducts01.matrix_node018 CFSGJankoTwoSelectedProducts01.matrix_node015 (by decide : 14*(5-1)^2 < 256) checks019

private theorem check020_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 0 j%5 := by decide +kernel

private theorem check020_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 1 j%5 := by decide +kernel

private theorem check020_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 2 j%5 := by decide +kernel

private theorem check020_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 3 j%5 := by decide +kernel

private theorem check020_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 4 j%5 := by decide +kernel

private theorem check020_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 5 j%5 := by decide +kernel

private theorem check020_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 6 j%5 := by decide +kernel

private theorem check020_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 7 j%5 := by decide +kernel

private theorem check020_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 8 j%5 := by decide +kernel

private theorem check020_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 9 j%5 := by decide +kernel

private theorem check020_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 10 j%5 := by decide +kernel

private theorem check020_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 11 j%5 := by decide +kernel

private theorem check020_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 12 j%5 := by decide +kernel

private theorem check020_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit 13 j%5 := by decide +kernel

theorem checks020 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C019_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C020_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check020_00 j
  · exact check020_01 j
  · exact check020_02 j
  · exact check020_03 j
  · exact check020_04 j
  · exact check020_05 j
  · exact check020_06 j
  · exact check020_07 j
  · exact check020_08 j
  · exact check020_09 j
  · exact check020_10 j
  · exact check020_11 j
  · exact check020_12 j
  · exact check020_13 j

theorem matrix_node020 : (node020 A B)=CFSGJankoTwoSelectedCaches02.C020_data.matrix 5 := by
  change (node019 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches02.C019_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches02.C020_data
    CFSGJankoTwoSelectedProducts02.matrix_node019 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks020

private theorem check021_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 0*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 0 j%5 := by decide +kernel

private theorem check021_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 1*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 1 j%5 := by decide +kernel

private theorem check021_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 2*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 2 j%5 := by decide +kernel

private theorem check021_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 3*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 3 j%5 := by decide +kernel

private theorem check021_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 4*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 4 j%5 := by decide +kernel

private theorem check021_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 5*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 5 j%5 := by decide +kernel

private theorem check021_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 6*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 6 j%5 := by decide +kernel

private theorem check021_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 7*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 7 j%5 := by decide +kernel

private theorem check021_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 8*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 8 j%5 := by decide +kernel

private theorem check021_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 9*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 9 j%5 := by decide +kernel

private theorem check021_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 10*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 10 j%5 := by decide +kernel

private theorem check021_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 11*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 11 j%5 := by decide +kernel

private theorem check021_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 12*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 12 j%5 := by decide +kernel

private theorem check021_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode 13*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit 13 j%5 := by decide +kernel

theorem checks021 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C020_rowCode i*CFSGJankoTwoSelectedCaches02.C017_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C021_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check021_00 j
  · exact check021_01 j
  · exact check021_02 j
  · exact check021_03 j
  · exact check021_04 j
  · exact check021_05 j
  · exact check021_06 j
  · exact check021_07 j
  · exact check021_08 j
  · exact check021_09 j
  · exact check021_10 j
  · exact check021_11 j
  · exact check021_12 j
  · exact check021_13 j

theorem matrix_node021 : (node021 A B)=CFSGJankoTwoSelectedCaches03.C021_data.matrix 5 := by
  change (node020 A B)*(node017 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches02.C020_data CFSGJankoTwoSelectedCaches02.C017_data CFSGJankoTwoSelectedCaches03.C021_data
    CFSGJankoTwoSelectedProducts02.matrix_node020 CFSGJankoTwoSelectedProducts01.matrix_node017 (by decide : 14*(5-1)^2 < 256) checks021

private theorem check022_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 0*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 0 j%5 := by decide +kernel

private theorem check022_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 1*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 1 j%5 := by decide +kernel

private theorem check022_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 2*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 2 j%5 := by decide +kernel

private theorem check022_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 3*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 3 j%5 := by decide +kernel

private theorem check022_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 4*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 4 j%5 := by decide +kernel

private theorem check022_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 5*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 5 j%5 := by decide +kernel

private theorem check022_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 6*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 6 j%5 := by decide +kernel

private theorem check022_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 7*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 7 j%5 := by decide +kernel

private theorem check022_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 8*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 8 j%5 := by decide +kernel

private theorem check022_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 9*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 9 j%5 := by decide +kernel

private theorem check022_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 10*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 10 j%5 := by decide +kernel

private theorem check022_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 11*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 11 j%5 := by decide +kernel

private theorem check022_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 12*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 12 j%5 := by decide +kernel

private theorem check022_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 13*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit 13 j%5 := by decide +kernel

theorem checks022 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode i*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C022_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check022_00 j
  · exact check022_01 j
  · exact check022_02 j
  · exact check022_03 j
  · exact check022_04 j
  · exact check022_05 j
  · exact check022_06 j
  · exact check022_07 j
  · exact check022_08 j
  · exact check022_09 j
  · exact check022_10 j
  · exact check022_11 j
  · exact check022_12 j
  · exact check022_13 j

theorem matrix_node022 : (node022 A B)=CFSGJankoTwoSelectedCaches03.C022_data.matrix 5 := by
  change (node000 A B)*(node015 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches02.C015_data CFSGJankoTwoSelectedCaches03.C022_data
    CFSGJankoTwoSelectedBaseCaches.A_source_binding CFSGJankoTwoSelectedProducts01.matrix_node015 (by decide : 14*(5-1)^2 < 256) checks022

private theorem check023_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 0 j%5 := by decide +kernel

private theorem check023_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 1 j%5 := by decide +kernel

private theorem check023_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 2 j%5 := by decide +kernel

private theorem check023_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 3 j%5 := by decide +kernel

private theorem check023_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 4 j%5 := by decide +kernel

private theorem check023_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 5 j%5 := by decide +kernel

private theorem check023_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 6 j%5 := by decide +kernel

private theorem check023_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 7 j%5 := by decide +kernel

private theorem check023_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 8 j%5 := by decide +kernel

private theorem check023_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 9 j%5 := by decide +kernel

private theorem check023_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 10 j%5 := by decide +kernel

private theorem check023_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 11 j%5 := by decide +kernel

private theorem check023_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 12 j%5 := by decide +kernel

private theorem check023_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit 13 j%5 := by decide +kernel

theorem checks023 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C022_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C023_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check023_00 j
  · exact check023_01 j
  · exact check023_02 j
  · exact check023_03 j
  · exact check023_04 j
  · exact check023_05 j
  · exact check023_06 j
  · exact check023_07 j
  · exact check023_08 j
  · exact check023_09 j
  · exact check023_10 j
  · exact check023_11 j
  · exact check023_12 j
  · exact check023_13 j

theorem matrix_node023 : (node023 A B)=CFSGJankoTwoSelectedCaches03.C023_data.matrix 5 := by
  change (node022 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C022_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches03.C023_data
    CFSGJankoTwoSelectedProducts02.matrix_node022 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks023

private theorem check024_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 0*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 0 j%5 := by decide +kernel

private theorem check024_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 1*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 1 j%5 := by decide +kernel

private theorem check024_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 2*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 2 j%5 := by decide +kernel

private theorem check024_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 3*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 3 j%5 := by decide +kernel

private theorem check024_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 4*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 4 j%5 := by decide +kernel

private theorem check024_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 5*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 5 j%5 := by decide +kernel

private theorem check024_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 6*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 6 j%5 := by decide +kernel

private theorem check024_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 7*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 7 j%5 := by decide +kernel

private theorem check024_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 8*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 8 j%5 := by decide +kernel

private theorem check024_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 9*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 9 j%5 := by decide +kernel

private theorem check024_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 10*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 10 j%5 := by decide +kernel

private theorem check024_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 11*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 11 j%5 := by decide +kernel

private theorem check024_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 12*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 12 j%5 := by decide +kernel

private theorem check024_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode 13*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit 13 j%5 := by decide +kernel

theorem checks024 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C023_rowCode i*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C024_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check024_00 j
  · exact check024_01 j
  · exact check024_02 j
  · exact check024_03 j
  · exact check024_04 j
  · exact check024_05 j
  · exact check024_06 j
  · exact check024_07 j
  · exact check024_08 j
  · exact check024_09 j
  · exact check024_10 j
  · exact check024_11 j
  · exact check024_12 j
  · exact check024_13 j

theorem matrix_node024 : (node024 A B)=CFSGJankoTwoSelectedCaches03.C024_data.matrix 5 := by
  change (node023 A B)*(node015 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C023_data CFSGJankoTwoSelectedCaches02.C015_data CFSGJankoTwoSelectedCaches03.C024_data
    CFSGJankoTwoSelectedProducts02.matrix_node023 CFSGJankoTwoSelectedProducts01.matrix_node015 (by decide : 14*(5-1)^2 < 256) checks024

private theorem check025_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 0 j%5 := by decide +kernel

private theorem check025_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 1 j%5 := by decide +kernel

private theorem check025_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 2 j%5 := by decide +kernel

private theorem check025_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 3 j%5 := by decide +kernel

private theorem check025_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 4 j%5 := by decide +kernel

private theorem check025_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 5 j%5 := by decide +kernel

private theorem check025_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 6 j%5 := by decide +kernel

private theorem check025_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 7 j%5 := by decide +kernel

private theorem check025_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 8 j%5 := by decide +kernel

private theorem check025_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 9 j%5 := by decide +kernel

private theorem check025_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 10 j%5 := by decide +kernel

private theorem check025_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 11 j%5 := by decide +kernel

private theorem check025_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 12 j%5 := by decide +kernel

private theorem check025_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit 13 j%5 := by decide +kernel

theorem checks025 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C024_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C025_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check025_00 j
  · exact check025_01 j
  · exact check025_02 j
  · exact check025_03 j
  · exact check025_04 j
  · exact check025_05 j
  · exact check025_06 j
  · exact check025_07 j
  · exact check025_08 j
  · exact check025_09 j
  · exact check025_10 j
  · exact check025_11 j
  · exact check025_12 j
  · exact check025_13 j

theorem matrix_node025 : (node025 A B)=CFSGJankoTwoSelectedCaches03.C025_data.matrix 5 := by
  change (node024 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C024_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches03.C025_data
    CFSGJankoTwoSelectedProducts02.matrix_node024 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks025

private theorem check026_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 0*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 0 j%5 := by decide +kernel

private theorem check026_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 1*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 1 j%5 := by decide +kernel

private theorem check026_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 2*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 2 j%5 := by decide +kernel

private theorem check026_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 3*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 3 j%5 := by decide +kernel

private theorem check026_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 4*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 4 j%5 := by decide +kernel

private theorem check026_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 5*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 5 j%5 := by decide +kernel

private theorem check026_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 6*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 6 j%5 := by decide +kernel

private theorem check026_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 7*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 7 j%5 := by decide +kernel

private theorem check026_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 8*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 8 j%5 := by decide +kernel

private theorem check026_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 9*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 9 j%5 := by decide +kernel

private theorem check026_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 10*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 10 j%5 := by decide +kernel

private theorem check026_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 11*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 11 j%5 := by decide +kernel

private theorem check026_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 12*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 12 j%5 := by decide +kernel

private theorem check026_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode 13*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit 13 j%5 := by decide +kernel

theorem checks026 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C025_rowCode i*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches03.C026_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check026_00 j
  · exact check026_01 j
  · exact check026_02 j
  · exact check026_03 j
  · exact check026_04 j
  · exact check026_05 j
  · exact check026_06 j
  · exact check026_07 j
  · exact check026_08 j
  · exact check026_09 j
  · exact check026_10 j
  · exact check026_11 j
  · exact check026_12 j
  · exact check026_13 j

theorem matrix_node026 : (node026 A B)=CFSGJankoTwoSelectedCaches03.C026_data.matrix 5 := by
  change (node025 A B)*(node015 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C025_data CFSGJankoTwoSelectedCaches02.C015_data CFSGJankoTwoSelectedCaches03.C026_data
    CFSGJankoTwoSelectedProducts02.matrix_node025 CFSGJankoTwoSelectedProducts01.matrix_node015 (by decide : 14*(5-1)^2 < 256) checks026

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts02

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts03
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check027_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 0 j%5 := by decide +kernel

private theorem check027_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 1 j%5 := by decide +kernel

private theorem check027_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 2 j%5 := by decide +kernel

private theorem check027_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 3 j%5 := by decide +kernel

private theorem check027_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 4 j%5 := by decide +kernel

private theorem check027_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 5 j%5 := by decide +kernel

private theorem check027_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 6 j%5 := by decide +kernel

private theorem check027_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 7 j%5 := by decide +kernel

private theorem check027_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 8 j%5 := by decide +kernel

private theorem check027_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 9 j%5 := by decide +kernel

private theorem check027_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 10 j%5 := by decide +kernel

private theorem check027_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 11 j%5 := by decide +kernel

private theorem check027_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 12 j%5 := by decide +kernel

private theorem check027_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit 13 j%5 := by decide +kernel

theorem checks027 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C026_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C027_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check027_00 j
  · exact check027_01 j
  · exact check027_02 j
  · exact check027_03 j
  · exact check027_04 j
  · exact check027_05 j
  · exact check027_06 j
  · exact check027_07 j
  · exact check027_08 j
  · exact check027_09 j
  · exact check027_10 j
  · exact check027_11 j
  · exact check027_12 j
  · exact check027_13 j

theorem matrix_node027 : (node027 A B)=CFSGJankoTwoSelectedCaches04.C027_data.matrix 5 := by
  change (node026 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C026_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches04.C027_data
    CFSGJankoTwoSelectedProducts02.matrix_node026 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks027

private theorem check028_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 0*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 0 j%5 := by decide +kernel

private theorem check028_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 1*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 1 j%5 := by decide +kernel

private theorem check028_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 2*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 2 j%5 := by decide +kernel

private theorem check028_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 3*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 3 j%5 := by decide +kernel

private theorem check028_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 4*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 4 j%5 := by decide +kernel

private theorem check028_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 5*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 5 j%5 := by decide +kernel

private theorem check028_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 6*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 6 j%5 := by decide +kernel

private theorem check028_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 7*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 7 j%5 := by decide +kernel

private theorem check028_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 8*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 8 j%5 := by decide +kernel

private theorem check028_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 9*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 9 j%5 := by decide +kernel

private theorem check028_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 10*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 10 j%5 := by decide +kernel

private theorem check028_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 11*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 11 j%5 := by decide +kernel

private theorem check028_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 12*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 12 j%5 := by decide +kernel

private theorem check028_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode 13*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit 13 j%5 := by decide +kernel

theorem checks028 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C015_rowCode i*CFSGJankoTwoSelectedCaches02.C015_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches02.C016_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check028_00 j
  · exact check028_01 j
  · exact check028_02 j
  · exact check028_03 j
  · exact check028_04 j
  · exact check028_05 j
  · exact check028_06 j
  · exact check028_07 j
  · exact check028_08 j
  · exact check028_09 j
  · exact check028_10 j
  · exact check028_11 j
  · exact check028_12 j
  · exact check028_13 j

theorem matrix_node028 : (node028 A B)=CFSGJankoTwoSelectedCaches02.C016_data.matrix 5 := by
  change (node015 A B)*(node015 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches02.C015_data CFSGJankoTwoSelectedCaches02.C015_data CFSGJankoTwoSelectedCaches02.C016_data
    CFSGJankoTwoSelectedProducts01.matrix_node015 CFSGJankoTwoSelectedProducts01.matrix_node015 (by decide : 14*(5-1)^2 < 256) checks028

private theorem check029_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 0 j%5 := by decide +kernel

private theorem check029_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 1 j%5 := by decide +kernel

private theorem check029_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 2 j%5 := by decide +kernel

private theorem check029_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 3 j%5 := by decide +kernel

private theorem check029_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 4 j%5 := by decide +kernel

private theorem check029_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 5 j%5 := by decide +kernel

private theorem check029_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 6 j%5 := by decide +kernel

private theorem check029_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 7 j%5 := by decide +kernel

private theorem check029_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 8 j%5 := by decide +kernel

private theorem check029_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 9 j%5 := by decide +kernel

private theorem check029_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 10 j%5 := by decide +kernel

private theorem check029_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 11 j%5 := by decide +kernel

private theorem check029_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 12 j%5 := by decide +kernel

private theorem check029_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit 13 j%5 := by decide +kernel

theorem checks029 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches02.C016_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C029_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check029_00 j
  · exact check029_01 j
  · exact check029_02 j
  · exact check029_03 j
  · exact check029_04 j
  · exact check029_05 j
  · exact check029_06 j
  · exact check029_07 j
  · exact check029_08 j
  · exact check029_09 j
  · exact check029_10 j
  · exact check029_11 j
  · exact check029_12 j
  · exact check029_13 j

theorem matrix_node029 : (node029 A B)=CFSGJankoTwoSelectedCaches04.C029_data.matrix 5 := by
  change (node028 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches02.C016_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches04.C029_data
    CFSGJankoTwoSelectedProducts03.matrix_node028 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks029

private theorem check030_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 0*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 0 j%5 := by decide +kernel

private theorem check030_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 1*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 1 j%5 := by decide +kernel

private theorem check030_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 2*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 2 j%5 := by decide +kernel

private theorem check030_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 3*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 3 j%5 := by decide +kernel

private theorem check030_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 4*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 4 j%5 := by decide +kernel

private theorem check030_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 5*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 5 j%5 := by decide +kernel

private theorem check030_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 6*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 6 j%5 := by decide +kernel

private theorem check030_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 7*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 7 j%5 := by decide +kernel

private theorem check030_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 8*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 8 j%5 := by decide +kernel

private theorem check030_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 9*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 9 j%5 := by decide +kernel

private theorem check030_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 10*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 10 j%5 := by decide +kernel

private theorem check030_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 11*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 11 j%5 := by decide +kernel

private theorem check030_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 12*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 12 j%5 := by decide +kernel

private theorem check030_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 13*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 13 j%5 := by decide +kernel

theorem checks030 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode i*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check030_00 j
  · exact check030_01 j
  · exact check030_02 j
  · exact check030_03 j
  · exact check030_04 j
  · exact check030_05 j
  · exact check030_06 j
  · exact check030_07 j
  · exact check030_08 j
  · exact check030_09 j
  · exact check030_10 j
  · exact check030_11 j
  · exact check030_12 j
  · exact check030_13 j

theorem matrix_node030 : (node030 A B)=CFSGJankoTwoSelectedCaches04.C030_data.matrix 5 := by
  change (node021 A B)*(node021 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches04.C030_data
    CFSGJankoTwoSelectedProducts02.matrix_node021 CFSGJankoTwoSelectedProducts02.matrix_node021 (by decide : 14*(5-1)^2 < 256) checks030

private theorem check031_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 0*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 0 j%5 := by decide +kernel

private theorem check031_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 1*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 1 j%5 := by decide +kernel

private theorem check031_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 2*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 2 j%5 := by decide +kernel

private theorem check031_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 3*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 3 j%5 := by decide +kernel

private theorem check031_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 4*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 4 j%5 := by decide +kernel

private theorem check031_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 5*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 5 j%5 := by decide +kernel

private theorem check031_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 6*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 6 j%5 := by decide +kernel

private theorem check031_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 7*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 7 j%5 := by decide +kernel

private theorem check031_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 8*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 8 j%5 := by decide +kernel

private theorem check031_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 9*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 9 j%5 := by decide +kernel

private theorem check031_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 10*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 10 j%5 := by decide +kernel

private theorem check031_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 11*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 11 j%5 := by decide +kernel

private theorem check031_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 12*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 12 j%5 := by decide +kernel

private theorem check031_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 13*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 13 j%5 := by decide +kernel

theorem checks031 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode i*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check031_00 j
  · exact check031_01 j
  · exact check031_02 j
  · exact check031_03 j
  · exact check031_04 j
  · exact check031_05 j
  · exact check031_06 j
  · exact check031_07 j
  · exact check031_08 j
  · exact check031_09 j
  · exact check031_10 j
  · exact check031_11 j
  · exact check031_12 j
  · exact check031_13 j

theorem matrix_node031 : (node031 A B)=CFSGJankoTwoSelectedCaches04.C031_data.matrix 5 := by
  change (node027 A B)*(node027 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches04.C031_data
    CFSGJankoTwoSelectedProducts03.matrix_node027 CFSGJankoTwoSelectedProducts03.matrix_node027 (by decide : 14*(5-1)^2 < 256) checks031

private theorem check032_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 0*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 0 j%5 := by decide +kernel

private theorem check032_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 1*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 1 j%5 := by decide +kernel

private theorem check032_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 2*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 2 j%5 := by decide +kernel

private theorem check032_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 3*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 3 j%5 := by decide +kernel

private theorem check032_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 4*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 4 j%5 := by decide +kernel

private theorem check032_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 5*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 5 j%5 := by decide +kernel

private theorem check032_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 6*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 6 j%5 := by decide +kernel

private theorem check032_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 7*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 7 j%5 := by decide +kernel

private theorem check032_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 8*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 8 j%5 := by decide +kernel

private theorem check032_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 9*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 9 j%5 := by decide +kernel

private theorem check032_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 10*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 10 j%5 := by decide +kernel

private theorem check032_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 11*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 11 j%5 := by decide +kernel

private theorem check032_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 12*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 12 j%5 := by decide +kernel

private theorem check032_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 13*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 13 j%5 := by decide +kernel

theorem checks032 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode i*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check032_00 j
  · exact check032_01 j
  · exact check032_02 j
  · exact check032_03 j
  · exact check032_04 j
  · exact check032_05 j
  · exact check032_06 j
  · exact check032_07 j
  · exact check032_08 j
  · exact check032_09 j
  · exact check032_10 j
  · exact check032_11 j
  · exact check032_12 j
  · exact check032_13 j

theorem matrix_node032 : (node032 A B)=CFSGJankoTwoSelectedCaches04.C032_data.matrix 5 := by
  change (node021 A B)*(node027 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches04.C032_data
    CFSGJankoTwoSelectedProducts02.matrix_node021 CFSGJankoTwoSelectedProducts03.matrix_node027 (by decide : 14*(5-1)^2 < 256) checks032

private theorem check033_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 0*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 0 j%5 := by decide +kernel

private theorem check033_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 1*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 1 j%5 := by decide +kernel

private theorem check033_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 2*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 2 j%5 := by decide +kernel

private theorem check033_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 3*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 3 j%5 := by decide +kernel

private theorem check033_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 4*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 4 j%5 := by decide +kernel

private theorem check033_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 5*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 5 j%5 := by decide +kernel

private theorem check033_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 6*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 6 j%5 := by decide +kernel

private theorem check033_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 7*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 7 j%5 := by decide +kernel

private theorem check033_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 8*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 8 j%5 := by decide +kernel

private theorem check033_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 9*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 9 j%5 := by decide +kernel

private theorem check033_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 10*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 10 j%5 := by decide +kernel

private theorem check033_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 11*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 11 j%5 := by decide +kernel

private theorem check033_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 12*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 12 j%5 := by decide +kernel

private theorem check033_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 13*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit 13 j%5 := by decide +kernel

theorem checks033 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode i*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C033_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check033_00 j
  · exact check033_01 j
  · exact check033_02 j
  · exact check033_03 j
  · exact check033_04 j
  · exact check033_05 j
  · exact check033_06 j
  · exact check033_07 j
  · exact check033_08 j
  · exact check033_09 j
  · exact check033_10 j
  · exact check033_11 j
  · exact check033_12 j
  · exact check033_13 j

theorem matrix_node033 : (node033 A B)=CFSGJankoTwoSelectedCaches04.C033_data.matrix 5 := by
  change (node032 A B)*(node030 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C032_data CFSGJankoTwoSelectedCaches04.C030_data CFSGJankoTwoSelectedCaches04.C033_data
    CFSGJankoTwoSelectedProducts03.matrix_node032 CFSGJankoTwoSelectedProducts03.matrix_node030 (by decide : 14*(5-1)^2 < 256) checks033

private theorem check034_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 0*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 0 j%5 := by decide +kernel

private theorem check034_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 1*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 1 j%5 := by decide +kernel

private theorem check034_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 2*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 2 j%5 := by decide +kernel

private theorem check034_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 3*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 3 j%5 := by decide +kernel

private theorem check034_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 4*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 4 j%5 := by decide +kernel

private theorem check034_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 5*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 5 j%5 := by decide +kernel

private theorem check034_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 6*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 6 j%5 := by decide +kernel

private theorem check034_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 7*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 7 j%5 := by decide +kernel

private theorem check034_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 8*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 8 j%5 := by decide +kernel

private theorem check034_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 9*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 9 j%5 := by decide +kernel

private theorem check034_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 10*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 10 j%5 := by decide +kernel

private theorem check034_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 11*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 11 j%5 := by decide +kernel

private theorem check034_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 12*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 12 j%5 := by decide +kernel

private theorem check034_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode 13*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 13 j%5 := by decide +kernel

theorem checks034 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C033_rowCode i*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check034_00 j
  · exact check034_01 j
  · exact check034_02 j
  · exact check034_03 j
  · exact check034_04 j
  · exact check034_05 j
  · exact check034_06 j
  · exact check034_07 j
  · exact check034_08 j
  · exact check034_09 j
  · exact check034_10 j
  · exact check034_11 j
  · exact check034_12 j
  · exact check034_13 j

theorem matrix_node034 : (node034 A B)=CFSGJankoTwoSelectedCaches05.C034_data.matrix 5 := by
  change (node033 A B)*(node031 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C033_data CFSGJankoTwoSelectedCaches04.C031_data CFSGJankoTwoSelectedCaches05.C034_data
    CFSGJankoTwoSelectedProducts03.matrix_node033 CFSGJankoTwoSelectedProducts03.matrix_node031 (by decide : 14*(5-1)^2 < 256) checks034

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts03

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts04
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check035_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 0*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 0 j%5 := by decide +kernel

private theorem check035_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 1*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 1 j%5 := by decide +kernel

private theorem check035_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 2*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 2 j%5 := by decide +kernel

private theorem check035_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 3*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 3 j%5 := by decide +kernel

private theorem check035_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 4*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 4 j%5 := by decide +kernel

private theorem check035_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 5*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 5 j%5 := by decide +kernel

private theorem check035_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 6*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 6 j%5 := by decide +kernel

private theorem check035_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 7*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 7 j%5 := by decide +kernel

private theorem check035_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 8*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 8 j%5 := by decide +kernel

private theorem check035_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 9*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 9 j%5 := by decide +kernel

private theorem check035_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 10*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 10 j%5 := by decide +kernel

private theorem check035_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 11*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 11 j%5 := by decide +kernel

private theorem check035_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 12*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 12 j%5 := by decide +kernel

private theorem check035_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 13*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit 13 j%5 := by decide +kernel

theorem checks035 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode i*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C035_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check035_00 j
  · exact check035_01 j
  · exact check035_02 j
  · exact check035_03 j
  · exact check035_04 j
  · exact check035_05 j
  · exact check035_06 j
  · exact check035_07 j
  · exact check035_08 j
  · exact check035_09 j
  · exact check035_10 j
  · exact check035_11 j
  · exact check035_12 j
  · exact check035_13 j

theorem matrix_node035 : (node035 A B)=CFSGJankoTwoSelectedCaches05.C035_data.matrix 5 := by
  change (node034 A B)*(node034 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches05.C034_data CFSGJankoTwoSelectedCaches05.C034_data CFSGJankoTwoSelectedCaches05.C035_data
    CFSGJankoTwoSelectedProducts03.matrix_node034 CFSGJankoTwoSelectedProducts03.matrix_node034 (by decide : 14*(5-1)^2 < 256) checks035

private theorem check036_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 0*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 0 j%5 := by decide +kernel

private theorem check036_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 1*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 1 j%5 := by decide +kernel

private theorem check036_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 2*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 2 j%5 := by decide +kernel

private theorem check036_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 3*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 3 j%5 := by decide +kernel

private theorem check036_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 4*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 4 j%5 := by decide +kernel

private theorem check036_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 5*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 5 j%5 := by decide +kernel

private theorem check036_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 6*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 6 j%5 := by decide +kernel

private theorem check036_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 7*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 7 j%5 := by decide +kernel

private theorem check036_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 8*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 8 j%5 := by decide +kernel

private theorem check036_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 9*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 9 j%5 := by decide +kernel

private theorem check036_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 10*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 10 j%5 := by decide +kernel

private theorem check036_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 11*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 11 j%5 := by decide +kernel

private theorem check036_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 12*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 12 j%5 := by decide +kernel

private theorem check036_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 13*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 13 j%5 := by decide +kernel

theorem checks036 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode i*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check036_00 j
  · exact check036_01 j
  · exact check036_02 j
  · exact check036_03 j
  · exact check036_04 j
  · exact check036_05 j
  · exact check036_06 j
  · exact check036_07 j
  · exact check036_08 j
  · exact check036_09 j
  · exact check036_10 j
  · exact check036_11 j
  · exact check036_12 j
  · exact check036_13 j

theorem matrix_node036 : (node036 A B)=CFSGJankoTwoSelectedCaches05.C034_data.matrix 5 := by
  change (node035 A B)*(node035 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches05.C034_data
    CFSGJankoTwoSelectedProducts04.matrix_node035 CFSGJankoTwoSelectedProducts04.matrix_node035 (by decide : 14*(5-1)^2 < 256) checks036

private theorem check037_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 0*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 0 j%5 := by decide +kernel

private theorem check037_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 1*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 1 j%5 := by decide +kernel

private theorem check037_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 2*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 2 j%5 := by decide +kernel

private theorem check037_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 3*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 3 j%5 := by decide +kernel

private theorem check037_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 4*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 4 j%5 := by decide +kernel

private theorem check037_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 5*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 5 j%5 := by decide +kernel

private theorem check037_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 6*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 6 j%5 := by decide +kernel

private theorem check037_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 7*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 7 j%5 := by decide +kernel

private theorem check037_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 8*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 8 j%5 := by decide +kernel

private theorem check037_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 9*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 9 j%5 := by decide +kernel

private theorem check037_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 10*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 10 j%5 := by decide +kernel

private theorem check037_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 11*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 11 j%5 := by decide +kernel

private theorem check037_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 12*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 12 j%5 := by decide +kernel

private theorem check037_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 13*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit 13 j%5 := by decide +kernel

theorem checks037 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode i*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C030_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check037_00 j
  · exact check037_01 j
  · exact check037_02 j
  · exact check037_03 j
  · exact check037_04 j
  · exact check037_05 j
  · exact check037_06 j
  · exact check037_07 j
  · exact check037_08 j
  · exact check037_09 j
  · exact check037_10 j
  · exact check037_11 j
  · exact check037_12 j
  · exact check037_13 j

theorem matrix_node037 : (node037 A B)=CFSGJankoTwoSelectedCaches04.C030_data.matrix 5 := by
  change (node021 A B)*(node021 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches04.C030_data
    CFSGJankoTwoSelectedProducts02.matrix_node021 CFSGJankoTwoSelectedProducts02.matrix_node021 (by decide : 14*(5-1)^2 < 256) checks037

private theorem check038_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 0*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 0 j%5 := by decide +kernel

private theorem check038_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 1*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 1 j%5 := by decide +kernel

private theorem check038_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 2*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 2 j%5 := by decide +kernel

private theorem check038_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 3*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 3 j%5 := by decide +kernel

private theorem check038_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 4*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 4 j%5 := by decide +kernel

private theorem check038_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 5*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 5 j%5 := by decide +kernel

private theorem check038_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 6*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 6 j%5 := by decide +kernel

private theorem check038_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 7*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 7 j%5 := by decide +kernel

private theorem check038_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 8*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 8 j%5 := by decide +kernel

private theorem check038_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 9*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 9 j%5 := by decide +kernel

private theorem check038_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 10*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 10 j%5 := by decide +kernel

private theorem check038_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 11*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 11 j%5 := by decide +kernel

private theorem check038_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 12*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 12 j%5 := by decide +kernel

private theorem check038_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 13*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 13 j%5 := by decide +kernel

theorem checks038 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode i*CFSGJankoTwoSelectedCaches04.C030_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check038_00 j
  · exact check038_01 j
  · exact check038_02 j
  · exact check038_03 j
  · exact check038_04 j
  · exact check038_05 j
  · exact check038_06 j
  · exact check038_07 j
  · exact check038_08 j
  · exact check038_09 j
  · exact check038_10 j
  · exact check038_11 j
  · exact check038_12 j
  · exact check038_13 j

theorem matrix_node038 : (node038 A B)=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 := by
  change (node021 A B)*(node037 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches04.C030_data CFSGJankoTwoSelectedBaseCaches.I_data
    CFSGJankoTwoSelectedProducts02.matrix_node021 CFSGJankoTwoSelectedProducts04.matrix_node037 (by decide : 14*(5-1)^2 < 256) checks038

private theorem check039_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 0*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 0 j%5 := by decide +kernel

private theorem check039_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 1*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 1 j%5 := by decide +kernel

private theorem check039_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 2*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 2 j%5 := by decide +kernel

private theorem check039_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 3*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 3 j%5 := by decide +kernel

private theorem check039_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 4*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 4 j%5 := by decide +kernel

private theorem check039_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 5*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 5 j%5 := by decide +kernel

private theorem check039_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 6*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 6 j%5 := by decide +kernel

private theorem check039_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 7*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 7 j%5 := by decide +kernel

private theorem check039_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 8*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 8 j%5 := by decide +kernel

private theorem check039_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 9*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 9 j%5 := by decide +kernel

private theorem check039_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 10*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 10 j%5 := by decide +kernel

private theorem check039_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 11*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 11 j%5 := by decide +kernel

private theorem check039_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 12*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 12 j%5 := by decide +kernel

private theorem check039_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 13*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit 13 j%5 := by decide +kernel

theorem checks039 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode i*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C031_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check039_00 j
  · exact check039_01 j
  · exact check039_02 j
  · exact check039_03 j
  · exact check039_04 j
  · exact check039_05 j
  · exact check039_06 j
  · exact check039_07 j
  · exact check039_08 j
  · exact check039_09 j
  · exact check039_10 j
  · exact check039_11 j
  · exact check039_12 j
  · exact check039_13 j

theorem matrix_node039 : (node039 A B)=CFSGJankoTwoSelectedCaches04.C031_data.matrix 5 := by
  change (node027 A B)*(node027 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches04.C031_data
    CFSGJankoTwoSelectedProducts03.matrix_node027 CFSGJankoTwoSelectedProducts03.matrix_node027 (by decide : 14*(5-1)^2 < 256) checks039

private theorem check040_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 0*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 0 j%5 := by decide +kernel

private theorem check040_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 1*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 1 j%5 := by decide +kernel

private theorem check040_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 2*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 2 j%5 := by decide +kernel

private theorem check040_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 3*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 3 j%5 := by decide +kernel

private theorem check040_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 4*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 4 j%5 := by decide +kernel

private theorem check040_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 5*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 5 j%5 := by decide +kernel

private theorem check040_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 6*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 6 j%5 := by decide +kernel

private theorem check040_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 7*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 7 j%5 := by decide +kernel

private theorem check040_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 8*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 8 j%5 := by decide +kernel

private theorem check040_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 9*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 9 j%5 := by decide +kernel

private theorem check040_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 10*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 10 j%5 := by decide +kernel

private theorem check040_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 11*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 11 j%5 := by decide +kernel

private theorem check040_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 12*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 12 j%5 := by decide +kernel

private theorem check040_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 13*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 13 j%5 := by decide +kernel

theorem checks040 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode i*CFSGJankoTwoSelectedCaches04.C031_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check040_00 j
  · exact check040_01 j
  · exact check040_02 j
  · exact check040_03 j
  · exact check040_04 j
  · exact check040_05 j
  · exact check040_06 j
  · exact check040_07 j
  · exact check040_08 j
  · exact check040_09 j
  · exact check040_10 j
  · exact check040_11 j
  · exact check040_12 j
  · exact check040_13 j

theorem matrix_node040 : (node040 A B)=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 := by
  change (node027 A B)*(node039 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches04.C031_data CFSGJankoTwoSelectedBaseCaches.I_data
    CFSGJankoTwoSelectedProducts03.matrix_node027 CFSGJankoTwoSelectedProducts04.matrix_node039 (by decide : 14*(5-1)^2 < 256) checks040

private theorem check041_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 0*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 0 j%5 := by decide +kernel

private theorem check041_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 1*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 1 j%5 := by decide +kernel

private theorem check041_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 2*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 2 j%5 := by decide +kernel

private theorem check041_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 3*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 3 j%5 := by decide +kernel

private theorem check041_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 4*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 4 j%5 := by decide +kernel

private theorem check041_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 5*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 5 j%5 := by decide +kernel

private theorem check041_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 6*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 6 j%5 := by decide +kernel

private theorem check041_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 7*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 7 j%5 := by decide +kernel

private theorem check041_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 8*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 8 j%5 := by decide +kernel

private theorem check041_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 9*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 9 j%5 := by decide +kernel

private theorem check041_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 10*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 10 j%5 := by decide +kernel

private theorem check041_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 11*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 11 j%5 := by decide +kernel

private theorem check041_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 12*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 12 j%5 := by decide +kernel

private theorem check041_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 13*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit 13 j%5 := by decide +kernel

theorem checks041 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode i*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C034_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check041_00 j
  · exact check041_01 j
  · exact check041_02 j
  · exact check041_03 j
  · exact check041_04 j
  · exact check041_05 j
  · exact check041_06 j
  · exact check041_07 j
  · exact check041_08 j
  · exact check041_09 j
  · exact check041_10 j
  · exact check041_11 j
  · exact check041_12 j
  · exact check041_13 j

theorem matrix_node041 : (node041 A B)=CFSGJankoTwoSelectedCaches05.C034_data.matrix 5 := by
  change (node035 A B)*(node035 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches05.C034_data
    CFSGJankoTwoSelectedProducts04.matrix_node035 CFSGJankoTwoSelectedProducts04.matrix_node035 (by decide : 14*(5-1)^2 < 256) checks041

private theorem check042_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 0*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 0 j%5 := by decide +kernel

private theorem check042_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 1*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 1 j%5 := by decide +kernel

private theorem check042_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 2*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 2 j%5 := by decide +kernel

private theorem check042_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 3*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 3 j%5 := by decide +kernel

private theorem check042_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 4*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 4 j%5 := by decide +kernel

private theorem check042_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 5*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 5 j%5 := by decide +kernel

private theorem check042_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 6*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 6 j%5 := by decide +kernel

private theorem check042_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 7*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 7 j%5 := by decide +kernel

private theorem check042_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 8*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 8 j%5 := by decide +kernel

private theorem check042_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 9*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 9 j%5 := by decide +kernel

private theorem check042_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 10*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 10 j%5 := by decide +kernel

private theorem check042_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 11*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 11 j%5 := by decide +kernel

private theorem check042_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 12*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 12 j%5 := by decide +kernel

private theorem check042_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 13*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 13 j%5 := by decide +kernel

theorem checks042 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode i*CFSGJankoTwoSelectedCaches05.C034_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check042_00 j
  · exact check042_01 j
  · exact check042_02 j
  · exact check042_03 j
  · exact check042_04 j
  · exact check042_05 j
  · exact check042_06 j
  · exact check042_07 j
  · exact check042_08 j
  · exact check042_09 j
  · exact check042_10 j
  · exact check042_11 j
  · exact check042_12 j
  · exact check042_13 j

theorem matrix_node042 : (node042 A B)=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 := by
  change (node035 A B)*(node041 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches05.C034_data CFSGJankoTwoSelectedBaseCaches.I_data
    CFSGJankoTwoSelectedProducts04.matrix_node035 CFSGJankoTwoSelectedProducts04.matrix_node041 (by decide : 14*(5-1)^2 < 256) checks042

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts04

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts05
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check043_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 0*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 0 j%5 := by decide +kernel

private theorem check043_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 1*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 1 j%5 := by decide +kernel

private theorem check043_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 2*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 2 j%5 := by decide +kernel

private theorem check043_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 3*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 3 j%5 := by decide +kernel

private theorem check043_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 4*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 4 j%5 := by decide +kernel

private theorem check043_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 5*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 5 j%5 := by decide +kernel

private theorem check043_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 6*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 6 j%5 := by decide +kernel

private theorem check043_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 7*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 7 j%5 := by decide +kernel

private theorem check043_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 8*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 8 j%5 := by decide +kernel

private theorem check043_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 9*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 9 j%5 := by decide +kernel

private theorem check043_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 10*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 10 j%5 := by decide +kernel

private theorem check043_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 11*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 11 j%5 := by decide +kernel

private theorem check043_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 12*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 12 j%5 := by decide +kernel

private theorem check043_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 13*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 13 j%5 := by decide +kernel

theorem checks043 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode i*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check043_00 j
  · exact check043_01 j
  · exact check043_02 j
  · exact check043_03 j
  · exact check043_04 j
  · exact check043_05 j
  · exact check043_06 j
  · exact check043_07 j
  · exact check043_08 j
  · exact check043_09 j
  · exact check043_10 j
  · exact check043_11 j
  · exact check043_12 j
  · exact check043_13 j

theorem matrix_node043 : (node043 A B)=CFSGJankoTwoSelectedCaches05.C043_data.matrix 5 := by
  change (node021 A B)*(node035 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches05.C043_data
    CFSGJankoTwoSelectedProducts02.matrix_node021 CFSGJankoTwoSelectedProducts04.matrix_node035 (by decide : 14*(5-1)^2 < 256) checks043

private theorem check044_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 0*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 0 j%5 := by decide +kernel

private theorem check044_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 1*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 1 j%5 := by decide +kernel

private theorem check044_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 2*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 2 j%5 := by decide +kernel

private theorem check044_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 3*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 3 j%5 := by decide +kernel

private theorem check044_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 4*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 4 j%5 := by decide +kernel

private theorem check044_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 5*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 5 j%5 := by decide +kernel

private theorem check044_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 6*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 6 j%5 := by decide +kernel

private theorem check044_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 7*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 7 j%5 := by decide +kernel

private theorem check044_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 8*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 8 j%5 := by decide +kernel

private theorem check044_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 9*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 9 j%5 := by decide +kernel

private theorem check044_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 10*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 10 j%5 := by decide +kernel

private theorem check044_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 11*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 11 j%5 := by decide +kernel

private theorem check044_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 12*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 12 j%5 := by decide +kernel

private theorem check044_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 13*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit 13 j%5 := by decide +kernel

theorem checks044 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode i*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C043_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check044_00 j
  · exact check044_01 j
  · exact check044_02 j
  · exact check044_03 j
  · exact check044_04 j
  · exact check044_05 j
  · exact check044_06 j
  · exact check044_07 j
  · exact check044_08 j
  · exact check044_09 j
  · exact check044_10 j
  · exact check044_11 j
  · exact check044_12 j
  · exact check044_13 j

theorem matrix_node044 : (node044 A B)=CFSGJankoTwoSelectedCaches05.C043_data.matrix 5 := by
  change (node035 A B)*(node021 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches05.C043_data
    CFSGJankoTwoSelectedProducts04.matrix_node035 CFSGJankoTwoSelectedProducts02.matrix_node021 (by decide : 14*(5-1)^2 < 256) checks044

private theorem check045_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 0*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 0 j%5 := by decide +kernel

private theorem check045_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 1*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 1 j%5 := by decide +kernel

private theorem check045_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 2*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 2 j%5 := by decide +kernel

private theorem check045_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 3*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 3 j%5 := by decide +kernel

private theorem check045_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 4*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 4 j%5 := by decide +kernel

private theorem check045_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 5*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 5 j%5 := by decide +kernel

private theorem check045_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 6*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 6 j%5 := by decide +kernel

private theorem check045_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 7*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 7 j%5 := by decide +kernel

private theorem check045_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 8*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 8 j%5 := by decide +kernel

private theorem check045_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 9*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 9 j%5 := by decide +kernel

private theorem check045_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 10*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 10 j%5 := by decide +kernel

private theorem check045_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 11*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 11 j%5 := by decide +kernel

private theorem check045_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 12*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 12 j%5 := by decide +kernel

private theorem check045_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 13*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 13 j%5 := by decide +kernel

theorem checks045 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode i*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check045_00 j
  · exact check045_01 j
  · exact check045_02 j
  · exact check045_03 j
  · exact check045_04 j
  · exact check045_05 j
  · exact check045_06 j
  · exact check045_07 j
  · exact check045_08 j
  · exact check045_09 j
  · exact check045_10 j
  · exact check045_11 j
  · exact check045_12 j
  · exact check045_13 j

theorem matrix_node045 : (node045 A B)=CFSGJankoTwoSelectedCaches05.C045_data.matrix 5 := by
  change (node027 A B)*(node035 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches05.C045_data
    CFSGJankoTwoSelectedProducts03.matrix_node027 CFSGJankoTwoSelectedProducts04.matrix_node035 (by decide : 14*(5-1)^2 < 256) checks045

private theorem check046_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 0*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 0 j%5 := by decide +kernel

private theorem check046_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 1*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 1 j%5 := by decide +kernel

private theorem check046_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 2*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 2 j%5 := by decide +kernel

private theorem check046_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 3*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 3 j%5 := by decide +kernel

private theorem check046_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 4*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 4 j%5 := by decide +kernel

private theorem check046_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 5*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 5 j%5 := by decide +kernel

private theorem check046_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 6*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 6 j%5 := by decide +kernel

private theorem check046_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 7*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 7 j%5 := by decide +kernel

private theorem check046_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 8*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 8 j%5 := by decide +kernel

private theorem check046_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 9*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 9 j%5 := by decide +kernel

private theorem check046_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 10*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 10 j%5 := by decide +kernel

private theorem check046_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 11*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 11 j%5 := by decide +kernel

private theorem check046_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 12*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 12 j%5 := by decide +kernel

private theorem check046_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode 13*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit 13 j%5 := by decide +kernel

theorem checks046 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C035_rowCode i*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C045_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check046_00 j
  · exact check046_01 j
  · exact check046_02 j
  · exact check046_03 j
  · exact check046_04 j
  · exact check046_05 j
  · exact check046_06 j
  · exact check046_07 j
  · exact check046_08 j
  · exact check046_09 j
  · exact check046_10 j
  · exact check046_11 j
  · exact check046_12 j
  · exact check046_13 j

theorem matrix_node046 : (node046 A B)=CFSGJankoTwoSelectedCaches05.C045_data.matrix 5 := by
  change (node035 A B)*(node027 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches05.C045_data
    CFSGJankoTwoSelectedProducts04.matrix_node035 CFSGJankoTwoSelectedProducts03.matrix_node027 (by decide : 14*(5-1)^2 < 256) checks046

private theorem check047_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 0*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 0 j%5 := by decide +kernel

private theorem check047_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 1*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 1 j%5 := by decide +kernel

private theorem check047_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 2*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 2 j%5 := by decide +kernel

private theorem check047_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 3*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 3 j%5 := by decide +kernel

private theorem check047_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 4*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 4 j%5 := by decide +kernel

private theorem check047_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 5*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 5 j%5 := by decide +kernel

private theorem check047_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 6*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 6 j%5 := by decide +kernel

private theorem check047_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 7*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 7 j%5 := by decide +kernel

private theorem check047_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 8*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 8 j%5 := by decide +kernel

private theorem check047_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 9*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 9 j%5 := by decide +kernel

private theorem check047_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 10*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 10 j%5 := by decide +kernel

private theorem check047_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 11*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 11 j%5 := by decide +kernel

private theorem check047_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 12*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 12 j%5 := by decide +kernel

private theorem check047_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode 13*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 13 j%5 := by decide +kernel

theorem checks047 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C027_rowCode i*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check047_00 j
  · exact check047_01 j
  · exact check047_02 j
  · exact check047_03 j
  · exact check047_04 j
  · exact check047_05 j
  · exact check047_06 j
  · exact check047_07 j
  · exact check047_08 j
  · exact check047_09 j
  · exact check047_10 j
  · exact check047_11 j
  · exact check047_12 j
  · exact check047_13 j

theorem matrix_node047 : (node047 A B)=CFSGJankoTwoSelectedCaches05.C047_data.matrix 5 := by
  change (node027 A B)*(node021 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches05.C047_data
    CFSGJankoTwoSelectedProducts03.matrix_node027 CFSGJankoTwoSelectedProducts02.matrix_node021 (by decide : 14*(5-1)^2 < 256) checks047

private theorem check048_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 0*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 0 j%5 := by decide +kernel

private theorem check048_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 1*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 1 j%5 := by decide +kernel

private theorem check048_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 2*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 2 j%5 := by decide +kernel

private theorem check048_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 3*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 3 j%5 := by decide +kernel

private theorem check048_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 4*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 4 j%5 := by decide +kernel

private theorem check048_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 5*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 5 j%5 := by decide +kernel

private theorem check048_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 6*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 6 j%5 := by decide +kernel

private theorem check048_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 7*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 7 j%5 := by decide +kernel

private theorem check048_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 8*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 8 j%5 := by decide +kernel

private theorem check048_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 9*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 9 j%5 := by decide +kernel

private theorem check048_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 10*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 10 j%5 := by decide +kernel

private theorem check048_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 11*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 11 j%5 := by decide +kernel

private theorem check048_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 12*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 12 j%5 := by decide +kernel

private theorem check048_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 13*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit 13 j%5 := by decide +kernel

theorem checks048 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode i*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches04.C032_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check048_00 j
  · exact check048_01 j
  · exact check048_02 j
  · exact check048_03 j
  · exact check048_04 j
  · exact check048_05 j
  · exact check048_06 j
  · exact check048_07 j
  · exact check048_08 j
  · exact check048_09 j
  · exact check048_10 j
  · exact check048_11 j
  · exact check048_12 j
  · exact check048_13 j

theorem matrix_node048 : (node048 A B)=CFSGJankoTwoSelectedCaches04.C032_data.matrix 5 := by
  change (node021 A B)*(node027 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches04.C032_data
    CFSGJankoTwoSelectedProducts02.matrix_node021 CFSGJankoTwoSelectedProducts03.matrix_node027 (by decide : 14*(5-1)^2 < 256) checks048

private theorem check049_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 0*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 0 j%5 := by decide +kernel

private theorem check049_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 1*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 1 j%5 := by decide +kernel

private theorem check049_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 2*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 2 j%5 := by decide +kernel

private theorem check049_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 3*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 3 j%5 := by decide +kernel

private theorem check049_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 4*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 4 j%5 := by decide +kernel

private theorem check049_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 5*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 5 j%5 := by decide +kernel

private theorem check049_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 6*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 6 j%5 := by decide +kernel

private theorem check049_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 7*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 7 j%5 := by decide +kernel

private theorem check049_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 8*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 8 j%5 := by decide +kernel

private theorem check049_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 9*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 9 j%5 := by decide +kernel

private theorem check049_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 10*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 10 j%5 := by decide +kernel

private theorem check049_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 11*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 11 j%5 := by decide +kernel

private theorem check049_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 12*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 12 j%5 := by decide +kernel

private theorem check049_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode 13*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit 13 j%5 := by decide +kernel

theorem checks049 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C032_rowCode i*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C047_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check049_00 j
  · exact check049_01 j
  · exact check049_02 j
  · exact check049_03 j
  · exact check049_04 j
  · exact check049_05 j
  · exact check049_06 j
  · exact check049_07 j
  · exact check049_08 j
  · exact check049_09 j
  · exact check049_10 j
  · exact check049_11 j
  · exact check049_12 j
  · exact check049_13 j

theorem matrix_node049 : (node049 A B)=CFSGJankoTwoSelectedCaches05.C047_data.matrix 5 := by
  change (node048 A B)*(node035 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C032_data CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches05.C047_data
    CFSGJankoTwoSelectedProducts05.matrix_node048 CFSGJankoTwoSelectedProducts04.matrix_node035 (by decide : 14*(5-1)^2 < 256) checks049

private theorem check050_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 0*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 0 j%5 := by decide +kernel

private theorem check050_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 1*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 1 j%5 := by decide +kernel

private theorem check050_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 2*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 2 j%5 := by decide +kernel

private theorem check050_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 3*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 3 j%5 := by decide +kernel

private theorem check050_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 4*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 4 j%5 := by decide +kernel

private theorem check050_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 5*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 5 j%5 := by decide +kernel

private theorem check050_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 6*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 6 j%5 := by decide +kernel

private theorem check050_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 7*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 7 j%5 := by decide +kernel

private theorem check050_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 8*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 8 j%5 := by decide +kernel

private theorem check050_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 9*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 9 j%5 := by decide +kernel

private theorem check050_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 10*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 10 j%5 := by decide +kernel

private theorem check050_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 11*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 11 j%5 := by decide +kernel

private theorem check050_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 12*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 12 j%5 := by decide +kernel

private theorem check050_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 13*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 13 j%5 := by decide +kernel

theorem checks050 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode i*CFSGJankoTwoSelectedCaches03.C021_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check050_00 j
  · exact check050_01 j
  · exact check050_02 j
  · exact check050_03 j
  · exact check050_04 j
  · exact check050_05 j
  · exact check050_06 j
  · exact check050_07 j
  · exact check050_08 j
  · exact check050_09 j
  · exact check050_10 j
  · exact check050_11 j
  · exact check050_12 j
  · exact check050_13 j

theorem matrix_node050 : (node050 A B)=CFSGJankoTwoSelectedCaches05.C050_data.matrix 5 := by
  change (node029 A B)*(node021 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C029_data CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches05.C050_data
    CFSGJankoTwoSelectedProducts03.matrix_node029 CFSGJankoTwoSelectedProducts02.matrix_node021 (by decide : 14*(5-1)^2 < 256) checks050

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts05

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts06
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check051_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 0*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 0 j%5 := by decide +kernel

private theorem check051_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 1*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 1 j%5 := by decide +kernel

private theorem check051_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 2*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 2 j%5 := by decide +kernel

private theorem check051_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 3*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 3 j%5 := by decide +kernel

private theorem check051_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 4*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 4 j%5 := by decide +kernel

private theorem check051_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 5*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 5 j%5 := by decide +kernel

private theorem check051_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 6*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 6 j%5 := by decide +kernel

private theorem check051_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 7*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 7 j%5 := by decide +kernel

private theorem check051_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 8*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 8 j%5 := by decide +kernel

private theorem check051_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 9*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 9 j%5 := by decide +kernel

private theorem check051_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 10*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 10 j%5 := by decide +kernel

private theorem check051_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 11*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 11 j%5 := by decide +kernel

private theorem check051_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 12*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 12 j%5 := by decide +kernel

private theorem check051_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode 13*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit 13 j%5 := by decide +kernel

theorem checks051 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C030_rowCode i*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C051_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check051_00 j
  · exact check051_01 j
  · exact check051_02 j
  · exact check051_03 j
  · exact check051_04 j
  · exact check051_05 j
  · exact check051_06 j
  · exact check051_07 j
  · exact check051_08 j
  · exact check051_09 j
  · exact check051_10 j
  · exact check051_11 j
  · exact check051_12 j
  · exact check051_13 j

theorem matrix_node051 : (node051 A B)=CFSGJankoTwoSelectedCaches06.C051_data.matrix 5 := by
  change (node030 A B)*(node027 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C030_data CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches06.C051_data
    CFSGJankoTwoSelectedProducts03.matrix_node030 CFSGJankoTwoSelectedProducts03.matrix_node027 (by decide : 14*(5-1)^2 < 256) checks051

private theorem check052_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 0*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 0 j%5 := by decide +kernel

private theorem check052_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 1*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 1 j%5 := by decide +kernel

private theorem check052_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 2*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 2 j%5 := by decide +kernel

private theorem check052_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 3*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 3 j%5 := by decide +kernel

private theorem check052_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 4*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 4 j%5 := by decide +kernel

private theorem check052_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 5*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 5 j%5 := by decide +kernel

private theorem check052_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 6*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 6 j%5 := by decide +kernel

private theorem check052_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 7*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 7 j%5 := by decide +kernel

private theorem check052_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 8*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 8 j%5 := by decide +kernel

private theorem check052_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 9*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 9 j%5 := by decide +kernel

private theorem check052_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 10*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 10 j%5 := by decide +kernel

private theorem check052_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 11*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 11 j%5 := by decide +kernel

private theorem check052_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 12*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 12 j%5 := by decide +kernel

private theorem check052_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode 13*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit 13 j%5 := by decide +kernel

theorem checks052 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C051_rowCode i*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C052_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check052_00 j
  · exact check052_01 j
  · exact check052_02 j
  · exact check052_03 j
  · exact check052_04 j
  · exact check052_05 j
  · exact check052_06 j
  · exact check052_07 j
  · exact check052_08 j
  · exact check052_09 j
  · exact check052_10 j
  · exact check052_11 j
  · exact check052_12 j
  · exact check052_13 j

theorem matrix_node052 : (node052 A B)=CFSGJankoTwoSelectedCaches06.C052_data.matrix 5 := by
  change (node051 A B)*(node035 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches06.C051_data CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches06.C052_data
    CFSGJankoTwoSelectedProducts06.matrix_node051 CFSGJankoTwoSelectedProducts04.matrix_node035 (by decide : 14*(5-1)^2 < 256) checks052

private theorem check053_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 0*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 0 j%5 := by decide +kernel

private theorem check053_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 1*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 1 j%5 := by decide +kernel

private theorem check053_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 2*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 2 j%5 := by decide +kernel

private theorem check053_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 3*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 3 j%5 := by decide +kernel

private theorem check053_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 4*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 4 j%5 := by decide +kernel

private theorem check053_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 5*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 5 j%5 := by decide +kernel

private theorem check053_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 6*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 6 j%5 := by decide +kernel

private theorem check053_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 7*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 7 j%5 := by decide +kernel

private theorem check053_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 8*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 8 j%5 := by decide +kernel

private theorem check053_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 9*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 9 j%5 := by decide +kernel

private theorem check053_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 10*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 10 j%5 := by decide +kernel

private theorem check053_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 11*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 11 j%5 := by decide +kernel

private theorem check053_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 12*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 12 j%5 := by decide +kernel

private theorem check053_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode 13*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit 13 j%5 := by decide +kernel

theorem checks053 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C052_rowCode i*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches05.C050_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check053_00 j
  · exact check053_01 j
  · exact check053_02 j
  · exact check053_03 j
  · exact check053_04 j
  · exact check053_05 j
  · exact check053_06 j
  · exact check053_07 j
  · exact check053_08 j
  · exact check053_09 j
  · exact check053_10 j
  · exact check053_11 j
  · exact check053_12 j
  · exact check053_13 j

theorem matrix_node053 : (node053 A B)=CFSGJankoTwoSelectedCaches05.C050_data.matrix 5 := by
  change (node052 A B)*(node029 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches06.C052_data CFSGJankoTwoSelectedCaches04.C029_data CFSGJankoTwoSelectedCaches05.C050_data
    CFSGJankoTwoSelectedProducts06.matrix_node052 CFSGJankoTwoSelectedProducts03.matrix_node029 (by decide : 14*(5-1)^2 < 256) checks053

private theorem check054_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 0*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 0 j%5 := by decide +kernel

private theorem check054_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 1*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 1 j%5 := by decide +kernel

private theorem check054_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 2*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 2 j%5 := by decide +kernel

private theorem check054_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 3*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 3 j%5 := by decide +kernel

private theorem check054_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 4*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 4 j%5 := by decide +kernel

private theorem check054_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 5*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 5 j%5 := by decide +kernel

private theorem check054_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 6*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 6 j%5 := by decide +kernel

private theorem check054_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 7*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 7 j%5 := by decide +kernel

private theorem check054_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 8*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 8 j%5 := by decide +kernel

private theorem check054_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 9*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 9 j%5 := by decide +kernel

private theorem check054_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 10*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 10 j%5 := by decide +kernel

private theorem check054_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 11*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 11 j%5 := by decide +kernel

private theorem check054_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 12*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 12 j%5 := by decide +kernel

private theorem check054_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 13*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 13 j%5 := by decide +kernel

theorem checks054 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode i*CFSGJankoTwoSelectedCaches04.C027_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check054_00 j
  · exact check054_01 j
  · exact check054_02 j
  · exact check054_03 j
  · exact check054_04 j
  · exact check054_05 j
  · exact check054_06 j
  · exact check054_07 j
  · exact check054_08 j
  · exact check054_09 j
  · exact check054_10 j
  · exact check054_11 j
  · exact check054_12 j
  · exact check054_13 j

theorem matrix_node054 : (node054 A B)=CFSGJankoTwoSelectedCaches06.C054_data.matrix 5 := by
  change (node029 A B)*(node027 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C029_data CFSGJankoTwoSelectedCaches04.C027_data CFSGJankoTwoSelectedCaches06.C054_data
    CFSGJankoTwoSelectedProducts03.matrix_node029 CFSGJankoTwoSelectedProducts03.matrix_node027 (by decide : 14*(5-1)^2 < 256) checks054

private theorem check055_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 0*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 0 j%5 := by decide +kernel

private theorem check055_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 1*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 1 j%5 := by decide +kernel

private theorem check055_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 2*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 2 j%5 := by decide +kernel

private theorem check055_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 3*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 3 j%5 := by decide +kernel

private theorem check055_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 4*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 4 j%5 := by decide +kernel

private theorem check055_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 5*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 5 j%5 := by decide +kernel

private theorem check055_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 6*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 6 j%5 := by decide +kernel

private theorem check055_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 7*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 7 j%5 := by decide +kernel

private theorem check055_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 8*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 8 j%5 := by decide +kernel

private theorem check055_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 9*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 9 j%5 := by decide +kernel

private theorem check055_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 10*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 10 j%5 := by decide +kernel

private theorem check055_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 11*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 11 j%5 := by decide +kernel

private theorem check055_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 12*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 12 j%5 := by decide +kernel

private theorem check055_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode 13*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit 13 j%5 := by decide +kernel

theorem checks055 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches03.C021_rowCode i*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C054_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check055_00 j
  · exact check055_01 j
  · exact check055_02 j
  · exact check055_03 j
  · exact check055_04 j
  · exact check055_05 j
  · exact check055_06 j
  · exact check055_07 j
  · exact check055_08 j
  · exact check055_09 j
  · exact check055_10 j
  · exact check055_11 j
  · exact check055_12 j
  · exact check055_13 j

theorem matrix_node055 : (node055 A B)=CFSGJankoTwoSelectedCaches06.C054_data.matrix 5 := by
  change (node021 A B)*(node029 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches03.C021_data CFSGJankoTwoSelectedCaches04.C029_data CFSGJankoTwoSelectedCaches06.C054_data
    CFSGJankoTwoSelectedProducts02.matrix_node021 CFSGJankoTwoSelectedProducts03.matrix_node029 (by decide : 14*(5-1)^2 < 256) checks055

private theorem check056_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 0*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 0 j%5 := by decide +kernel

private theorem check056_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 1*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 1 j%5 := by decide +kernel

private theorem check056_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 2*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 2 j%5 := by decide +kernel

private theorem check056_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 3*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 3 j%5 := by decide +kernel

private theorem check056_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 4*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 4 j%5 := by decide +kernel

private theorem check056_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 5*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 5 j%5 := by decide +kernel

private theorem check056_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 6*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 6 j%5 := by decide +kernel

private theorem check056_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 7*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 7 j%5 := by decide +kernel

private theorem check056_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 8*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 8 j%5 := by decide +kernel

private theorem check056_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 9*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 9 j%5 := by decide +kernel

private theorem check056_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 10*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 10 j%5 := by decide +kernel

private theorem check056_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 11*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 11 j%5 := by decide +kernel

private theorem check056_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 12*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 12 j%5 := by decide +kernel

private theorem check056_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode 13*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 13 j%5 := by decide +kernel

theorem checks056 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches04.C029_rowCode i*CFSGJankoTwoSelectedCaches05.C035_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check056_00 j
  · exact check056_01 j
  · exact check056_02 j
  · exact check056_03 j
  · exact check056_04 j
  · exact check056_05 j
  · exact check056_06 j
  · exact check056_07 j
  · exact check056_08 j
  · exact check056_09 j
  · exact check056_10 j
  · exact check056_11 j
  · exact check056_12 j
  · exact check056_13 j

theorem matrix_node056 : (node056 A B)=CFSGJankoTwoSelectedCaches06.C056_data.matrix 5 := by
  change (node029 A B)*(node035 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches04.C029_data CFSGJankoTwoSelectedCaches05.C035_data CFSGJankoTwoSelectedCaches06.C056_data
    CFSGJankoTwoSelectedProducts03.matrix_node029 CFSGJankoTwoSelectedProducts04.matrix_node035 (by decide : 14*(5-1)^2 < 256) checks056

private theorem check057_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 0*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 0 j%5 := by decide +kernel

private theorem check057_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 1*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 1 j%5 := by decide +kernel

private theorem check057_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 2*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 2 j%5 := by decide +kernel

private theorem check057_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 3*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 3 j%5 := by decide +kernel

private theorem check057_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 4*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 4 j%5 := by decide +kernel

private theorem check057_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 5*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 5 j%5 := by decide +kernel

private theorem check057_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 6*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 6 j%5 := by decide +kernel

private theorem check057_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 7*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 7 j%5 := by decide +kernel

private theorem check057_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 8*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 8 j%5 := by decide +kernel

private theorem check057_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 9*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 9 j%5 := by decide +kernel

private theorem check057_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 10*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 10 j%5 := by decide +kernel

private theorem check057_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 11*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 11 j%5 := by decide +kernel

private theorem check057_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 12*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 12 j%5 := by decide +kernel

private theorem check057_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode 13*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit 13 j%5 := by decide +kernel

theorem checks057 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches05.C034_rowCode i*CFSGJankoTwoSelectedCaches04.C029_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C056_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check057_00 j
  · exact check057_01 j
  · exact check057_02 j
  · exact check057_03 j
  · exact check057_04 j
  · exact check057_05 j
  · exact check057_06 j
  · exact check057_07 j
  · exact check057_08 j
  · exact check057_09 j
  · exact check057_10 j
  · exact check057_11 j
  · exact check057_12 j
  · exact check057_13 j

theorem matrix_node057 : (node057 A B)=CFSGJankoTwoSelectedCaches06.C056_data.matrix 5 := by
  change (node036 A B)*(node029 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches05.C034_data CFSGJankoTwoSelectedCaches04.C029_data CFSGJankoTwoSelectedCaches06.C056_data
    CFSGJankoTwoSelectedProducts04.matrix_node036 CFSGJankoTwoSelectedProducts03.matrix_node029 (by decide : 14*(5-1)^2 < 256) checks057

private theorem check062_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 0*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 0 j%5 := by decide +kernel

private theorem check062_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 1*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 1 j%5 := by decide +kernel

private theorem check062_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 2*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 2 j%5 := by decide +kernel

private theorem check062_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 3*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 3 j%5 := by decide +kernel

private theorem check062_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 4*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 4 j%5 := by decide +kernel

private theorem check062_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 5*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 5 j%5 := by decide +kernel

private theorem check062_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 6*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 6 j%5 := by decide +kernel

private theorem check062_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 7*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 7 j%5 := by decide +kernel

private theorem check062_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 8*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 8 j%5 := by decide +kernel

private theorem check062_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 9*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 9 j%5 := by decide +kernel

private theorem check062_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 10*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 10 j%5 := by decide +kernel

private theorem check062_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 11*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 11 j%5 := by decide +kernel

private theorem check062_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 12*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 12 j%5 := by decide +kernel

private theorem check062_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 13*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 13 j%5 := by decide +kernel

theorem checks062 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode i*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check062_00 j
  · exact check062_01 j
  · exact check062_02 j
  · exact check062_03 j
  · exact check062_04 j
  · exact check062_05 j
  · exact check062_06 j
  · exact check062_07 j
  · exact check062_08 j
  · exact check062_09 j
  · exact check062_10 j
  · exact check062_11 j
  · exact check062_12 j
  · exact check062_13 j

theorem matrix_node062 : (node062 A B)=CFSGJankoTwoSelectedCaches00.C003_data.matrix 5 := by
  change (node002 A B)*(node061 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.I_data CFSGJankoTwoSelectedCaches00.C003_data CFSGJankoTwoSelectedCaches00.C003_data
    (show (1 : Matrix (Fin 14) (Fin 14) (ZMod 5))=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 from CFSGJankoTwoSelectedBaseCaches.identity_binding.symm) CFSGJankoTwoSelectedSeedPowerPilot.matrix_node061 (by decide : 14*(5-1)^2 < 256) checks062

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts06

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts07
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check063_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 0*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 0 j%5 := by decide +kernel

private theorem check063_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 1*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 1 j%5 := by decide +kernel

private theorem check063_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 2*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 2 j%5 := by decide +kernel

private theorem check063_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 3*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 3 j%5 := by decide +kernel

private theorem check063_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 4*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 4 j%5 := by decide +kernel

private theorem check063_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 5*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 5 j%5 := by decide +kernel

private theorem check063_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 6*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 6 j%5 := by decide +kernel

private theorem check063_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 7*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 7 j%5 := by decide +kernel

private theorem check063_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 8*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 8 j%5 := by decide +kernel

private theorem check063_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 9*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 9 j%5 := by decide +kernel

private theorem check063_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 10*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 10 j%5 := by decide +kernel

private theorem check063_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 11*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 11 j%5 := by decide +kernel

private theorem check063_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 12*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 12 j%5 := by decide +kernel

private theorem check063_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 13*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 13 j%5 := by decide +kernel

theorem checks063 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode i*CFSGJankoTwoSelectedCaches00.C003_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check063_00 j
  · exact check063_01 j
  · exact check063_02 j
  · exact check063_03 j
  · exact check063_04 j
  · exact check063_05 j
  · exact check063_06 j
  · exact check063_07 j
  · exact check063_08 j
  · exact check063_09 j
  · exact check063_10 j
  · exact check063_11 j
  · exact check063_12 j
  · exact check063_13 j

theorem matrix_node063 : (node063 A B)=CFSGJankoTwoSelectedCaches06.C063_data.matrix 5 := by
  change (node061 A B)*(node061 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C003_data CFSGJankoTwoSelectedCaches00.C003_data CFSGJankoTwoSelectedCaches06.C063_data
    CFSGJankoTwoSelectedSeedPowerPilot.matrix_node061 CFSGJankoTwoSelectedSeedPowerPilot.matrix_node061 (by decide : 14*(5-1)^2 < 256) checks063

private theorem check064_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 0*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 0 j%5 := by decide +kernel

private theorem check064_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 1*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 1 j%5 := by decide +kernel

private theorem check064_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 2*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 2 j%5 := by decide +kernel

private theorem check064_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 3*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 3 j%5 := by decide +kernel

private theorem check064_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 4*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 4 j%5 := by decide +kernel

private theorem check064_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 5*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 5 j%5 := by decide +kernel

private theorem check064_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 6*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 6 j%5 := by decide +kernel

private theorem check064_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 7*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 7 j%5 := by decide +kernel

private theorem check064_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 8*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 8 j%5 := by decide +kernel

private theorem check064_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 9*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 9 j%5 := by decide +kernel

private theorem check064_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 10*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 10 j%5 := by decide +kernel

private theorem check064_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 11*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 11 j%5 := by decide +kernel

private theorem check064_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 12*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 12 j%5 := by decide +kernel

private theorem check064_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 13*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit 13 j%5 := by decide +kernel

theorem checks064 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode i*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C064_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check064_00 j
  · exact check064_01 j
  · exact check064_02 j
  · exact check064_03 j
  · exact check064_04 j
  · exact check064_05 j
  · exact check064_06 j
  · exact check064_07 j
  · exact check064_08 j
  · exact check064_09 j
  · exact check064_10 j
  · exact check064_11 j
  · exact check064_12 j
  · exact check064_13 j

theorem matrix_node064 : (node064 A B)=CFSGJankoTwoSelectedCaches07.C064_data.matrix 5 := by
  change (node062 A B)*(node063 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C003_data CFSGJankoTwoSelectedCaches06.C063_data CFSGJankoTwoSelectedCaches07.C064_data
    CFSGJankoTwoSelectedProducts06.matrix_node062 CFSGJankoTwoSelectedProducts07.matrix_node063 (by decide : 14*(5-1)^2 < 256) checks064

private theorem check065_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 0*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 0 j%5 := by decide +kernel

private theorem check065_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 1*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 1 j%5 := by decide +kernel

private theorem check065_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 2*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 2 j%5 := by decide +kernel

private theorem check065_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 3*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 3 j%5 := by decide +kernel

private theorem check065_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 4*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 4 j%5 := by decide +kernel

private theorem check065_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 5*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 5 j%5 := by decide +kernel

private theorem check065_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 6*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 6 j%5 := by decide +kernel

private theorem check065_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 7*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 7 j%5 := by decide +kernel

private theorem check065_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 8*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 8 j%5 := by decide +kernel

private theorem check065_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 9*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 9 j%5 := by decide +kernel

private theorem check065_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 10*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 10 j%5 := by decide +kernel

private theorem check065_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 11*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 11 j%5 := by decide +kernel

private theorem check065_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 12*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 12 j%5 := by decide +kernel

private theorem check065_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 13*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit 13 j%5 := by decide +kernel

theorem checks065 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode i*CFSGJankoTwoSelectedCaches06.C063_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C065_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check065_00 j
  · exact check065_01 j
  · exact check065_02 j
  · exact check065_03 j
  · exact check065_04 j
  · exact check065_05 j
  · exact check065_06 j
  · exact check065_07 j
  · exact check065_08 j
  · exact check065_09 j
  · exact check065_10 j
  · exact check065_11 j
  · exact check065_12 j
  · exact check065_13 j

theorem matrix_node065 : (node065 A B)=CFSGJankoTwoSelectedCaches07.C065_data.matrix 5 := by
  change (node063 A B)*(node063 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches06.C063_data CFSGJankoTwoSelectedCaches06.C063_data CFSGJankoTwoSelectedCaches07.C065_data
    CFSGJankoTwoSelectedProducts07.matrix_node063 CFSGJankoTwoSelectedProducts07.matrix_node063 (by decide : 14*(5-1)^2 < 256) checks065

private theorem check066_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 0*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 0 j%5 := by decide +kernel

private theorem check066_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 1*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 1 j%5 := by decide +kernel

private theorem check066_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 2*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 2 j%5 := by decide +kernel

private theorem check066_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 3*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 3 j%5 := by decide +kernel

private theorem check066_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 4*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 4 j%5 := by decide +kernel

private theorem check066_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 5*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 5 j%5 := by decide +kernel

private theorem check066_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 6*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 6 j%5 := by decide +kernel

private theorem check066_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 7*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 7 j%5 := by decide +kernel

private theorem check066_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 8*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 8 j%5 := by decide +kernel

private theorem check066_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 9*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 9 j%5 := by decide +kernel

private theorem check066_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 10*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 10 j%5 := by decide +kernel

private theorem check066_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 11*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 11 j%5 := by decide +kernel

private theorem check066_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 12*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 12 j%5 := by decide +kernel

private theorem check066_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode 13*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 13 j%5 := by decide +kernel

theorem checks066 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C064_rowCode i*CFSGJankoTwoSelectedCaches07.C065_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check066_00 j
  · exact check066_01 j
  · exact check066_02 j
  · exact check066_03 j
  · exact check066_04 j
  · exact check066_05 j
  · exact check066_06 j
  · exact check066_07 j
  · exact check066_08 j
  · exact check066_09 j
  · exact check066_10 j
  · exact check066_11 j
  · exact check066_12 j
  · exact check066_13 j

theorem matrix_node066 : (node066 A B)=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 := by
  change (node064 A B)*(node065 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches07.C064_data CFSGJankoTwoSelectedCaches07.C065_data CFSGJankoTwoSelectedBaseCaches.I_data
    CFSGJankoTwoSelectedProducts07.matrix_node064 CFSGJankoTwoSelectedProducts07.matrix_node065 (by decide : 14*(5-1)^2 < 256) checks066

private theorem check067_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 0 j%5 := by decide +kernel

private theorem check067_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 1 j%5 := by decide +kernel

private theorem check067_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 2 j%5 := by decide +kernel

private theorem check067_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 3 j%5 := by decide +kernel

private theorem check067_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 4 j%5 := by decide +kernel

private theorem check067_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 5 j%5 := by decide +kernel

private theorem check067_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 6 j%5 := by decide +kernel

private theorem check067_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 7 j%5 := by decide +kernel

private theorem check067_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 8 j%5 := by decide +kernel

private theorem check067_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 9 j%5 := by decide +kernel

private theorem check067_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 10 j%5 := by decide +kernel

private theorem check067_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 11 j%5 := by decide +kernel

private theorem check067_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 12 j%5 := by decide +kernel

private theorem check067_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 13 j%5 := by decide +kernel

theorem checks067 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check067_00 j
  · exact check067_01 j
  · exact check067_02 j
  · exact check067_03 j
  · exact check067_04 j
  · exact check067_05 j
  · exact check067_06 j
  · exact check067_07 j
  · exact check067_08 j
  · exact check067_09 j
  · exact check067_10 j
  · exact check067_11 j
  · exact check067_12 j
  · exact check067_13 j

theorem matrix_node067 : (node067 A B)=CFSGJankoTwoSelectedBaseCaches.A_data.matrix 5 := by
  change (node002 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.I_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedBaseCaches.A_data
    (show (1 : Matrix (Fin 14) (Fin 14) (ZMod 5))=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 from CFSGJankoTwoSelectedBaseCaches.identity_binding.symm) CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks067

private theorem check068_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 0*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 0 j%5 := by decide +kernel

private theorem check068_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 1*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 1 j%5 := by decide +kernel

private theorem check068_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 2*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 2 j%5 := by decide +kernel

private theorem check068_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 3*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 3 j%5 := by decide +kernel

private theorem check068_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 4*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 4 j%5 := by decide +kernel

private theorem check068_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 5*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 5 j%5 := by decide +kernel

private theorem check068_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 6*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 6 j%5 := by decide +kernel

private theorem check068_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 7*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 7 j%5 := by decide +kernel

private theorem check068_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 8*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 8 j%5 := by decide +kernel

private theorem check068_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 9*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 9 j%5 := by decide +kernel

private theorem check068_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 10*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 10 j%5 := by decide +kernel

private theorem check068_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 11*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 11 j%5 := by decide +kernel

private theorem check068_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 12*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 12 j%5 := by decide +kernel

private theorem check068_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 13*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit 13 j%5 := by decide +kernel

theorem checks068 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode i*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C004_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check068_00 j
  · exact check068_01 j
  · exact check068_02 j
  · exact check068_03 j
  · exact check068_04 j
  · exact check068_05 j
  · exact check068_06 j
  · exact check068_07 j
  · exact check068_08 j
  · exact check068_09 j
  · exact check068_10 j
  · exact check068_11 j
  · exact check068_12 j
  · exact check068_13 j

theorem matrix_node068 : (node068 A B)=CFSGJankoTwoSelectedCaches00.C004_data.matrix 5 := by
  change (node067 A B)*(node059 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches06.C059_data CFSGJankoTwoSelectedCaches00.C004_data
    CFSGJankoTwoSelectedProducts07.matrix_node067 CFSGJankoTwoSelectedSeedPowerPilot.matrix_node059 (by decide : 14*(5-1)^2 < 256) checks068

private theorem check069_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 0 j%5 := by decide +kernel

private theorem check069_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 1 j%5 := by decide +kernel

private theorem check069_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 2 j%5 := by decide +kernel

private theorem check069_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 3 j%5 := by decide +kernel

private theorem check069_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 4 j%5 := by decide +kernel

private theorem check069_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 5 j%5 := by decide +kernel

private theorem check069_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 6 j%5 := by decide +kernel

private theorem check069_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 7 j%5 := by decide +kernel

private theorem check069_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 8 j%5 := by decide +kernel

private theorem check069_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 9 j%5 := by decide +kernel

private theorem check069_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 10 j%5 := by decide +kernel

private theorem check069_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 11 j%5 := by decide +kernel

private theorem check069_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 12 j%5 := by decide +kernel

private theorem check069_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit 13 j%5 := by decide +kernel

theorem checks069 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C004_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C069_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check069_00 j
  · exact check069_01 j
  · exact check069_02 j
  · exact check069_03 j
  · exact check069_04 j
  · exact check069_05 j
  · exact check069_06 j
  · exact check069_07 j
  · exact check069_08 j
  · exact check069_09 j
  · exact check069_10 j
  · exact check069_11 j
  · exact check069_12 j
  · exact check069_13 j

theorem matrix_node069 : (node069 A B)=CFSGJankoTwoSelectedCaches07.C069_data.matrix 5 := by
  change (node068 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C004_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches07.C069_data
    CFSGJankoTwoSelectedProducts07.matrix_node068 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks069

private theorem check070_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 0 j%5 := by decide +kernel

private theorem check070_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 1 j%5 := by decide +kernel

private theorem check070_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 2 j%5 := by decide +kernel

private theorem check070_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 3 j%5 := by decide +kernel

private theorem check070_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 4 j%5 := by decide +kernel

private theorem check070_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 5 j%5 := by decide +kernel

private theorem check070_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 6 j%5 := by decide +kernel

private theorem check070_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 7 j%5 := by decide +kernel

private theorem check070_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 8 j%5 := by decide +kernel

private theorem check070_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 9 j%5 := by decide +kernel

private theorem check070_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 10 j%5 := by decide +kernel

private theorem check070_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 11 j%5 := by decide +kernel

private theorem check070_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 12 j%5 := by decide +kernel

private theorem check070_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit 13 j%5 := by decide +kernel

theorem checks070 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C069_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C070_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check070_00 j
  · exact check070_01 j
  · exact check070_02 j
  · exact check070_03 j
  · exact check070_04 j
  · exact check070_05 j
  · exact check070_06 j
  · exact check070_07 j
  · exact check070_08 j
  · exact check070_09 j
  · exact check070_10 j
  · exact check070_11 j
  · exact check070_12 j
  · exact check070_13 j

theorem matrix_node070 : (node070 A B)=CFSGJankoTwoSelectedCaches07.C070_data.matrix 5 := by
  change (node069 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches07.C069_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoSelectedCaches07.C070_data
    CFSGJankoTwoSelectedProducts07.matrix_node069 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks070

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts07

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts08
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check071_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 0 j%5 := by decide +kernel

private theorem check071_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 1 j%5 := by decide +kernel

private theorem check071_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 2 j%5 := by decide +kernel

private theorem check071_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 3 j%5 := by decide +kernel

private theorem check071_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 4 j%5 := by decide +kernel

private theorem check071_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 5 j%5 := by decide +kernel

private theorem check071_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 6 j%5 := by decide +kernel

private theorem check071_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 7 j%5 := by decide +kernel

private theorem check071_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 8 j%5 := by decide +kernel

private theorem check071_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 9 j%5 := by decide +kernel

private theorem check071_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 10 j%5 := by decide +kernel

private theorem check071_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 11 j%5 := by decide +kernel

private theorem check071_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 12 j%5 := by decide +kernel

private theorem check071_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit 13 j%5 := by decide +kernel

theorem checks071 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.A_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check071_00 j
  · exact check071_01 j
  · exact check071_02 j
  · exact check071_03 j
  · exact check071_04 j
  · exact check071_05 j
  · exact check071_06 j
  · exact check071_07 j
  · exact check071_08 j
  · exact check071_09 j
  · exact check071_10 j
  · exact check071_11 j
  · exact check071_12 j
  · exact check071_13 j

theorem matrix_node071 : (node071 A B)=CFSGJankoTwoSelectedBaseCaches.A_data.matrix 5 := by
  change (node002 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.I_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedBaseCaches.A_data
    (show (1 : Matrix (Fin 14) (Fin 14) (ZMod 5))=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 from CFSGJankoTwoSelectedBaseCaches.identity_binding.symm) CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks071

private theorem check072_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 0 j%5 := by decide +kernel

private theorem check072_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 1 j%5 := by decide +kernel

private theorem check072_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 2 j%5 := by decide +kernel

private theorem check072_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 3 j%5 := by decide +kernel

private theorem check072_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 4 j%5 := by decide +kernel

private theorem check072_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 5 j%5 := by decide +kernel

private theorem check072_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 6 j%5 := by decide +kernel

private theorem check072_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 7 j%5 := by decide +kernel

private theorem check072_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 8 j%5 := by decide +kernel

private theorem check072_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 9 j%5 := by decide +kernel

private theorem check072_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 10 j%5 := by decide +kernel

private theorem check072_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 11 j%5 := by decide +kernel

private theorem check072_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 12 j%5 := by decide +kernel

private theorem check072_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit 13 j%5 := by decide +kernel

theorem checks072 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C003_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check072_00 j
  · exact check072_01 j
  · exact check072_02 j
  · exact check072_03 j
  · exact check072_04 j
  · exact check072_05 j
  · exact check072_06 j
  · exact check072_07 j
  · exact check072_08 j
  · exact check072_09 j
  · exact check072_10 j
  · exact check072_11 j
  · exact check072_12 j
  · exact check072_13 j

theorem matrix_node072 : (node072 A B)=CFSGJankoTwoSelectedCaches00.C003_data.matrix 5 := by
  change (node071 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoSelectedCaches00.C003_data
    CFSGJankoTwoSelectedProducts08.matrix_node071 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks072

private theorem check073_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 0 j%5 := by decide +kernel

private theorem check073_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 1 j%5 := by decide +kernel

private theorem check073_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 2 j%5 := by decide +kernel

private theorem check073_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 3 j%5 := by decide +kernel

private theorem check073_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 4 j%5 := by decide +kernel

private theorem check073_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 5 j%5 := by decide +kernel

private theorem check073_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 6 j%5 := by decide +kernel

private theorem check073_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 7 j%5 := by decide +kernel

private theorem check073_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 8 j%5 := by decide +kernel

private theorem check073_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 9 j%5 := by decide +kernel

private theorem check073_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 10 j%5 := by decide +kernel

private theorem check073_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 11 j%5 := by decide +kernel

private theorem check073_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 12 j%5 := by decide +kernel

private theorem check073_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit 13 j%5 := by decide +kernel

theorem checks073 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C003_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C073_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check073_00 j
  · exact check073_01 j
  · exact check073_02 j
  · exact check073_03 j
  · exact check073_04 j
  · exact check073_05 j
  · exact check073_06 j
  · exact check073_07 j
  · exact check073_08 j
  · exact check073_09 j
  · exact check073_10 j
  · exact check073_11 j
  · exact check073_12 j
  · exact check073_13 j

theorem matrix_node073 : (node073 A B)=CFSGJankoTwoSelectedCaches07.C073_data.matrix 5 := by
  change (node072 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C003_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches07.C073_data
    CFSGJankoTwoSelectedProducts08.matrix_node072 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks073

private theorem check074_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 0 j%5 := by decide +kernel

private theorem check074_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 1 j%5 := by decide +kernel

private theorem check074_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 2 j%5 := by decide +kernel

private theorem check074_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 3 j%5 := by decide +kernel

private theorem check074_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 4 j%5 := by decide +kernel

private theorem check074_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 5 j%5 := by decide +kernel

private theorem check074_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 6 j%5 := by decide +kernel

private theorem check074_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 7 j%5 := by decide +kernel

private theorem check074_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 8 j%5 := by decide +kernel

private theorem check074_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 9 j%5 := by decide +kernel

private theorem check074_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 10 j%5 := by decide +kernel

private theorem check074_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 11 j%5 := by decide +kernel

private theorem check074_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 12 j%5 := by decide +kernel

private theorem check074_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit 13 j%5 := by decide +kernel

theorem checks074 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C073_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches06.C063_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check074_00 j
  · exact check074_01 j
  · exact check074_02 j
  · exact check074_03 j
  · exact check074_04 j
  · exact check074_05 j
  · exact check074_06 j
  · exact check074_07 j
  · exact check074_08 j
  · exact check074_09 j
  · exact check074_10 j
  · exact check074_11 j
  · exact check074_12 j
  · exact check074_13 j

theorem matrix_node074 : (node074 A B)=CFSGJankoTwoSelectedCaches06.C063_data.matrix 5 := by
  change (node073 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches07.C073_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoSelectedCaches06.C063_data
    CFSGJankoTwoSelectedProducts08.matrix_node073 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks074

private theorem check075_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 0 j%5 := by decide +kernel

private theorem check075_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 1 j%5 := by decide +kernel

private theorem check075_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 2 j%5 := by decide +kernel

private theorem check075_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 3 j%5 := by decide +kernel

private theorem check075_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 4 j%5 := by decide +kernel

private theorem check075_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 5 j%5 := by decide +kernel

private theorem check075_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 6 j%5 := by decide +kernel

private theorem check075_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 7 j%5 := by decide +kernel

private theorem check075_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 8 j%5 := by decide +kernel

private theorem check075_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 9 j%5 := by decide +kernel

private theorem check075_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 10 j%5 := by decide +kernel

private theorem check075_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 11 j%5 := by decide +kernel

private theorem check075_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 12 j%5 := by decide +kernel

private theorem check075_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit 13 j%5 := by decide +kernel

theorem checks075 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches06.C063_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches07.C075_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check075_00 j
  · exact check075_01 j
  · exact check075_02 j
  · exact check075_03 j
  · exact check075_04 j
  · exact check075_05 j
  · exact check075_06 j
  · exact check075_07 j
  · exact check075_08 j
  · exact check075_09 j
  · exact check075_10 j
  · exact check075_11 j
  · exact check075_12 j
  · exact check075_13 j

theorem matrix_node075 : (node075 A B)=CFSGJankoTwoSelectedCaches07.C075_data.matrix 5 := by
  change (node074 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches06.C063_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches07.C075_data
    CFSGJankoTwoSelectedProducts08.matrix_node074 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks075

private theorem check076_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 0*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 0 j%5 := by decide +kernel

private theorem check076_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 1*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 1 j%5 := by decide +kernel

private theorem check076_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 2*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 2 j%5 := by decide +kernel

private theorem check076_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 3*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 3 j%5 := by decide +kernel

private theorem check076_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 4*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 4 j%5 := by decide +kernel

private theorem check076_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 5*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 5 j%5 := by decide +kernel

private theorem check076_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 6*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 6 j%5 := by decide +kernel

private theorem check076_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 7*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 7 j%5 := by decide +kernel

private theorem check076_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 8*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 8 j%5 := by decide +kernel

private theorem check076_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 9*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 9 j%5 := by decide +kernel

private theorem check076_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 10*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 10 j%5 := by decide +kernel

private theorem check076_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 11*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 11 j%5 := by decide +kernel

private theorem check076_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 12*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 12 j%5 := by decide +kernel

private theorem check076_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode 13*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit 13 j%5 := by decide +kernel

theorem checks076 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C075_rowCode i*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches00.C006_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check076_00 j
  · exact check076_01 j
  · exact check076_02 j
  · exact check076_03 j
  · exact check076_04 j
  · exact check076_05 j
  · exact check076_06 j
  · exact check076_07 j
  · exact check076_08 j
  · exact check076_09 j
  · exact check076_10 j
  · exact check076_11 j
  · exact check076_12 j
  · exact check076_13 j

theorem matrix_node076 : (node076 A B)=CFSGJankoTwoSelectedCaches00.C006_data.matrix 5 := by
  change (node075 A B)*(node059 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches07.C075_data CFSGJankoTwoSelectedCaches06.C059_data CFSGJankoTwoSelectedCaches00.C006_data
    CFSGJankoTwoSelectedProducts08.matrix_node075 CFSGJankoTwoSelectedSeedPowerPilot.matrix_node059 (by decide : 14*(5-1)^2 < 256) checks076

private theorem check077_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 0 j%5 := by decide +kernel

private theorem check077_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 1 j%5 := by decide +kernel

private theorem check077_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 2 j%5 := by decide +kernel

private theorem check077_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 3 j%5 := by decide +kernel

private theorem check077_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 4 j%5 := by decide +kernel

private theorem check077_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 5 j%5 := by decide +kernel

private theorem check077_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 6 j%5 := by decide +kernel

private theorem check077_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 7 j%5 := by decide +kernel

private theorem check077_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 8 j%5 := by decide +kernel

private theorem check077_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 9 j%5 := by decide +kernel

private theorem check077_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 10 j%5 := by decide +kernel

private theorem check077_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 11 j%5 := by decide +kernel

private theorem check077_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 12 j%5 := by decide +kernel

private theorem check077_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit 13 j%5 := by decide +kernel

theorem checks077 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches00.C006_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C077_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check077_00 j
  · exact check077_01 j
  · exact check077_02 j
  · exact check077_03 j
  · exact check077_04 j
  · exact check077_05 j
  · exact check077_06 j
  · exact check077_07 j
  · exact check077_08 j
  · exact check077_09 j
  · exact check077_10 j
  · exact check077_11 j
  · exact check077_12 j
  · exact check077_13 j

theorem matrix_node077 : (node077 A B)=CFSGJankoTwoSelectedCaches08.C077_data.matrix 5 := by
  change (node076 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches00.C006_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches08.C077_data
    CFSGJankoTwoSelectedProducts08.matrix_node076 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks077

private theorem check078_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 0 j%5 := by decide +kernel

private theorem check078_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 1 j%5 := by decide +kernel

private theorem check078_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 2 j%5 := by decide +kernel

private theorem check078_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 3 j%5 := by decide +kernel

private theorem check078_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 4 j%5 := by decide +kernel

private theorem check078_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 5 j%5 := by decide +kernel

private theorem check078_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 6 j%5 := by decide +kernel

private theorem check078_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 7 j%5 := by decide +kernel

private theorem check078_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 8 j%5 := by decide +kernel

private theorem check078_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 9 j%5 := by decide +kernel

private theorem check078_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 10 j%5 := by decide +kernel

private theorem check078_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 11 j%5 := by decide +kernel

private theorem check078_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 12 j%5 := by decide +kernel

private theorem check078_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit 13 j%5 := by decide +kernel

theorem checks078 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C077_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C078_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check078_00 j
  · exact check078_01 j
  · exact check078_02 j
  · exact check078_03 j
  · exact check078_04 j
  · exact check078_05 j
  · exact check078_06 j
  · exact check078_07 j
  · exact check078_08 j
  · exact check078_09 j
  · exact check078_10 j
  · exact check078_11 j
  · exact check078_12 j
  · exact check078_13 j

theorem matrix_node078 : (node078 A B)=CFSGJankoTwoSelectedCaches08.C078_data.matrix 5 := by
  change (node077 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches08.C077_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoSelectedCaches08.C078_data
    CFSGJankoTwoSelectedProducts08.matrix_node077 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks078

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts08

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts09
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check079_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 0 j%5 := by decide +kernel

private theorem check079_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 1 j%5 := by decide +kernel

private theorem check079_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 2 j%5 := by decide +kernel

private theorem check079_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 3 j%5 := by decide +kernel

private theorem check079_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 4 j%5 := by decide +kernel

private theorem check079_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 5 j%5 := by decide +kernel

private theorem check079_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 6 j%5 := by decide +kernel

private theorem check079_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 7 j%5 := by decide +kernel

private theorem check079_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 8 j%5 := by decide +kernel

private theorem check079_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 9 j%5 := by decide +kernel

private theorem check079_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 10 j%5 := by decide +kernel

private theorem check079_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 11 j%5 := by decide +kernel

private theorem check079_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 12 j%5 := by decide +kernel

private theorem check079_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit 13 j%5 := by decide +kernel

theorem checks079 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C078_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C079_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check079_00 j
  · exact check079_01 j
  · exact check079_02 j
  · exact check079_03 j
  · exact check079_04 j
  · exact check079_05 j
  · exact check079_06 j
  · exact check079_07 j
  · exact check079_08 j
  · exact check079_09 j
  · exact check079_10 j
  · exact check079_11 j
  · exact check079_12 j
  · exact check079_13 j

theorem matrix_node079 : (node079 A B)=CFSGJankoTwoSelectedCaches08.C079_data.matrix 5 := by
  change (node078 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches08.C078_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches08.C079_data
    CFSGJankoTwoSelectedProducts08.matrix_node078 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks079

private theorem check080_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 0*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 0 j%5 := by decide +kernel

private theorem check080_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 1*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 1 j%5 := by decide +kernel

private theorem check080_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 2*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 2 j%5 := by decide +kernel

private theorem check080_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 3*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 3 j%5 := by decide +kernel

private theorem check080_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 4*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 4 j%5 := by decide +kernel

private theorem check080_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 5*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 5 j%5 := by decide +kernel

private theorem check080_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 6*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 6 j%5 := by decide +kernel

private theorem check080_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 7*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 7 j%5 := by decide +kernel

private theorem check080_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 8*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 8 j%5 := by decide +kernel

private theorem check080_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 9*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 9 j%5 := by decide +kernel

private theorem check080_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 10*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 10 j%5 := by decide +kernel

private theorem check080_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 11*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 11 j%5 := by decide +kernel

private theorem check080_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 12*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 12 j%5 := by decide +kernel

private theorem check080_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode 13*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit 13 j%5 := by decide +kernel

theorem checks080 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C079_rowCode i*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C080_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check080_00 j
  · exact check080_01 j
  · exact check080_02 j
  · exact check080_03 j
  · exact check080_04 j
  · exact check080_05 j
  · exact check080_06 j
  · exact check080_07 j
  · exact check080_08 j
  · exact check080_09 j
  · exact check080_10 j
  · exact check080_11 j
  · exact check080_12 j
  · exact check080_13 j

theorem matrix_node080 : (node080 A B)=CFSGJankoTwoSelectedCaches08.C080_data.matrix 5 := by
  change (node079 A B)*(node059 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches08.C079_data CFSGJankoTwoSelectedCaches06.C059_data CFSGJankoTwoSelectedCaches08.C080_data
    CFSGJankoTwoSelectedProducts09.matrix_node079 CFSGJankoTwoSelectedSeedPowerPilot.matrix_node059 (by decide : 14*(5-1)^2 < 256) checks080

private theorem check081_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 0 j%5 := by decide +kernel

private theorem check081_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 1 j%5 := by decide +kernel

private theorem check081_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 2 j%5 := by decide +kernel

private theorem check081_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 3 j%5 := by decide +kernel

private theorem check081_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 4 j%5 := by decide +kernel

private theorem check081_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 5 j%5 := by decide +kernel

private theorem check081_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 6 j%5 := by decide +kernel

private theorem check081_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 7 j%5 := by decide +kernel

private theorem check081_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 8 j%5 := by decide +kernel

private theorem check081_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 9 j%5 := by decide +kernel

private theorem check081_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 10 j%5 := by decide +kernel

private theorem check081_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 11 j%5 := by decide +kernel

private theorem check081_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 12 j%5 := by decide +kernel

private theorem check081_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit 13 j%5 := by decide +kernel

theorem checks081 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C080_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C081_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check081_00 j
  · exact check081_01 j
  · exact check081_02 j
  · exact check081_03 j
  · exact check081_04 j
  · exact check081_05 j
  · exact check081_06 j
  · exact check081_07 j
  · exact check081_08 j
  · exact check081_09 j
  · exact check081_10 j
  · exact check081_11 j
  · exact check081_12 j
  · exact check081_13 j

theorem matrix_node081 : (node081 A B)=CFSGJankoTwoSelectedCaches08.C081_data.matrix 5 := by
  change (node080 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches08.C080_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches08.C081_data
    CFSGJankoTwoSelectedProducts09.matrix_node080 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks081

private theorem check082_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 0*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 0 j%5 := by decide +kernel

private theorem check082_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 1*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 1 j%5 := by decide +kernel

private theorem check082_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 2*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 2 j%5 := by decide +kernel

private theorem check082_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 3*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 3 j%5 := by decide +kernel

private theorem check082_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 4*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 4 j%5 := by decide +kernel

private theorem check082_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 5*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 5 j%5 := by decide +kernel

private theorem check082_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 6*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 6 j%5 := by decide +kernel

private theorem check082_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 7*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 7 j%5 := by decide +kernel

private theorem check082_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 8*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 8 j%5 := by decide +kernel

private theorem check082_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 9*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 9 j%5 := by decide +kernel

private theorem check082_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 10*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 10 j%5 := by decide +kernel

private theorem check082_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 11*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 11 j%5 := by decide +kernel

private theorem check082_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 12*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 12 j%5 := by decide +kernel

private theorem check082_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode 13*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit 13 j%5 := by decide +kernel

theorem checks082 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C081_rowCode i*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches08.C082_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check082_00 j
  · exact check082_01 j
  · exact check082_02 j
  · exact check082_03 j
  · exact check082_04 j
  · exact check082_05 j
  · exact check082_06 j
  · exact check082_07 j
  · exact check082_08 j
  · exact check082_09 j
  · exact check082_10 j
  · exact check082_11 j
  · exact check082_12 j
  · exact check082_13 j

theorem matrix_node082 : (node082 A B)=CFSGJankoTwoSelectedCaches08.C082_data.matrix 5 := by
  change (node081 A B)*(node059 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches08.C081_data CFSGJankoTwoSelectedCaches06.C059_data CFSGJankoTwoSelectedCaches08.C082_data
    CFSGJankoTwoSelectedProducts09.matrix_node081 CFSGJankoTwoSelectedSeedPowerPilot.matrix_node059 (by decide : 14*(5-1)^2 < 256) checks082

private theorem check083_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 0 j%5 := by decide +kernel

private theorem check083_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 1 j%5 := by decide +kernel

private theorem check083_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 2 j%5 := by decide +kernel

private theorem check083_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 3 j%5 := by decide +kernel

private theorem check083_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 4 j%5 := by decide +kernel

private theorem check083_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 5 j%5 := by decide +kernel

private theorem check083_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 6 j%5 := by decide +kernel

private theorem check083_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 7 j%5 := by decide +kernel

private theorem check083_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 8 j%5 := by decide +kernel

private theorem check083_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 9 j%5 := by decide +kernel

private theorem check083_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 10 j%5 := by decide +kernel

private theorem check083_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 11 j%5 := by decide +kernel

private theorem check083_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 12 j%5 := by decide +kernel

private theorem check083_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit 13 j%5 := by decide +kernel

theorem checks083 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches08.C082_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C083_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check083_00 j
  · exact check083_01 j
  · exact check083_02 j
  · exact check083_03 j
  · exact check083_04 j
  · exact check083_05 j
  · exact check083_06 j
  · exact check083_07 j
  · exact check083_08 j
  · exact check083_09 j
  · exact check083_10 j
  · exact check083_11 j
  · exact check083_12 j
  · exact check083_13 j

theorem matrix_node083 : (node083 A B)=CFSGJankoTwoSelectedCaches09.C083_data.matrix 5 := by
  change (node082 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches08.C082_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches09.C083_data
    CFSGJankoTwoSelectedProducts09.matrix_node082 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks083

private theorem check084_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 0 j%5 := by decide +kernel

private theorem check084_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 1 j%5 := by decide +kernel

private theorem check084_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 2 j%5 := by decide +kernel

private theorem check084_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 3 j%5 := by decide +kernel

private theorem check084_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 4 j%5 := by decide +kernel

private theorem check084_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 5 j%5 := by decide +kernel

private theorem check084_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 6 j%5 := by decide +kernel

private theorem check084_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 7 j%5 := by decide +kernel

private theorem check084_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 8 j%5 := by decide +kernel

private theorem check084_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 9 j%5 := by decide +kernel

private theorem check084_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 10 j%5 := by decide +kernel

private theorem check084_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 11 j%5 := by decide +kernel

private theorem check084_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 12 j%5 := by decide +kernel

private theorem check084_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit 13 j%5 := by decide +kernel

theorem checks084 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C083_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C084_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check084_00 j
  · exact check084_01 j
  · exact check084_02 j
  · exact check084_03 j
  · exact check084_04 j
  · exact check084_05 j
  · exact check084_06 j
  · exact check084_07 j
  · exact check084_08 j
  · exact check084_09 j
  · exact check084_10 j
  · exact check084_11 j
  · exact check084_12 j
  · exact check084_13 j

theorem matrix_node084 : (node084 A B)=CFSGJankoTwoSelectedCaches09.C084_data.matrix 5 := by
  change (node083 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches09.C083_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoSelectedCaches09.C084_data
    CFSGJankoTwoSelectedProducts09.matrix_node083 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks084

private theorem check085_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 0 j%5 := by decide +kernel

private theorem check085_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 1 j%5 := by decide +kernel

private theorem check085_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 2 j%5 := by decide +kernel

private theorem check085_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 3 j%5 := by decide +kernel

private theorem check085_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 4 j%5 := by decide +kernel

private theorem check085_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 5 j%5 := by decide +kernel

private theorem check085_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 6 j%5 := by decide +kernel

private theorem check085_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 7 j%5 := by decide +kernel

private theorem check085_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 8 j%5 := by decide +kernel

private theorem check085_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 9 j%5 := by decide +kernel

private theorem check085_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 10 j%5 := by decide +kernel

private theorem check085_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 11 j%5 := by decide +kernel

private theorem check085_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 12 j%5 := by decide +kernel

private theorem check085_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit 13 j%5 := by decide +kernel

theorem checks085 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C084_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C085_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check085_00 j
  · exact check085_01 j
  · exact check085_02 j
  · exact check085_03 j
  · exact check085_04 j
  · exact check085_05 j
  · exact check085_06 j
  · exact check085_07 j
  · exact check085_08 j
  · exact check085_09 j
  · exact check085_10 j
  · exact check085_11 j
  · exact check085_12 j
  · exact check085_13 j

theorem matrix_node085 : (node085 A B)=CFSGJankoTwoSelectedCaches09.C085_data.matrix 5 := by
  change (node084 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches09.C084_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches09.C085_data
    CFSGJankoTwoSelectedProducts09.matrix_node084 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks085

private theorem check086_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 0 j%5 := by decide +kernel

private theorem check086_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 1 j%5 := by decide +kernel

private theorem check086_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 2 j%5 := by decide +kernel

private theorem check086_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 3 j%5 := by decide +kernel

private theorem check086_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 4 j%5 := by decide +kernel

private theorem check086_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 5 j%5 := by decide +kernel

private theorem check086_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 6 j%5 := by decide +kernel

private theorem check086_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 7 j%5 := by decide +kernel

private theorem check086_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 8 j%5 := by decide +kernel

private theorem check086_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 9 j%5 := by decide +kernel

private theorem check086_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 10 j%5 := by decide +kernel

private theorem check086_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 11 j%5 := by decide +kernel

private theorem check086_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 12 j%5 := by decide +kernel

private theorem check086_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit 13 j%5 := by decide +kernel

theorem checks086 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C085_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C086_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check086_00 j
  · exact check086_01 j
  · exact check086_02 j
  · exact check086_03 j
  · exact check086_04 j
  · exact check086_05 j
  · exact check086_06 j
  · exact check086_07 j
  · exact check086_08 j
  · exact check086_09 j
  · exact check086_10 j
  · exact check086_11 j
  · exact check086_12 j
  · exact check086_13 j

theorem matrix_node086 : (node086 A B)=CFSGJankoTwoSelectedCaches09.C086_data.matrix 5 := by
  change (node085 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches09.C085_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoSelectedCaches09.C086_data
    CFSGJankoTwoSelectedProducts09.matrix_node085 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks086

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts09

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts10
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check087_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 0 j%5 := by decide +kernel

private theorem check087_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 1 j%5 := by decide +kernel

private theorem check087_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 2 j%5 := by decide +kernel

private theorem check087_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 3 j%5 := by decide +kernel

private theorem check087_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 4 j%5 := by decide +kernel

private theorem check087_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 5 j%5 := by decide +kernel

private theorem check087_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 6 j%5 := by decide +kernel

private theorem check087_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 7 j%5 := by decide +kernel

private theorem check087_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 8 j%5 := by decide +kernel

private theorem check087_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 9 j%5 := by decide +kernel

private theorem check087_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 10 j%5 := by decide +kernel

private theorem check087_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 11 j%5 := by decide +kernel

private theorem check087_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 12 j%5 := by decide +kernel

private theorem check087_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit 13 j%5 := by decide +kernel

theorem checks087 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C086_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C087_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check087_00 j
  · exact check087_01 j
  · exact check087_02 j
  · exact check087_03 j
  · exact check087_04 j
  · exact check087_05 j
  · exact check087_06 j
  · exact check087_07 j
  · exact check087_08 j
  · exact check087_09 j
  · exact check087_10 j
  · exact check087_11 j
  · exact check087_12 j
  · exact check087_13 j

theorem matrix_node087 : (node087 A B)=CFSGJankoTwoSelectedCaches09.C087_data.matrix 5 := by
  change (node086 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches09.C086_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches09.C087_data
    CFSGJankoTwoSelectedProducts09.matrix_node086 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks087

private theorem check088_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 0*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 0 j%5 := by decide +kernel

private theorem check088_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 1*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 1 j%5 := by decide +kernel

private theorem check088_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 2*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 2 j%5 := by decide +kernel

private theorem check088_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 3*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 3 j%5 := by decide +kernel

private theorem check088_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 4*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 4 j%5 := by decide +kernel

private theorem check088_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 5*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 5 j%5 := by decide +kernel

private theorem check088_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 6*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 6 j%5 := by decide +kernel

private theorem check088_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 7*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 7 j%5 := by decide +kernel

private theorem check088_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 8*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 8 j%5 := by decide +kernel

private theorem check088_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 9*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 9 j%5 := by decide +kernel

private theorem check088_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 10*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 10 j%5 := by decide +kernel

private theorem check088_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 11*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 11 j%5 := by decide +kernel

private theorem check088_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 12*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 12 j%5 := by decide +kernel

private theorem check088_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode 13*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit 13 j%5 := by decide +kernel

theorem checks088 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C087_rowCode i*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches09.C088_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check088_00 j
  · exact check088_01 j
  · exact check088_02 j
  · exact check088_03 j
  · exact check088_04 j
  · exact check088_05 j
  · exact check088_06 j
  · exact check088_07 j
  · exact check088_08 j
  · exact check088_09 j
  · exact check088_10 j
  · exact check088_11 j
  · exact check088_12 j
  · exact check088_13 j

theorem matrix_node088 : (node088 A B)=CFSGJankoTwoSelectedCaches09.C088_data.matrix 5 := by
  change (node087 A B)*(node059 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches09.C087_data CFSGJankoTwoSelectedCaches06.C059_data CFSGJankoTwoSelectedCaches09.C088_data
    CFSGJankoTwoSelectedProducts10.matrix_node087 CFSGJankoTwoSelectedSeedPowerPilot.matrix_node059 (by decide : 14*(5-1)^2 < 256) checks088

private theorem check089_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 0 j%5 := by decide +kernel

private theorem check089_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 1 j%5 := by decide +kernel

private theorem check089_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 2 j%5 := by decide +kernel

private theorem check089_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 3 j%5 := by decide +kernel

private theorem check089_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 4 j%5 := by decide +kernel

private theorem check089_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 5 j%5 := by decide +kernel

private theorem check089_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 6 j%5 := by decide +kernel

private theorem check089_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 7 j%5 := by decide +kernel

private theorem check089_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 8 j%5 := by decide +kernel

private theorem check089_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 9 j%5 := by decide +kernel

private theorem check089_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 10 j%5 := by decide +kernel

private theorem check089_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 11 j%5 := by decide +kernel

private theorem check089_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 12 j%5 := by decide +kernel

private theorem check089_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit 13 j%5 := by decide +kernel

theorem checks089 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches09.C088_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C089_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check089_00 j
  · exact check089_01 j
  · exact check089_02 j
  · exact check089_03 j
  · exact check089_04 j
  · exact check089_05 j
  · exact check089_06 j
  · exact check089_07 j
  · exact check089_08 j
  · exact check089_09 j
  · exact check089_10 j
  · exact check089_11 j
  · exact check089_12 j
  · exact check089_13 j

theorem matrix_node089 : (node089 A B)=CFSGJankoTwoSelectedCaches10.C089_data.matrix 5 := by
  change (node088 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches09.C088_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches10.C089_data
    CFSGJankoTwoSelectedProducts10.matrix_node088 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks089

private theorem check090_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 0*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 0 j%5 := by decide +kernel

private theorem check090_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 1*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 1 j%5 := by decide +kernel

private theorem check090_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 2*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 2 j%5 := by decide +kernel

private theorem check090_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 3*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 3 j%5 := by decide +kernel

private theorem check090_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 4*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 4 j%5 := by decide +kernel

private theorem check090_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 5*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 5 j%5 := by decide +kernel

private theorem check090_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 6*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 6 j%5 := by decide +kernel

private theorem check090_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 7*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 7 j%5 := by decide +kernel

private theorem check090_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 8*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 8 j%5 := by decide +kernel

private theorem check090_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 9*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 9 j%5 := by decide +kernel

private theorem check090_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 10*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 10 j%5 := by decide +kernel

private theorem check090_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 11*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 11 j%5 := by decide +kernel

private theorem check090_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 12*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 12 j%5 := by decide +kernel

private theorem check090_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode 13*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit 13 j%5 := by decide +kernel

theorem checks090 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C089_rowCode i*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C090_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check090_00 j
  · exact check090_01 j
  · exact check090_02 j
  · exact check090_03 j
  · exact check090_04 j
  · exact check090_05 j
  · exact check090_06 j
  · exact check090_07 j
  · exact check090_08 j
  · exact check090_09 j
  · exact check090_10 j
  · exact check090_11 j
  · exact check090_12 j
  · exact check090_13 j

theorem matrix_node090 : (node090 A B)=CFSGJankoTwoSelectedCaches10.C090_data.matrix 5 := by
  change (node089 A B)*(node059 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches10.C089_data CFSGJankoTwoSelectedCaches06.C059_data CFSGJankoTwoSelectedCaches10.C090_data
    CFSGJankoTwoSelectedProducts10.matrix_node089 CFSGJankoTwoSelectedSeedPowerPilot.matrix_node059 (by decide : 14*(5-1)^2 < 256) checks090

private theorem check091_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 0 j%5 := by decide +kernel

private theorem check091_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 1 j%5 := by decide +kernel

private theorem check091_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 2 j%5 := by decide +kernel

private theorem check091_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 3 j%5 := by decide +kernel

private theorem check091_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 4 j%5 := by decide +kernel

private theorem check091_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 5 j%5 := by decide +kernel

private theorem check091_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 6 j%5 := by decide +kernel

private theorem check091_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 7 j%5 := by decide +kernel

private theorem check091_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 8 j%5 := by decide +kernel

private theorem check091_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 9 j%5 := by decide +kernel

private theorem check091_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 10 j%5 := by decide +kernel

private theorem check091_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 11 j%5 := by decide +kernel

private theorem check091_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 12 j%5 := by decide +kernel

private theorem check091_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit 13 j%5 := by decide +kernel

theorem checks091 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C090_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C091_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check091_00 j
  · exact check091_01 j
  · exact check091_02 j
  · exact check091_03 j
  · exact check091_04 j
  · exact check091_05 j
  · exact check091_06 j
  · exact check091_07 j
  · exact check091_08 j
  · exact check091_09 j
  · exact check091_10 j
  · exact check091_11 j
  · exact check091_12 j
  · exact check091_13 j

theorem matrix_node091 : (node091 A B)=CFSGJankoTwoSelectedCaches10.C091_data.matrix 5 := by
  change (node090 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches10.C090_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches10.C091_data
    CFSGJankoTwoSelectedProducts10.matrix_node090 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks091

private theorem check092_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 0 j%5 := by decide +kernel

private theorem check092_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 1 j%5 := by decide +kernel

private theorem check092_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 2 j%5 := by decide +kernel

private theorem check092_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 3 j%5 := by decide +kernel

private theorem check092_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 4 j%5 := by decide +kernel

private theorem check092_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 5 j%5 := by decide +kernel

private theorem check092_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 6 j%5 := by decide +kernel

private theorem check092_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 7 j%5 := by decide +kernel

private theorem check092_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 8 j%5 := by decide +kernel

private theorem check092_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 9 j%5 := by decide +kernel

private theorem check092_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 10 j%5 := by decide +kernel

private theorem check092_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 11 j%5 := by decide +kernel

private theorem check092_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 12 j%5 := by decide +kernel

private theorem check092_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit 13 j%5 := by decide +kernel

theorem checks092 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C091_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C092_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check092_00 j
  · exact check092_01 j
  · exact check092_02 j
  · exact check092_03 j
  · exact check092_04 j
  · exact check092_05 j
  · exact check092_06 j
  · exact check092_07 j
  · exact check092_08 j
  · exact check092_09 j
  · exact check092_10 j
  · exact check092_11 j
  · exact check092_12 j
  · exact check092_13 j

theorem matrix_node092 : (node092 A B)=CFSGJankoTwoSelectedCaches10.C092_data.matrix 5 := by
  change (node091 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches10.C091_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoSelectedCaches10.C092_data
    CFSGJankoTwoSelectedProducts10.matrix_node091 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks092

private theorem check093_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 0 j%5 := by decide +kernel

private theorem check093_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 1 j%5 := by decide +kernel

private theorem check093_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 2 j%5 := by decide +kernel

private theorem check093_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 3 j%5 := by decide +kernel

private theorem check093_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 4 j%5 := by decide +kernel

private theorem check093_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 5 j%5 := by decide +kernel

private theorem check093_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 6 j%5 := by decide +kernel

private theorem check093_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 7 j%5 := by decide +kernel

private theorem check093_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 8 j%5 := by decide +kernel

private theorem check093_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 9 j%5 := by decide +kernel

private theorem check093_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 10 j%5 := by decide +kernel

private theorem check093_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 11 j%5 := by decide +kernel

private theorem check093_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 12 j%5 := by decide +kernel

private theorem check093_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit 13 j%5 := by decide +kernel

theorem checks093 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C092_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C093_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check093_00 j
  · exact check093_01 j
  · exact check093_02 j
  · exact check093_03 j
  · exact check093_04 j
  · exact check093_05 j
  · exact check093_06 j
  · exact check093_07 j
  · exact check093_08 j
  · exact check093_09 j
  · exact check093_10 j
  · exact check093_11 j
  · exact check093_12 j
  · exact check093_13 j

theorem matrix_node093 : (node093 A B)=CFSGJankoTwoSelectedCaches10.C093_data.matrix 5 := by
  change (node092 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches10.C092_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoSelectedCaches10.C093_data
    CFSGJankoTwoSelectedProducts10.matrix_node092 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks093

private theorem check094_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 0*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 0 j%5 := by decide +kernel

private theorem check094_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 1*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 1 j%5 := by decide +kernel

private theorem check094_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 2*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 2 j%5 := by decide +kernel

private theorem check094_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 3*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 3 j%5 := by decide +kernel

private theorem check094_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 4*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 4 j%5 := by decide +kernel

private theorem check094_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 5*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 5 j%5 := by decide +kernel

private theorem check094_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 6*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 6 j%5 := by decide +kernel

private theorem check094_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 7*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 7 j%5 := by decide +kernel

private theorem check094_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 8*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 8 j%5 := by decide +kernel

private theorem check094_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 9*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 9 j%5 := by decide +kernel

private theorem check094_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 10*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 10 j%5 := by decide +kernel

private theorem check094_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 11*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 11 j%5 := by decide +kernel

private theorem check094_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 12*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 12 j%5 := by decide +kernel

private theorem check094_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode 13*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 13 j%5 := by decide +kernel

theorem checks094 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C093_rowCode i*CFSGJankoTwoSelectedCaches06.C059_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check094_00 j
  · exact check094_01 j
  · exact check094_02 j
  · exact check094_03 j
  · exact check094_04 j
  · exact check094_05 j
  · exact check094_06 j
  · exact check094_07 j
  · exact check094_08 j
  · exact check094_09 j
  · exact check094_10 j
  · exact check094_11 j
  · exact check094_12 j
  · exact check094_13 j

theorem matrix_node094 : (node094 A B)=CFSGJankoTwoSelectedCaches10.C094_data.matrix 5 := by
  change (node093 A B)*(node059 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches10.C093_data CFSGJankoTwoSelectedCaches06.C059_data CFSGJankoTwoSelectedCaches10.C094_data
    CFSGJankoTwoSelectedProducts10.matrix_node093 CFSGJankoTwoSelectedSeedPowerPilot.matrix_node059 (by decide : 14*(5-1)^2 < 256) checks094

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts10

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts11
open MatrixKroneckerProductReflection
open CFSGJankoTwoSelectedPositiveWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check095_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 0*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 0 j%5 := by decide +kernel

private theorem check095_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 1*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 1 j%5 := by decide +kernel

private theorem check095_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 2*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 2 j%5 := by decide +kernel

private theorem check095_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 3*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 3 j%5 := by decide +kernel

private theorem check095_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 4*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 4 j%5 := by decide +kernel

private theorem check095_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 5*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 5 j%5 := by decide +kernel

private theorem check095_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 6*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 6 j%5 := by decide +kernel

private theorem check095_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 7*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 7 j%5 := by decide +kernel

private theorem check095_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 8*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 8 j%5 := by decide +kernel

private theorem check095_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 9*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 9 j%5 := by decide +kernel

private theorem check095_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 10*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 10 j%5 := by decide +kernel

private theorem check095_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 11*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 11 j%5 := by decide +kernel

private theorem check095_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 12*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 12 j%5 := by decide +kernel

private theorem check095_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode 13*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit 13 j%5 := by decide +kernel

theorem checks095 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches07.C070_rowCode i*CFSGJankoTwoSelectedCaches07.C070_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C095_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check095_00 j
  · exact check095_01 j
  · exact check095_02 j
  · exact check095_03 j
  · exact check095_04 j
  · exact check095_05 j
  · exact check095_06 j
  · exact check095_07 j
  · exact check095_08 j
  · exact check095_09 j
  · exact check095_10 j
  · exact check095_11 j
  · exact check095_12 j
  · exact check095_13 j

theorem matrix_node095 : (node095 A B)=CFSGJankoTwoSelectedCaches11.C095_data.matrix 5 := by
  change (node070 A B)*(node070 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches07.C070_data CFSGJankoTwoSelectedCaches07.C070_data CFSGJankoTwoSelectedCaches11.C095_data
    CFSGJankoTwoSelectedProducts07.matrix_node070 CFSGJankoTwoSelectedProducts07.matrix_node070 (by decide : 14*(5-1)^2 < 256) checks095

private theorem check096_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 0*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 0 j%5 := by decide +kernel

private theorem check096_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 1*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 1 j%5 := by decide +kernel

private theorem check096_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 2*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 2 j%5 := by decide +kernel

private theorem check096_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 3*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 3 j%5 := by decide +kernel

private theorem check096_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 4*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 4 j%5 := by decide +kernel

private theorem check096_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 5*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 5 j%5 := by decide +kernel

private theorem check096_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 6*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 6 j%5 := by decide +kernel

private theorem check096_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 7*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 7 j%5 := by decide +kernel

private theorem check096_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 8*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 8 j%5 := by decide +kernel

private theorem check096_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 9*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 9 j%5 := by decide +kernel

private theorem check096_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 10*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 10 j%5 := by decide +kernel

private theorem check096_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 11*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 11 j%5 := by decide +kernel

private theorem check096_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 12*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 12 j%5 := by decide +kernel

private theorem check096_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode 13*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 13 j%5 := by decide +kernel

theorem checks096 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C095_rowCode i*CFSGJankoTwoSelectedCaches11.C095_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check096_00 j
  · exact check096_01 j
  · exact check096_02 j
  · exact check096_03 j
  · exact check096_04 j
  · exact check096_05 j
  · exact check096_06 j
  · exact check096_07 j
  · exact check096_08 j
  · exact check096_09 j
  · exact check096_10 j
  · exact check096_11 j
  · exact check096_12 j
  · exact check096_13 j

theorem matrix_node096 : (node096 A B)=CFSGJankoTwoSelectedCaches11.C096_data.matrix 5 := by
  change (node095 A B)*(node095 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches11.C095_data CFSGJankoTwoSelectedCaches11.C095_data CFSGJankoTwoSelectedCaches11.C096_data
    CFSGJankoTwoSelectedProducts11.matrix_node095 CFSGJankoTwoSelectedProducts11.matrix_node095 (by decide : 14*(5-1)^2 < 256) checks096

private theorem check097_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 0*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 0 j%5 := by decide +kernel

private theorem check097_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 1*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 1 j%5 := by decide +kernel

private theorem check097_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 2*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 2 j%5 := by decide +kernel

private theorem check097_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 3*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 3 j%5 := by decide +kernel

private theorem check097_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 4*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 4 j%5 := by decide +kernel

private theorem check097_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 5*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 5 j%5 := by decide +kernel

private theorem check097_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 6*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 6 j%5 := by decide +kernel

private theorem check097_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 7*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 7 j%5 := by decide +kernel

private theorem check097_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 8*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 8 j%5 := by decide +kernel

private theorem check097_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 9*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 9 j%5 := by decide +kernel

private theorem check097_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 10*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 10 j%5 := by decide +kernel

private theorem check097_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 11*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 11 j%5 := by decide +kernel

private theorem check097_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 12*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 12 j%5 := by decide +kernel

private theorem check097_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 13*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit 13 j%5 := by decide +kernel

theorem checks097 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode i*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C096_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check097_00 j
  · exact check097_01 j
  · exact check097_02 j
  · exact check097_03 j
  · exact check097_04 j
  · exact check097_05 j
  · exact check097_06 j
  · exact check097_07 j
  · exact check097_08 j
  · exact check097_09 j
  · exact check097_10 j
  · exact check097_11 j
  · exact check097_12 j
  · exact check097_13 j

theorem matrix_node097 : (node097 A B)=CFSGJankoTwoSelectedCaches11.C096_data.matrix 5 := by
  change (node002 A B)*(node096 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.I_data CFSGJankoTwoSelectedCaches11.C096_data CFSGJankoTwoSelectedCaches11.C096_data
    (show (1 : Matrix (Fin 14) (Fin 14) (ZMod 5))=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 from CFSGJankoTwoSelectedBaseCaches.identity_binding.symm) CFSGJankoTwoSelectedProducts11.matrix_node096 (by decide : 14*(5-1)^2 < 256) checks097

private theorem check098_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 0*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 0 j%5 := by decide +kernel

private theorem check098_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 1*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 1 j%5 := by decide +kernel

private theorem check098_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 2*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 2 j%5 := by decide +kernel

private theorem check098_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 3*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 3 j%5 := by decide +kernel

private theorem check098_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 4*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 4 j%5 := by decide +kernel

private theorem check098_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 5*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 5 j%5 := by decide +kernel

private theorem check098_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 6*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 6 j%5 := by decide +kernel

private theorem check098_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 7*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 7 j%5 := by decide +kernel

private theorem check098_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 8*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 8 j%5 := by decide +kernel

private theorem check098_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 9*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 9 j%5 := by decide +kernel

private theorem check098_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 10*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 10 j%5 := by decide +kernel

private theorem check098_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 11*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 11 j%5 := by decide +kernel

private theorem check098_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 12*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 12 j%5 := by decide +kernel

private theorem check098_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 13*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit 13 j%5 := by decide +kernel

theorem checks098 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode i*CFSGJankoTwoSelectedCaches11.C096_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C098_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check098_00 j
  · exact check098_01 j
  · exact check098_02 j
  · exact check098_03 j
  · exact check098_04 j
  · exact check098_05 j
  · exact check098_06 j
  · exact check098_07 j
  · exact check098_08 j
  · exact check098_09 j
  · exact check098_10 j
  · exact check098_11 j
  · exact check098_12 j
  · exact check098_13 j

theorem matrix_node098 : (node098 A B)=CFSGJankoTwoSelectedCaches11.C098_data.matrix 5 := by
  change (node096 A B)*(node096 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches11.C096_data CFSGJankoTwoSelectedCaches11.C096_data CFSGJankoTwoSelectedCaches11.C098_data
    CFSGJankoTwoSelectedProducts11.matrix_node096 CFSGJankoTwoSelectedProducts11.matrix_node096 (by decide : 14*(5-1)^2 < 256) checks098

private theorem check099_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 0*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 0 j%5 := by decide +kernel

private theorem check099_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 1*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 1 j%5 := by decide +kernel

private theorem check099_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 2*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 2 j%5 := by decide +kernel

private theorem check099_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 3*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 3 j%5 := by decide +kernel

private theorem check099_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 4*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 4 j%5 := by decide +kernel

private theorem check099_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 5*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 5 j%5 := by decide +kernel

private theorem check099_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 6*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 6 j%5 := by decide +kernel

private theorem check099_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 7*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 7 j%5 := by decide +kernel

private theorem check099_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 8*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 8 j%5 := by decide +kernel

private theorem check099_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 9*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 9 j%5 := by decide +kernel

private theorem check099_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 10*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 10 j%5 := by decide +kernel

private theorem check099_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 11*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 11 j%5 := by decide +kernel

private theorem check099_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 12*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 12 j%5 := by decide +kernel

private theorem check099_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode 13*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 13 j%5 := by decide +kernel

theorem checks099 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches11.C096_rowCode i*CFSGJankoTwoSelectedCaches11.C098_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check099_00 j
  · exact check099_01 j
  · exact check099_02 j
  · exact check099_03 j
  · exact check099_04 j
  · exact check099_05 j
  · exact check099_06 j
  · exact check099_07 j
  · exact check099_08 j
  · exact check099_09 j
  · exact check099_10 j
  · exact check099_11 j
  · exact check099_12 j
  · exact check099_13 j

theorem matrix_node099 : (node099 A B)=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 := by
  change (node097 A B)*(node098 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches11.C096_data CFSGJankoTwoSelectedCaches11.C098_data CFSGJankoTwoSelectedBaseCaches.I_data
    CFSGJankoTwoSelectedProducts11.matrix_node097 CFSGJankoTwoSelectedProducts11.matrix_node098 (by decide : 14*(5-1)^2 < 256) checks099

private theorem check100_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 0*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 0 j%5 := by decide +kernel

private theorem check100_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 1*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 1 j%5 := by decide +kernel

private theorem check100_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 2*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 2 j%5 := by decide +kernel

private theorem check100_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 3*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 3 j%5 := by decide +kernel

private theorem check100_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 4*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 4 j%5 := by decide +kernel

private theorem check100_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 5*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 5 j%5 := by decide +kernel

private theorem check100_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 6*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 6 j%5 := by decide +kernel

private theorem check100_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 7*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 7 j%5 := by decide +kernel

private theorem check100_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 8*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 8 j%5 := by decide +kernel

private theorem check100_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 9*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 9 j%5 := by decide +kernel

private theorem check100_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 10*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 10 j%5 := by decide +kernel

private theorem check100_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 11*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 11 j%5 := by decide +kernel

private theorem check100_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 12*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 12 j%5 := by decide +kernel

private theorem check100_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 13*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit 13 j%5 := by decide +kernel

theorem checks100 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode i*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches10.C094_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check100_00 j
  · exact check100_01 j
  · exact check100_02 j
  · exact check100_03 j
  · exact check100_04 j
  · exact check100_05 j
  · exact check100_06 j
  · exact check100_07 j
  · exact check100_08 j
  · exact check100_09 j
  · exact check100_10 j
  · exact check100_11 j
  · exact check100_12 j
  · exact check100_13 j

theorem matrix_node100 : (node100 A B)=CFSGJankoTwoSelectedCaches10.C094_data.matrix 5 := by
  change (node002 A B)*(node094 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.I_data CFSGJankoTwoSelectedCaches10.C094_data CFSGJankoTwoSelectedCaches10.C094_data
    (show (1 : Matrix (Fin 14) (Fin 14) (ZMod 5))=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 from CFSGJankoTwoSelectedBaseCaches.identity_binding.symm) CFSGJankoTwoSelectedProducts10.matrix_node094 (by decide : 14*(5-1)^2 < 256) checks100

private theorem check101_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 0*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 0 j%5 := by decide +kernel

private theorem check101_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 1*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 1 j%5 := by decide +kernel

private theorem check101_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 2*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 2 j%5 := by decide +kernel

private theorem check101_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 3*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 3 j%5 := by decide +kernel

private theorem check101_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 4*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 4 j%5 := by decide +kernel

private theorem check101_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 5*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 5 j%5 := by decide +kernel

private theorem check101_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 6*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 6 j%5 := by decide +kernel

private theorem check101_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 7*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 7 j%5 := by decide +kernel

private theorem check101_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 8*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 8 j%5 := by decide +kernel

private theorem check101_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 9*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 9 j%5 := by decide +kernel

private theorem check101_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 10*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 10 j%5 := by decide +kernel

private theorem check101_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 11*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 11 j%5 := by decide +kernel

private theorem check101_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 12*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 12 j%5 := by decide +kernel

private theorem check101_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 13*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit 13 j%5 := by decide +kernel

theorem checks101 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode i*CFSGJankoTwoSelectedCaches10.C094_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedCaches11.C101_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check101_00 j
  · exact check101_01 j
  · exact check101_02 j
  · exact check101_03 j
  · exact check101_04 j
  · exact check101_05 j
  · exact check101_06 j
  · exact check101_07 j
  · exact check101_08 j
  · exact check101_09 j
  · exact check101_10 j
  · exact check101_11 j
  · exact check101_12 j
  · exact check101_13 j

theorem matrix_node101 : (node101 A B)=CFSGJankoTwoSelectedCaches11.C101_data.matrix 5 := by
  change (node094 A B)*(node094 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches10.C094_data CFSGJankoTwoSelectedCaches10.C094_data CFSGJankoTwoSelectedCaches11.C101_data
    CFSGJankoTwoSelectedProducts10.matrix_node094 CFSGJankoTwoSelectedProducts10.matrix_node094 (by decide : 14*(5-1)^2 < 256) checks101

private theorem check102_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 0*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 0 j%5 := by decide +kernel

private theorem check102_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 1*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 1 j%5 := by decide +kernel

private theorem check102_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 2*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 2 j%5 := by decide +kernel

private theorem check102_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 3*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 3 j%5 := by decide +kernel

private theorem check102_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 4*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 4 j%5 := by decide +kernel

private theorem check102_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 5*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 5 j%5 := by decide +kernel

private theorem check102_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 6*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 6 j%5 := by decide +kernel

private theorem check102_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 7*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 7 j%5 := by decide +kernel

private theorem check102_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 8*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 8 j%5 := by decide +kernel

private theorem check102_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 9*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 9 j%5 := by decide +kernel

private theorem check102_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 10*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 10 j%5 := by decide +kernel

private theorem check102_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 11*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 11 j%5 := by decide +kernel

private theorem check102_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 12*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 12 j%5 := by decide +kernel

private theorem check102_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode 13*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit 13 j%5 := by decide +kernel

theorem checks102 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedCaches10.C094_rowCode i*CFSGJankoTwoSelectedCaches11.C101_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.I_digit i j%5 := by
  intro i j
  fin_cases i
  · exact check102_00 j
  · exact check102_01 j
  · exact check102_02 j
  · exact check102_03 j
  · exact check102_04 j
  · exact check102_05 j
  · exact check102_06 j
  · exact check102_07 j
  · exact check102_08 j
  · exact check102_09 j
  · exact check102_10 j
  · exact check102_11 j
  · exact check102_12 j
  · exact check102_13 j

theorem matrix_node102 : (node102 A B)=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 := by
  change (node100 A B)*(node101 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedCaches10.C094_data CFSGJankoTwoSelectedCaches11.C101_data CFSGJankoTwoSelectedBaseCaches.I_data
    CFSGJankoTwoSelectedProducts11.matrix_node100 CFSGJankoTwoSelectedProducts11.matrix_node101 (by decide : 14*(5-1)^2 < 256) checks102

end SymmetricSubgroupAsymptotics.CFSGJankoTwoSelectedProducts11

end

end
