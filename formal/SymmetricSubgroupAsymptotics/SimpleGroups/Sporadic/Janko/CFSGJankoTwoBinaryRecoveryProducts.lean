import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoBinaryRecoveryWords
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoSelectedBaseCaches
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoBinaryRecoveryCaches
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoBinaryRecoveryProductPilot
import Mathlib.Tactic.FinCases
section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts00
open MatrixKroneckerProductReflection
open CFSGJankoTwoBinaryRecoveryWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check005_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 0 j%5 := by decide +kernel

private theorem check005_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 1 j%5 := by decide +kernel

private theorem check005_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 2 j%5 := by decide +kernel

private theorem check005_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 3 j%5 := by decide +kernel

private theorem check005_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 4 j%5 := by decide +kernel

private theorem check005_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 5 j%5 := by decide +kernel

private theorem check005_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 6 j%5 := by decide +kernel

private theorem check005_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 7 j%5 := by decide +kernel

private theorem check005_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 8 j%5 := by decide +kernel

private theorem check005_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 9 j%5 := by decide +kernel

private theorem check005_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 10 j%5 := by decide +kernel

private theorem check005_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 11 j%5 := by decide +kernel

private theorem check005_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 12 j%5 := by decide +kernel

private theorem check005_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 13 j%5 := by decide +kernel

theorem checks005 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C004_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit i j%5 := by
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

theorem matrix_node005 : (node005 A B)=CFSGJankoTwoBinaryRecoveryCaches00.C005_data.matrix 5 := by
  change (node004 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches00.C004_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoBinaryRecoveryCaches00.C005_data
    CFSGJankoTwoBinaryRecoveryProductPilot.matrix_node004 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks005

private theorem check006_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 0 j%5 := by decide +kernel

private theorem check006_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 1 j%5 := by decide +kernel

private theorem check006_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 2 j%5 := by decide +kernel

private theorem check006_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 3 j%5 := by decide +kernel

private theorem check006_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 4 j%5 := by decide +kernel

private theorem check006_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 5 j%5 := by decide +kernel

private theorem check006_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 6 j%5 := by decide +kernel

private theorem check006_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 7 j%5 := by decide +kernel

private theorem check006_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 8 j%5 := by decide +kernel

private theorem check006_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 9 j%5 := by decide +kernel

private theorem check006_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 10 j%5 := by decide +kernel

private theorem check006_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 11 j%5 := by decide +kernel

private theorem check006_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 12 j%5 := by decide +kernel

private theorem check006_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit 13 j%5 := by decide +kernel

theorem checks006 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.A_rowCode i*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C006_digit i j%5 := by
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

theorem matrix_node006 : (node006 A B)=CFSGJankoTwoBinaryRecoveryCaches00.C006_data.matrix 5 := by
  change (node000 A B)*(node005 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoBinaryRecoveryCaches00.C005_data CFSGJankoTwoBinaryRecoveryCaches00.C006_data
    CFSGJankoTwoSelectedBaseCaches.A_source_binding CFSGJankoTwoBinaryRecoveryProducts00.matrix_node005 (by decide : 14*(5-1)^2 < 256) checks006

private theorem check007_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 0 j%5 := by decide +kernel

private theorem check007_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 1 j%5 := by decide +kernel

private theorem check007_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 2 j%5 := by decide +kernel

private theorem check007_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 3 j%5 := by decide +kernel

private theorem check007_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 4 j%5 := by decide +kernel

private theorem check007_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 5 j%5 := by decide +kernel

private theorem check007_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 6 j%5 := by decide +kernel

private theorem check007_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 7 j%5 := by decide +kernel

private theorem check007_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 8 j%5 := by decide +kernel

private theorem check007_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 9 j%5 := by decide +kernel

private theorem check007_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 10 j%5 := by decide +kernel

private theorem check007_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 11 j%5 := by decide +kernel

private theorem check007_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 12 j%5 := by decide +kernel

private theorem check007_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit 13 j%5 := by decide +kernel

theorem checks007 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C006_rowCode i*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C007_digit i j%5 := by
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

theorem matrix_node007 : (node007 A B)=CFSGJankoTwoBinaryRecoveryCaches01.C007_data.matrix 5 := by
  change (node006 A B)*(node006 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches00.C006_data CFSGJankoTwoBinaryRecoveryCaches00.C006_data CFSGJankoTwoBinaryRecoveryCaches01.C007_data
    CFSGJankoTwoBinaryRecoveryProducts00.matrix_node006 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node006 (by decide : 14*(5-1)^2 < 256) checks007

private theorem check008_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 0 j%5 := by decide +kernel

private theorem check008_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 1 j%5 := by decide +kernel

private theorem check008_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 2 j%5 := by decide +kernel

private theorem check008_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 3 j%5 := by decide +kernel

private theorem check008_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 4 j%5 := by decide +kernel

private theorem check008_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 5 j%5 := by decide +kernel

private theorem check008_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 6 j%5 := by decide +kernel

private theorem check008_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 7 j%5 := by decide +kernel

private theorem check008_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 8 j%5 := by decide +kernel

private theorem check008_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 9 j%5 := by decide +kernel

private theorem check008_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 10 j%5 := by decide +kernel

private theorem check008_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 11 j%5 := by decide +kernel

private theorem check008_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 12 j%5 := by decide +kernel

private theorem check008_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit 13 j%5 := by decide +kernel

theorem checks008 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C007_rowCode i*CFSGJankoTwoBinaryRecoveryCaches00.C006_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C008_digit i j%5 := by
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

theorem matrix_node008 : (node008 A B)=CFSGJankoTwoBinaryRecoveryCaches01.C008_data.matrix 5 := by
  change (node007 A B)*(node006 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches01.C007_data CFSGJankoTwoBinaryRecoveryCaches00.C006_data CFSGJankoTwoBinaryRecoveryCaches01.C008_data
    CFSGJankoTwoBinaryRecoveryProducts00.matrix_node007 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node006 (by decide : 14*(5-1)^2 < 256) checks008

private theorem check009_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 0 j%5 := by decide +kernel

private theorem check009_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 1 j%5 := by decide +kernel

private theorem check009_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 2 j%5 := by decide +kernel

private theorem check009_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 3 j%5 := by decide +kernel

private theorem check009_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 4 j%5 := by decide +kernel

private theorem check009_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 5 j%5 := by decide +kernel

private theorem check009_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 6 j%5 := by decide +kernel

private theorem check009_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 7 j%5 := by decide +kernel

private theorem check009_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 8 j%5 := by decide +kernel

private theorem check009_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 9 j%5 := by decide +kernel

private theorem check009_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 10 j%5 := by decide +kernel

private theorem check009_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 11 j%5 := by decide +kernel

private theorem check009_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 12 j%5 := by decide +kernel

private theorem check009_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit 13 j%5 := by decide +kernel

theorem checks009 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C008_rowCode i*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C009_digit i j%5 := by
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

theorem matrix_node009 : (node009 A B)=CFSGJankoTwoBinaryRecoveryCaches01.C009_data.matrix 5 := by
  change (node008 A B)*(node008 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches01.C008_data CFSGJankoTwoBinaryRecoveryCaches01.C008_data CFSGJankoTwoBinaryRecoveryCaches01.C009_data
    CFSGJankoTwoBinaryRecoveryProducts00.matrix_node008 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node008 (by decide : 14*(5-1)^2 < 256) checks009

private theorem check010_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 0 j%5 := by decide +kernel

private theorem check010_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 1 j%5 := by decide +kernel

private theorem check010_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 2 j%5 := by decide +kernel

private theorem check010_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 3 j%5 := by decide +kernel

private theorem check010_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 4 j%5 := by decide +kernel

private theorem check010_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 5 j%5 := by decide +kernel

private theorem check010_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 6 j%5 := by decide +kernel

private theorem check010_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 7 j%5 := by decide +kernel

private theorem check010_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 8 j%5 := by decide +kernel

private theorem check010_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 9 j%5 := by decide +kernel

private theorem check010_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 10 j%5 := by decide +kernel

private theorem check010_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 11 j%5 := by decide +kernel

private theorem check010_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 12 j%5 := by decide +kernel

private theorem check010_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit 13 j%5 := by decide +kernel

theorem checks010 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches01.C009_rowCode i*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches01.C010_digit i j%5 := by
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

theorem matrix_node010 : (node010 A B)=CFSGJankoTwoBinaryRecoveryCaches01.C010_data.matrix 5 := by
  change (node009 A B)*(node008 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches01.C009_data CFSGJankoTwoBinaryRecoveryCaches01.C008_data CFSGJankoTwoBinaryRecoveryCaches01.C010_data
    CFSGJankoTwoBinaryRecoveryProducts00.matrix_node009 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node008 (by decide : 14*(5-1)^2 < 256) checks010

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts00

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts01
open MatrixKroneckerProductReflection
open CFSGJankoTwoBinaryRecoveryWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check011_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 0 j%5 := by decide +kernel

private theorem check011_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 1 j%5 := by decide +kernel

private theorem check011_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 2 j%5 := by decide +kernel

private theorem check011_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 3 j%5 := by decide +kernel

private theorem check011_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 4 j%5 := by decide +kernel

private theorem check011_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 5 j%5 := by decide +kernel

private theorem check011_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 6 j%5 := by decide +kernel

private theorem check011_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 7 j%5 := by decide +kernel

private theorem check011_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 8 j%5 := by decide +kernel

private theorem check011_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 9 j%5 := by decide +kernel

private theorem check011_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 10 j%5 := by decide +kernel

private theorem check011_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 11 j%5 := by decide +kernel

private theorem check011_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 12 j%5 := by decide +kernel

private theorem check011_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit 13 j%5 := by decide +kernel

theorem checks011 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C003_rowCode i*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C011_digit i j%5 := by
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

theorem matrix_node011 : (node011 A B)=CFSGJankoTwoBinaryRecoveryCaches02.C011_data.matrix 5 := by
  change (node003 A B)*(node008 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches00.C003_data CFSGJankoTwoBinaryRecoveryCaches01.C008_data CFSGJankoTwoBinaryRecoveryCaches02.C011_data
    CFSGJankoTwoBinaryRecoveryProductPilot.matrix_node003 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node008 (by decide : 14*(5-1)^2 < 256) checks011

private theorem check012_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 0*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 0 j%5 := by decide +kernel

private theorem check012_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 1*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 1 j%5 := by decide +kernel

private theorem check012_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 2*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 2 j%5 := by decide +kernel

private theorem check012_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 3*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 3 j%5 := by decide +kernel

private theorem check012_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 4*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 4 j%5 := by decide +kernel

private theorem check012_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 5*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 5 j%5 := by decide +kernel

private theorem check012_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 6*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 6 j%5 := by decide +kernel

private theorem check012_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 7*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 7 j%5 := by decide +kernel

private theorem check012_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 8*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 8 j%5 := by decide +kernel

private theorem check012_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 9*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 9 j%5 := by decide +kernel

private theorem check012_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 10*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 10 j%5 := by decide +kernel

private theorem check012_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 11*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 11 j%5 := by decide +kernel

private theorem check012_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 12*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 12 j%5 := by decide +kernel

private theorem check012_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode 13*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit 13 j%5 := by decide +kernel

theorem checks012 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C011_rowCode i*CFSGJankoTwoSelectedBaseCaches.B_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C012_digit i j%5 := by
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

theorem matrix_node012 : (node012 A B)=CFSGJankoTwoBinaryRecoveryCaches02.C012_data.matrix 5 := by
  change (node011 A B)*(node001 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches02.C011_data CFSGJankoTwoSelectedBaseCaches.B_data CFSGJankoTwoBinaryRecoveryCaches02.C012_data
    CFSGJankoTwoBinaryRecoveryProducts01.matrix_node011 CFSGJankoTwoSelectedBaseCaches.B_source_binding (by decide : 14*(5-1)^2 < 256) checks012

private theorem check013_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 0 j%5 := by decide +kernel

private theorem check013_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 1 j%5 := by decide +kernel

private theorem check013_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 2 j%5 := by decide +kernel

private theorem check013_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 3 j%5 := by decide +kernel

private theorem check013_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 4 j%5 := by decide +kernel

private theorem check013_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 5 j%5 := by decide +kernel

private theorem check013_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 6 j%5 := by decide +kernel

private theorem check013_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 7 j%5 := by decide +kernel

private theorem check013_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 8 j%5 := by decide +kernel

private theorem check013_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 9 j%5 := by decide +kernel

private theorem check013_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 10 j%5 := by decide +kernel

private theorem check013_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 11 j%5 := by decide +kernel

private theorem check013_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 12 j%5 := by decide +kernel

private theorem check013_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit 13 j%5 := by decide +kernel

theorem checks013 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C012_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C013_digit i j%5 := by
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

theorem matrix_node013 : (node013 A B)=CFSGJankoTwoBinaryRecoveryCaches02.C013_data.matrix 5 := by
  change (node012 A B)*(node012 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches02.C012_data CFSGJankoTwoBinaryRecoveryCaches02.C012_data CFSGJankoTwoBinaryRecoveryCaches02.C013_data
    CFSGJankoTwoBinaryRecoveryProducts01.matrix_node012 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node012 (by decide : 14*(5-1)^2 < 256) checks013

private theorem check014_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 0 j%5 := by decide +kernel

private theorem check014_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 1 j%5 := by decide +kernel

private theorem check014_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 2 j%5 := by decide +kernel

private theorem check014_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 3 j%5 := by decide +kernel

private theorem check014_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 4 j%5 := by decide +kernel

private theorem check014_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 5 j%5 := by decide +kernel

private theorem check014_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 6 j%5 := by decide +kernel

private theorem check014_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 7 j%5 := by decide +kernel

private theorem check014_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 8 j%5 := by decide +kernel

private theorem check014_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 9 j%5 := by decide +kernel

private theorem check014_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 10 j%5 := by decide +kernel

private theorem check014_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 11 j%5 := by decide +kernel

private theorem check014_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 12 j%5 := by decide +kernel

private theorem check014_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit 13 j%5 := by decide +kernel

theorem checks014 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches02.C013_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches02.C014_digit i j%5 := by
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

theorem matrix_node014 : (node014 A B)=CFSGJankoTwoBinaryRecoveryCaches02.C014_data.matrix 5 := by
  change (node013 A B)*(node012 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches02.C013_data CFSGJankoTwoBinaryRecoveryCaches02.C012_data CFSGJankoTwoBinaryRecoveryCaches02.C014_data
    CFSGJankoTwoBinaryRecoveryProducts01.matrix_node013 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node012 (by decide : 14*(5-1)^2 < 256) checks014

private theorem check015_00 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 0 j%5 := by decide +kernel

private theorem check015_01 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 1 j%5 := by decide +kernel

private theorem check015_02 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 2 j%5 := by decide +kernel

private theorem check015_03 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 3 j%5 := by decide +kernel

private theorem check015_04 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 4 j%5 := by decide +kernel

private theorem check015_05 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 5 j%5 := by decide +kernel

private theorem check015_06 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 6 j%5 := by decide +kernel

private theorem check015_07 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 7 j%5 := by decide +kernel

private theorem check015_08 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 8 j%5 := by decide +kernel

private theorem check015_09 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 9 j%5 := by decide +kernel

private theorem check015_10 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 10 j%5 := by decide +kernel

private theorem check015_11 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 11 j%5 := by decide +kernel

private theorem check015_12 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 12 j%5 := by decide +kernel

private theorem check015_13 : ∀ j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit 13 j%5 := by decide +kernel

theorem checks015 : ∀ i j : Fin 14, (((CFSGJankoTwoSelectedBaseCaches.I_rowCode i*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches00.C005_digit i j%5 := by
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

theorem matrix_node015 : (node015 A B)=CFSGJankoTwoBinaryRecoveryCaches00.C005_data.matrix 5 := by
  change (node002 A B)*(node005 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoSelectedBaseCaches.I_data CFSGJankoTwoBinaryRecoveryCaches00.C005_data CFSGJankoTwoBinaryRecoveryCaches00.C005_data
    (show (1 : Matrix (Fin 14) (Fin 14) (ZMod 5))=CFSGJankoTwoSelectedBaseCaches.I_data.matrix 5 from CFSGJankoTwoSelectedBaseCaches.identity_binding.symm) CFSGJankoTwoBinaryRecoveryProducts00.matrix_node005 (by decide : 14*(5-1)^2 < 256) checks015

private theorem check016_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 0 j%5 := by decide +kernel

private theorem check016_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 1 j%5 := by decide +kernel

private theorem check016_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 2 j%5 := by decide +kernel

private theorem check016_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 3 j%5 := by decide +kernel

private theorem check016_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 4 j%5 := by decide +kernel

private theorem check016_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 5 j%5 := by decide +kernel

private theorem check016_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 6 j%5 := by decide +kernel

private theorem check016_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 7 j%5 := by decide +kernel

private theorem check016_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 8 j%5 := by decide +kernel

private theorem check016_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 9 j%5 := by decide +kernel

private theorem check016_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 10 j%5 := by decide +kernel

private theorem check016_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 11 j%5 := by decide +kernel

private theorem check016_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 12 j%5 := by decide +kernel

private theorem check016_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit 13 j%5 := by decide +kernel

theorem checks016 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches00.C005_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C016_digit i j%5 := by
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

theorem matrix_node016 : (node016 A B)=CFSGJankoTwoBinaryRecoveryCaches03.C016_data.matrix 5 := by
  change (node015 A B)*(node012 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches00.C005_data CFSGJankoTwoBinaryRecoveryCaches02.C012_data CFSGJankoTwoBinaryRecoveryCaches03.C016_data
    CFSGJankoTwoBinaryRecoveryProducts01.matrix_node015 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node012 (by decide : 14*(5-1)^2 < 256) checks016

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts01

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts02
open MatrixKroneckerProductReflection
open CFSGJankoTwoBinaryRecoveryWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check017_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 0 j%5 := by decide +kernel

private theorem check017_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 1 j%5 := by decide +kernel

private theorem check017_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 2 j%5 := by decide +kernel

private theorem check017_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 3 j%5 := by decide +kernel

private theorem check017_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 4 j%5 := by decide +kernel

private theorem check017_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 5 j%5 := by decide +kernel

private theorem check017_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 6 j%5 := by decide +kernel

private theorem check017_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 7 j%5 := by decide +kernel

private theorem check017_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 8 j%5 := by decide +kernel

private theorem check017_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 9 j%5 := by decide +kernel

private theorem check017_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 10 j%5 := by decide +kernel

private theorem check017_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 11 j%5 := by decide +kernel

private theorem check017_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 12 j%5 := by decide +kernel

private theorem check017_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit 13 j%5 := by decide +kernel

theorem checks017 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C016_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C017_digit i j%5 := by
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

theorem matrix_node017 : (node017 A B)=CFSGJankoTwoBinaryRecoveryCaches03.C017_data.matrix 5 := by
  change (node016 A B)*(node012 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches03.C016_data CFSGJankoTwoBinaryRecoveryCaches02.C012_data CFSGJankoTwoBinaryRecoveryCaches03.C017_data
    CFSGJankoTwoBinaryRecoveryProducts01.matrix_node016 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node012 (by decide : 14*(5-1)^2 < 256) checks017

private theorem check018_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 0 j%5 := by decide +kernel

private theorem check018_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 1 j%5 := by decide +kernel

private theorem check018_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 2 j%5 := by decide +kernel

private theorem check018_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 3 j%5 := by decide +kernel

private theorem check018_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 4 j%5 := by decide +kernel

private theorem check018_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 5 j%5 := by decide +kernel

private theorem check018_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 6 j%5 := by decide +kernel

private theorem check018_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 7 j%5 := by decide +kernel

private theorem check018_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 8 j%5 := by decide +kernel

private theorem check018_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 9 j%5 := by decide +kernel

private theorem check018_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 10 j%5 := by decide +kernel

private theorem check018_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 11 j%5 := by decide +kernel

private theorem check018_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 12 j%5 := by decide +kernel

private theorem check018_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit 13 j%5 := by decide +kernel

theorem checks018 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C017_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C018_digit i j%5 := by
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

theorem matrix_node018 : (node018 A B)=CFSGJankoTwoBinaryRecoveryCaches03.C018_data.matrix 5 := by
  change (node017 A B)*(node012 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches03.C017_data CFSGJankoTwoBinaryRecoveryCaches02.C012_data CFSGJankoTwoBinaryRecoveryCaches03.C018_data
    CFSGJankoTwoBinaryRecoveryProducts02.matrix_node017 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node012 (by decide : 14*(5-1)^2 < 256) checks018

private theorem check019_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 0 j%5 := by decide +kernel

private theorem check019_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 1 j%5 := by decide +kernel

private theorem check019_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 2 j%5 := by decide +kernel

private theorem check019_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 3 j%5 := by decide +kernel

private theorem check019_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 4 j%5 := by decide +kernel

private theorem check019_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 5 j%5 := by decide +kernel

private theorem check019_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 6 j%5 := by decide +kernel

private theorem check019_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 7 j%5 := by decide +kernel

private theorem check019_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 8 j%5 := by decide +kernel

private theorem check019_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 9 j%5 := by decide +kernel

private theorem check019_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 10 j%5 := by decide +kernel

private theorem check019_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 11 j%5 := by decide +kernel

private theorem check019_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 12 j%5 := by decide +kernel

private theorem check019_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit 13 j%5 := by decide +kernel

theorem checks019 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C018_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches03.C019_digit i j%5 := by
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

theorem matrix_node019 : (node019 A B)=CFSGJankoTwoBinaryRecoveryCaches03.C019_data.matrix 5 := by
  change (node018 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches03.C018_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoBinaryRecoveryCaches03.C019_data
    CFSGJankoTwoBinaryRecoveryProducts02.matrix_node018 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks019

private theorem check020_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 0 j%5 := by decide +kernel

private theorem check020_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 1 j%5 := by decide +kernel

private theorem check020_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 2 j%5 := by decide +kernel

private theorem check020_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 3 j%5 := by decide +kernel

private theorem check020_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 4 j%5 := by decide +kernel

private theorem check020_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 5 j%5 := by decide +kernel

private theorem check020_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 6 j%5 := by decide +kernel

private theorem check020_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 7 j%5 := by decide +kernel

private theorem check020_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 8 j%5 := by decide +kernel

private theorem check020_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 9 j%5 := by decide +kernel

private theorem check020_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 10 j%5 := by decide +kernel

private theorem check020_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 11 j%5 := by decide +kernel

private theorem check020_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 12 j%5 := by decide +kernel

private theorem check020_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit 13 j%5 := by decide +kernel

theorem checks020 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches03.C019_rowCode i*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C020_digit i j%5 := by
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

theorem matrix_node020 : (node020 A B)=CFSGJankoTwoBinaryRecoveryCaches04.C020_data.matrix 5 := by
  change (node019 A B)*(node008 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches03.C019_data CFSGJankoTwoBinaryRecoveryCaches01.C008_data CFSGJankoTwoBinaryRecoveryCaches04.C020_data
    CFSGJankoTwoBinaryRecoveryProducts02.matrix_node019 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node008 (by decide : 14*(5-1)^2 < 256) checks020

private theorem check021_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 0 j%5 := by decide +kernel

private theorem check021_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 1 j%5 := by decide +kernel

private theorem check021_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 2 j%5 := by decide +kernel

private theorem check021_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 3 j%5 := by decide +kernel

private theorem check021_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 4 j%5 := by decide +kernel

private theorem check021_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 5 j%5 := by decide +kernel

private theorem check021_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 6 j%5 := by decide +kernel

private theorem check021_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 7 j%5 := by decide +kernel

private theorem check021_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 8 j%5 := by decide +kernel

private theorem check021_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 9 j%5 := by decide +kernel

private theorem check021_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 10 j%5 := by decide +kernel

private theorem check021_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 11 j%5 := by decide +kernel

private theorem check021_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 12 j%5 := by decide +kernel

private theorem check021_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit 13 j%5 := by decide +kernel

theorem checks021 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C020_rowCode i*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C021_digit i j%5 := by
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

theorem matrix_node021 : (node021 A B)=CFSGJankoTwoBinaryRecoveryCaches04.C021_data.matrix 5 := by
  change (node020 A B)*(node005 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches04.C020_data CFSGJankoTwoBinaryRecoveryCaches00.C005_data CFSGJankoTwoBinaryRecoveryCaches04.C021_data
    CFSGJankoTwoBinaryRecoveryProducts02.matrix_node020 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node005 (by decide : 14*(5-1)^2 < 256) checks021

private theorem check022_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 0 j%5 := by decide +kernel

private theorem check022_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 1 j%5 := by decide +kernel

private theorem check022_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 2 j%5 := by decide +kernel

private theorem check022_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 3 j%5 := by decide +kernel

private theorem check022_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 4 j%5 := by decide +kernel

private theorem check022_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 5 j%5 := by decide +kernel

private theorem check022_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 6 j%5 := by decide +kernel

private theorem check022_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 7 j%5 := by decide +kernel

private theorem check022_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 8 j%5 := by decide +kernel

private theorem check022_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 9 j%5 := by decide +kernel

private theorem check022_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 10 j%5 := by decide +kernel

private theorem check022_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 11 j%5 := by decide +kernel

private theorem check022_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 12 j%5 := by decide +kernel

private theorem check022_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit 13 j%5 := by decide +kernel

theorem checks022 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C021_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C012_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C022_digit i j%5 := by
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

theorem matrix_node022 : (node022 A B)=CFSGJankoTwoBinaryRecoveryCaches04.C022_data.matrix 5 := by
  change (node021 A B)*(node012 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches04.C021_data CFSGJankoTwoBinaryRecoveryCaches02.C012_data CFSGJankoTwoBinaryRecoveryCaches04.C022_data
    CFSGJankoTwoBinaryRecoveryProducts02.matrix_node021 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node012 (by decide : 14*(5-1)^2 < 256) checks022

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts02

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts03
open MatrixKroneckerProductReflection
open CFSGJankoTwoBinaryRecoveryWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check023_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 0 j%5 := by decide +kernel

private theorem check023_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 1 j%5 := by decide +kernel

private theorem check023_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 2 j%5 := by decide +kernel

private theorem check023_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 3 j%5 := by decide +kernel

private theorem check023_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 4 j%5 := by decide +kernel

private theorem check023_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 5 j%5 := by decide +kernel

private theorem check023_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 6 j%5 := by decide +kernel

private theorem check023_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 7 j%5 := by decide +kernel

private theorem check023_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 8 j%5 := by decide +kernel

private theorem check023_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 9 j%5 := by decide +kernel

private theorem check023_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 10 j%5 := by decide +kernel

private theorem check023_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 11 j%5 := by decide +kernel

private theorem check023_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 12 j%5 := by decide +kernel

private theorem check023_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit 13 j%5 := by decide +kernel

theorem checks023 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C022_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches04.C023_digit i j%5 := by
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

theorem matrix_node023 : (node023 A B)=CFSGJankoTwoBinaryRecoveryCaches04.C023_data.matrix 5 := by
  change (node022 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches04.C022_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoBinaryRecoveryCaches04.C023_data
    CFSGJankoTwoBinaryRecoveryProducts02.matrix_node022 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks023

private theorem check024_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 0 j%5 := by decide +kernel

private theorem check024_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 1 j%5 := by decide +kernel

private theorem check024_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 2 j%5 := by decide +kernel

private theorem check024_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 3 j%5 := by decide +kernel

private theorem check024_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 4 j%5 := by decide +kernel

private theorem check024_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 5 j%5 := by decide +kernel

private theorem check024_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 6 j%5 := by decide +kernel

private theorem check024_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 7 j%5 := by decide +kernel

private theorem check024_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 8 j%5 := by decide +kernel

private theorem check024_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 9 j%5 := by decide +kernel

private theorem check024_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 10 j%5 := by decide +kernel

private theorem check024_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 11 j%5 := by decide +kernel

private theorem check024_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 12 j%5 := by decide +kernel

private theorem check024_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit 13 j%5 := by decide +kernel

theorem checks024 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches04.C023_rowCode i*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C024_digit i j%5 := by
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

theorem matrix_node024 : (node024 A B)=CFSGJankoTwoBinaryRecoveryCaches05.C024_data.matrix 5 := by
  change (node023 A B)*(node008 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches04.C023_data CFSGJankoTwoBinaryRecoveryCaches01.C008_data CFSGJankoTwoBinaryRecoveryCaches05.C024_data
    CFSGJankoTwoBinaryRecoveryProducts03.matrix_node023 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node008 (by decide : 14*(5-1)^2 < 256) checks024

private theorem check025_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 0 j%5 := by decide +kernel

private theorem check025_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 1 j%5 := by decide +kernel

private theorem check025_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 2 j%5 := by decide +kernel

private theorem check025_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 3 j%5 := by decide +kernel

private theorem check025_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 4 j%5 := by decide +kernel

private theorem check025_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 5 j%5 := by decide +kernel

private theorem check025_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 6 j%5 := by decide +kernel

private theorem check025_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 7 j%5 := by decide +kernel

private theorem check025_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 8 j%5 := by decide +kernel

private theorem check025_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 9 j%5 := by decide +kernel

private theorem check025_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 10 j%5 := by decide +kernel

private theorem check025_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 11 j%5 := by decide +kernel

private theorem check025_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 12 j%5 := by decide +kernel

private theorem check025_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit 13 j%5 := by decide +kernel

theorem checks025 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C024_rowCode i*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C025_digit i j%5 := by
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

theorem matrix_node025 : (node025 A B)=CFSGJankoTwoBinaryRecoveryCaches05.C025_data.matrix 5 := by
  change (node024 A B)*(node008 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches05.C024_data CFSGJankoTwoBinaryRecoveryCaches01.C008_data CFSGJankoTwoBinaryRecoveryCaches05.C025_data
    CFSGJankoTwoBinaryRecoveryProducts03.matrix_node024 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node008 (by decide : 14*(5-1)^2 < 256) checks025

private theorem check026_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 0 j%5 := by decide +kernel

private theorem check026_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 1 j%5 := by decide +kernel

private theorem check026_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 2 j%5 := by decide +kernel

private theorem check026_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 3 j%5 := by decide +kernel

private theorem check026_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 4 j%5 := by decide +kernel

private theorem check026_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 5 j%5 := by decide +kernel

private theorem check026_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 6 j%5 := by decide +kernel

private theorem check026_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 7 j%5 := by decide +kernel

private theorem check026_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 8 j%5 := by decide +kernel

private theorem check026_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 9 j%5 := by decide +kernel

private theorem check026_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 10 j%5 := by decide +kernel

private theorem check026_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 11 j%5 := by decide +kernel

private theorem check026_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 12 j%5 := by decide +kernel

private theorem check026_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit 13 j%5 := by decide +kernel

theorem checks026 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C025_rowCode i*CFSGJankoTwoBinaryRecoveryCaches01.C008_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C026_digit i j%5 := by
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

theorem matrix_node026 : (node026 A B)=CFSGJankoTwoBinaryRecoveryCaches05.C026_data.matrix 5 := by
  change (node025 A B)*(node008 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches05.C025_data CFSGJankoTwoBinaryRecoveryCaches01.C008_data CFSGJankoTwoBinaryRecoveryCaches05.C026_data
    CFSGJankoTwoBinaryRecoveryProducts03.matrix_node025 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node008 (by decide : 14*(5-1)^2 < 256) checks026

private theorem check027_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 0 j%5 := by decide +kernel

private theorem check027_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 1 j%5 := by decide +kernel

private theorem check027_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 2 j%5 := by decide +kernel

private theorem check027_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 3 j%5 := by decide +kernel

private theorem check027_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 4 j%5 := by decide +kernel

private theorem check027_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 5 j%5 := by decide +kernel

private theorem check027_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 6 j%5 := by decide +kernel

private theorem check027_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 7 j%5 := by decide +kernel

private theorem check027_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 8 j%5 := by decide +kernel

private theorem check027_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 9 j%5 := by decide +kernel

private theorem check027_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 10 j%5 := by decide +kernel

private theorem check027_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 11 j%5 := by decide +kernel

private theorem check027_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 12 j%5 := by decide +kernel

private theorem check027_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit 13 j%5 := by decide +kernel

theorem checks027 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C026_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches05.C027_digit i j%5 := by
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

theorem matrix_node027 : (node027 A B)=CFSGJankoTwoBinaryRecoveryCaches05.C027_data.matrix 5 := by
  change (node026 A B)*(node014 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches05.C026_data CFSGJankoTwoBinaryRecoveryCaches02.C014_data CFSGJankoTwoBinaryRecoveryCaches05.C027_data
    CFSGJankoTwoBinaryRecoveryProducts03.matrix_node026 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node014 (by decide : 14*(5-1)^2 < 256) checks027

private theorem check028_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 0 j%5 := by decide +kernel

private theorem check028_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 1 j%5 := by decide +kernel

private theorem check028_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 2 j%5 := by decide +kernel

private theorem check028_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 3 j%5 := by decide +kernel

private theorem check028_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 4 j%5 := by decide +kernel

private theorem check028_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 5 j%5 := by decide +kernel

private theorem check028_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 6 j%5 := by decide +kernel

private theorem check028_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 7 j%5 := by decide +kernel

private theorem check028_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 8 j%5 := by decide +kernel

private theorem check028_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 9 j%5 := by decide +kernel

private theorem check028_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 10 j%5 := by decide +kernel

private theorem check028_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 11 j%5 := by decide +kernel

private theorem check028_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 12 j%5 := by decide +kernel

private theorem check028_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit 13 j%5 := by decide +kernel

theorem checks028 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches05.C027_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C028_digit i j%5 := by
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

theorem matrix_node028 : (node028 A B)=CFSGJankoTwoBinaryRecoveryCaches06.C028_data.matrix 5 := by
  change (node027 A B)*(node014 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches05.C027_data CFSGJankoTwoBinaryRecoveryCaches02.C014_data CFSGJankoTwoBinaryRecoveryCaches06.C028_data
    CFSGJankoTwoBinaryRecoveryProducts03.matrix_node027 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node014 (by decide : 14*(5-1)^2 < 256) checks028

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts03

end

end

section

/-! Selected14/F5 whole products, one bounded14-column check per row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts04
open MatrixKroneckerProductReflection
open CFSGJankoTwoBinaryRecoveryWords
private abbrev A := CFSGJankoTwoSelectedBaseCaches.matrixA
private abbrev B := CFSGJankoTwoSelectedBaseCaches.matrixB

private theorem check029_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 0 j%5 := by decide +kernel

private theorem check029_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 1 j%5 := by decide +kernel

private theorem check029_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 2 j%5 := by decide +kernel

private theorem check029_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 3 j%5 := by decide +kernel

private theorem check029_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 4 j%5 := by decide +kernel

private theorem check029_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 5 j%5 := by decide +kernel

private theorem check029_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 6 j%5 := by decide +kernel

private theorem check029_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 7 j%5 := by decide +kernel

private theorem check029_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 8 j%5 := by decide +kernel

private theorem check029_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 9 j%5 := by decide +kernel

private theorem check029_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 10 j%5 := by decide +kernel

private theorem check029_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 11 j%5 := by decide +kernel

private theorem check029_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 12 j%5 := by decide +kernel

private theorem check029_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit 13 j%5 := by decide +kernel

theorem checks029 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C028_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C029_digit i j%5 := by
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

theorem matrix_node029 : (node029 A B)=CFSGJankoTwoBinaryRecoveryCaches06.C029_data.matrix 5 := by
  change (node028 A B)*(node014 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches06.C028_data CFSGJankoTwoBinaryRecoveryCaches02.C014_data CFSGJankoTwoBinaryRecoveryCaches06.C029_data
    CFSGJankoTwoBinaryRecoveryProducts03.matrix_node028 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node014 (by decide : 14*(5-1)^2 < 256) checks029

private theorem check030_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 0 j%5 := by decide +kernel

private theorem check030_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 1 j%5 := by decide +kernel

private theorem check030_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 2 j%5 := by decide +kernel

private theorem check030_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 3 j%5 := by decide +kernel

private theorem check030_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 4 j%5 := by decide +kernel

private theorem check030_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 5 j%5 := by decide +kernel

private theorem check030_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 6 j%5 := by decide +kernel

private theorem check030_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 7 j%5 := by decide +kernel

private theorem check030_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 8 j%5 := by decide +kernel

private theorem check030_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 9 j%5 := by decide +kernel

private theorem check030_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 10 j%5 := by decide +kernel

private theorem check030_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 11 j%5 := by decide +kernel

private theorem check030_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 12 j%5 := by decide +kernel

private theorem check030_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit 13 j%5 := by decide +kernel

theorem checks030 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C029_rowCode i*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C030_digit i j%5 := by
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

theorem matrix_node030 : (node030 A B)=CFSGJankoTwoBinaryRecoveryCaches06.C030_data.matrix 5 := by
  change (node029 A B)*(node010 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches06.C029_data CFSGJankoTwoBinaryRecoveryCaches01.C010_data CFSGJankoTwoBinaryRecoveryCaches06.C030_data
    CFSGJankoTwoBinaryRecoveryProducts04.matrix_node029 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node010 (by decide : 14*(5-1)^2 < 256) checks030

private theorem check031_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 0*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 0 j%5 := by decide +kernel

private theorem check031_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 1*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 1 j%5 := by decide +kernel

private theorem check031_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 2*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 2 j%5 := by decide +kernel

private theorem check031_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 3*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 3 j%5 := by decide +kernel

private theorem check031_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 4*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 4 j%5 := by decide +kernel

private theorem check031_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 5*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 5 j%5 := by decide +kernel

private theorem check031_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 6*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 6 j%5 := by decide +kernel

private theorem check031_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 7*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 7 j%5 := by decide +kernel

private theorem check031_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 8*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 8 j%5 := by decide +kernel

private theorem check031_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 9*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 9 j%5 := by decide +kernel

private theorem check031_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 10*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 10 j%5 := by decide +kernel

private theorem check031_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 11*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 11 j%5 := by decide +kernel

private theorem check031_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 12*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 12 j%5 := by decide +kernel

private theorem check031_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode 13*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit 13 j%5 := by decide +kernel

theorem checks031 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C030_rowCode i*CFSGJankoTwoSelectedBaseCaches.A_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches06.C031_digit i j%5 := by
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

theorem matrix_node031 : (node031 A B)=CFSGJankoTwoBinaryRecoveryCaches06.C031_data.matrix 5 := by
  change (node030 A B)*(node000 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches06.C030_data CFSGJankoTwoSelectedBaseCaches.A_data CFSGJankoTwoBinaryRecoveryCaches06.C031_data
    CFSGJankoTwoBinaryRecoveryProducts04.matrix_node030 CFSGJankoTwoSelectedBaseCaches.A_source_binding (by decide : 14*(5-1)^2 < 256) checks031

private theorem check032_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 0 j%5 := by decide +kernel

private theorem check032_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 1 j%5 := by decide +kernel

private theorem check032_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 2 j%5 := by decide +kernel

private theorem check032_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 3 j%5 := by decide +kernel

private theorem check032_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 4 j%5 := by decide +kernel

private theorem check032_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 5 j%5 := by decide +kernel

private theorem check032_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 6 j%5 := by decide +kernel

private theorem check032_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 7 j%5 := by decide +kernel

private theorem check032_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 8 j%5 := by decide +kernel

private theorem check032_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 9 j%5 := by decide +kernel

private theorem check032_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 10 j%5 := by decide +kernel

private theorem check032_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 11 j%5 := by decide +kernel

private theorem check032_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 12 j%5 := by decide +kernel

private theorem check032_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit 13 j%5 := by decide +kernel

theorem checks032 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches06.C031_rowCode i*CFSGJankoTwoBinaryRecoveryCaches02.C014_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C032_digit i j%5 := by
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

theorem matrix_node032 : (node032 A B)=CFSGJankoTwoBinaryRecoveryCaches07.C032_data.matrix 5 := by
  change (node031 A B)*(node014 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches06.C031_data CFSGJankoTwoBinaryRecoveryCaches02.C014_data CFSGJankoTwoBinaryRecoveryCaches07.C032_data
    CFSGJankoTwoBinaryRecoveryProducts04.matrix_node031 CFSGJankoTwoBinaryRecoveryProducts01.matrix_node014 (by decide : 14*(5-1)^2 < 256) checks032

private theorem check033_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 0 j%5 := by decide +kernel

private theorem check033_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 1 j%5 := by decide +kernel

private theorem check033_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 2 j%5 := by decide +kernel

private theorem check033_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 3 j%5 := by decide +kernel

private theorem check033_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 4 j%5 := by decide +kernel

private theorem check033_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 5 j%5 := by decide +kernel

private theorem check033_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 6 j%5 := by decide +kernel

private theorem check033_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 7 j%5 := by decide +kernel

private theorem check033_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 8 j%5 := by decide +kernel

private theorem check033_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 9 j%5 := by decide +kernel

private theorem check033_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 10 j%5 := by decide +kernel

private theorem check033_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 11 j%5 := by decide +kernel

private theorem check033_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 12 j%5 := by decide +kernel

private theorem check033_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit 13 j%5 := by decide +kernel

theorem checks033 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C032_rowCode i*CFSGJankoTwoBinaryRecoveryCaches00.C005_columnCode j)/256^13)%256)%5=CFSGJankoTwoBinaryRecoveryCaches07.C033_digit i j%5 := by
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

theorem matrix_node033 : (node033 A B)=CFSGJankoTwoBinaryRecoveryCaches07.C033_data.matrix 5 := by
  change (node032 A B)*(node005 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches07.C032_data CFSGJankoTwoBinaryRecoveryCaches00.C005_data CFSGJankoTwoBinaryRecoveryCaches07.C033_data
    CFSGJankoTwoBinaryRecoveryProducts04.matrix_node032 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node005 (by decide : 14*(5-1)^2 < 256) checks033

private theorem check034_00 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 0*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 0 j%5 := by decide +kernel

private theorem check034_01 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 1*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 1 j%5 := by decide +kernel

private theorem check034_02 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 2*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 2 j%5 := by decide +kernel

private theorem check034_03 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 3*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 3 j%5 := by decide +kernel

private theorem check034_04 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 4*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 4 j%5 := by decide +kernel

private theorem check034_05 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 5*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 5 j%5 := by decide +kernel

private theorem check034_06 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 6*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 6 j%5 := by decide +kernel

private theorem check034_07 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 7*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 7 j%5 := by decide +kernel

private theorem check034_08 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 8*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 8 j%5 := by decide +kernel

private theorem check034_09 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 9*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 9 j%5 := by decide +kernel

private theorem check034_10 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 10*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 10 j%5 := by decide +kernel

private theorem check034_11 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 11*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 11 j%5 := by decide +kernel

private theorem check034_12 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 12*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 12 j%5 := by decide +kernel

private theorem check034_13 : ∀ j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode 13*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit 13 j%5 := by decide +kernel

theorem checks034 : ∀ i j : Fin 14, (((CFSGJankoTwoBinaryRecoveryCaches07.C033_rowCode i*CFSGJankoTwoBinaryRecoveryCaches01.C010_columnCode j)/256^13)%256)%5=CFSGJankoTwoSelectedBaseCaches.B_digit i j%5 := by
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

theorem matrix_node034 : (node034 A B)=CFSGJankoTwoSelectedBaseCaches.B_data.matrix 5 := by
  change (node033 A B)*(node010 A B)=_
  exact product_eq_of_data (by decide : 0 < 14) _ _
    CFSGJankoTwoBinaryRecoveryCaches07.C033_data CFSGJankoTwoBinaryRecoveryCaches01.C010_data CFSGJankoTwoSelectedBaseCaches.B_data
    CFSGJankoTwoBinaryRecoveryProducts04.matrix_node033 CFSGJankoTwoBinaryRecoveryProducts00.matrix_node010 (by decide : 14*(5-1)^2 < 256) checks034

end SymmetricSubgroupAsymptotics.CFSGJankoTwoBinaryRecoveryProducts04

end

end
