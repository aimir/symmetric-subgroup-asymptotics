import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CFSGCoTwoNativeTwentyTwoBaseCaches
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CFSGCoTwoNativeTwentyTwoCaches
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CFSGCoTwoNativeTwentyTwoPowerPilot
import Mathlib.Tactic.FinCases
section

/-! Fixed Co2 positive products; every whole matrix entry checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts00
open MatrixKroneckerProductReflection

private theorem check_B3_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 0 j%2 := by decide +kernel

private theorem check_B3_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 1 j%2 := by decide +kernel

private theorem check_B3_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 2 j%2 := by decide +kernel

private theorem check_B3_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 3 j%2 := by decide +kernel

private theorem check_B3_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 4 j%2 := by decide +kernel

private theorem check_B3_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 5 j%2 := by decide +kernel

private theorem check_B3_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 6 j%2 := by decide +kernel

private theorem check_B3_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 7 j%2 := by decide +kernel

private theorem check_B3_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 8 j%2 := by decide +kernel

private theorem check_B3_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 9 j%2 := by decide +kernel

private theorem check_B3_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 10 j%2 := by decide +kernel

private theorem check_B3_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 11 j%2 := by decide +kernel

private theorem check_B3_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 12 j%2 := by decide +kernel

private theorem check_B3_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 13 j%2 := by decide +kernel

private theorem check_B3_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 14 j%2 := by decide +kernel

private theorem check_B3_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 15 j%2 := by decide +kernel

private theorem check_B3_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 16 j%2 := by decide +kernel

private theorem check_B3_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 17 j%2 := by decide +kernel

private theorem check_B3_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 18 j%2 := by decide +kernel

private theorem check_B3_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 19 j%2 := by decide +kernel

private theorem check_B3_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 20 j%2 := by decide +kernel

private theorem check_B3_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit 21 j%2 := by decide +kernel

theorem checks_B3 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.B2_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.B3_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_B3_00 j
  · exact check_B3_01 j
  · exact check_B3_02 j
  · exact check_B3_03 j
  · exact check_B3_04 j
  · exact check_B3_05 j
  · exact check_B3_06 j
  · exact check_B3_07 j
  · exact check_B3_08 j
  · exact check_B3_09 j
  · exact check_B3_10 j
  · exact check_B3_11 j
  · exact check_B3_12 j
  · exact check_B3_13 j
  · exact check_B3_14 j
  · exact check_B3_15 j
  · exact check_B3_16 j
  · exact check_B3_17 j
  · exact check_B3_18 j
  · exact check_B3_19 j
  · exact check_B3_20 j
  · exact check_B3_21 j

def matrix_B3 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B2)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_B3 : matrix_B3=CFSGCoTwoNativeTwentyTwoCaches00.B3_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoBaseCaches.B2_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches00.B3_data
    CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B2 CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_B3

private theorem check_R03p01_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 0 j%2 := by decide +kernel

private theorem check_R03p01_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 1 j%2 := by decide +kernel

private theorem check_R03p01_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 2 j%2 := by decide +kernel

private theorem check_R03p01_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 3 j%2 := by decide +kernel

private theorem check_R03p01_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 4 j%2 := by decide +kernel

private theorem check_R03p01_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 5 j%2 := by decide +kernel

private theorem check_R03p01_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 6 j%2 := by decide +kernel

private theorem check_R03p01_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 7 j%2 := by decide +kernel

private theorem check_R03p01_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 8 j%2 := by decide +kernel

private theorem check_R03p01_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 9 j%2 := by decide +kernel

private theorem check_R03p01_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 10 j%2 := by decide +kernel

private theorem check_R03p01_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 11 j%2 := by decide +kernel

private theorem check_R03p01_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 12 j%2 := by decide +kernel

private theorem check_R03p01_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 13 j%2 := by decide +kernel

private theorem check_R03p01_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 14 j%2 := by decide +kernel

private theorem check_R03p01_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 15 j%2 := by decide +kernel

private theorem check_R03p01_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 16 j%2 := by decide +kernel

private theorem check_R03p01_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 17 j%2 := by decide +kernel

private theorem check_R03p01_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 18 j%2 := by decide +kernel

private theorem check_R03p01_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 19 j%2 := by decide +kernel

private theorem check_R03p01_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 20 j%2 := by decide +kernel

private theorem check_R03p01_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit 21 j%2 := by decide +kernel

theorem checks_R03p01 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R03p01_00 j
  · exact check_R03p01_01 j
  · exact check_R03p01_02 j
  · exact check_R03p01_03 j
  · exact check_R03p01_04 j
  · exact check_R03p01_05 j
  · exact check_R03p01_06 j
  · exact check_R03p01_07 j
  · exact check_R03p01_08 j
  · exact check_R03p01_09 j
  · exact check_R03p01_10 j
  · exact check_R03p01_11 j
  · exact check_R03p01_12 j
  · exact check_R03p01_13 j
  · exact check_R03p01_14 j
  · exact check_R03p01_15 j
  · exact check_R03p01_16 j
  · exact check_R03p01_17 j
  · exact check_R03p01_18 j
  · exact check_R03p01_19 j
  · exact check_R03p01_20 j
  · exact check_R03p01_21 j

def matrix_R03p01 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B2)

theorem cache_R03p01 : matrix_R03p01=CFSGCoTwoNativeTwentyTwoCaches00.R03p01_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoBaseCaches.B2_data CFSGCoTwoNativeTwentyTwoCaches00.R03p01_data
    CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B2
    (by decide : 22*(2-1)^2<32) checks_R03p01

private theorem check_R03e02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 0 j%2 := by decide +kernel

private theorem check_R03e02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 1 j%2 := by decide +kernel

private theorem check_R03e02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 2 j%2 := by decide +kernel

private theorem check_R03e02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 3 j%2 := by decide +kernel

private theorem check_R03e02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 4 j%2 := by decide +kernel

private theorem check_R03e02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 5 j%2 := by decide +kernel

private theorem check_R03e02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 6 j%2 := by decide +kernel

private theorem check_R03e02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 7 j%2 := by decide +kernel

private theorem check_R03e02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 8 j%2 := by decide +kernel

private theorem check_R03e02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 9 j%2 := by decide +kernel

private theorem check_R03e02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 10 j%2 := by decide +kernel

private theorem check_R03e02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 11 j%2 := by decide +kernel

private theorem check_R03e02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 12 j%2 := by decide +kernel

private theorem check_R03e02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 13 j%2 := by decide +kernel

private theorem check_R03e02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 14 j%2 := by decide +kernel

private theorem check_R03e02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 15 j%2 := by decide +kernel

private theorem check_R03e02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 16 j%2 := by decide +kernel

private theorem check_R03e02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 17 j%2 := by decide +kernel

private theorem check_R03e02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 18 j%2 := by decide +kernel

private theorem check_R03e02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 19 j%2 := by decide +kernel

private theorem check_R03e02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 20 j%2 := by decide +kernel

private theorem check_R03e02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit 21 j%2 := by decide +kernel

theorem checks_R03e02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R03e02_00 j
  · exact check_R03e02_01 j
  · exact check_R03e02_02 j
  · exact check_R03e02_03 j
  · exact check_R03e02_04 j
  · exact check_R03e02_05 j
  · exact check_R03e02_06 j
  · exact check_R03e02_07 j
  · exact check_R03e02_08 j
  · exact check_R03e02_09 j
  · exact check_R03e02_10 j
  · exact check_R03e02_11 j
  · exact check_R03e02_12 j
  · exact check_R03e02_13 j
  · exact check_R03e02_14 j
  · exact check_R03e02_15 j
  · exact check_R03e02_16 j
  · exact check_R03e02_17 j
  · exact check_R03e02_18 j
  · exact check_R03e02_19 j
  · exact check_R03e02_20 j
  · exact check_R03e02_21 j

def matrix_R03e02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts00.matrix_R03p01)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_R03p01)

theorem cache_R03e02 : matrix_R03e02=CFSGCoTwoNativeTwentyTwoCaches00.R03e02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches00.R03p01_data CFSGCoTwoNativeTwentyTwoCaches00.R03p01_data CFSGCoTwoNativeTwentyTwoCaches00.R03e02_data
    CFSGCoTwoNativeTwentyTwoProducts00.cache_R03p01 CFSGCoTwoNativeTwentyTwoProducts00.cache_R03p01
    (by decide : 22*(2-1)^2<32) checks_R03e02

private theorem check_R03e04_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 0 j%2 := by decide +kernel

private theorem check_R03e04_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 1 j%2 := by decide +kernel

private theorem check_R03e04_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 2 j%2 := by decide +kernel

private theorem check_R03e04_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 3 j%2 := by decide +kernel

private theorem check_R03e04_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 4 j%2 := by decide +kernel

private theorem check_R03e04_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 5 j%2 := by decide +kernel

private theorem check_R03e04_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 6 j%2 := by decide +kernel

private theorem check_R03e04_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 7 j%2 := by decide +kernel

private theorem check_R03e04_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 8 j%2 := by decide +kernel

private theorem check_R03e04_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 9 j%2 := by decide +kernel

private theorem check_R03e04_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 10 j%2 := by decide +kernel

private theorem check_R03e04_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 11 j%2 := by decide +kernel

private theorem check_R03e04_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 12 j%2 := by decide +kernel

private theorem check_R03e04_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 13 j%2 := by decide +kernel

private theorem check_R03e04_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 14 j%2 := by decide +kernel

private theorem check_R03e04_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 15 j%2 := by decide +kernel

private theorem check_R03e04_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 16 j%2 := by decide +kernel

private theorem check_R03e04_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 17 j%2 := by decide +kernel

private theorem check_R03e04_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 18 j%2 := by decide +kernel

private theorem check_R03e04_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 19 j%2 := by decide +kernel

private theorem check_R03e04_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 20 j%2 := by decide +kernel

private theorem check_R03e04_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit 21 j%2 := by decide +kernel

theorem checks_R03e04 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e02_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.R03e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R03e04_00 j
  · exact check_R03e04_01 j
  · exact check_R03e04_02 j
  · exact check_R03e04_03 j
  · exact check_R03e04_04 j
  · exact check_R03e04_05 j
  · exact check_R03e04_06 j
  · exact check_R03e04_07 j
  · exact check_R03e04_08 j
  · exact check_R03e04_09 j
  · exact check_R03e04_10 j
  · exact check_R03e04_11 j
  · exact check_R03e04_12 j
  · exact check_R03e04_13 j
  · exact check_R03e04_14 j
  · exact check_R03e04_15 j
  · exact check_R03e04_16 j
  · exact check_R03e04_17 j
  · exact check_R03e04_18 j
  · exact check_R03e04_19 j
  · exact check_R03e04_20 j
  · exact check_R03e04_21 j

def matrix_R03e04 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts00.matrix_R03e02)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_R03e02)

theorem cache_R03e04 : matrix_R03e04=CFSGCoTwoNativeTwentyTwoCaches00.R03e04_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches00.R03e02_data CFSGCoTwoNativeTwentyTwoCaches00.R03e02_data CFSGCoTwoNativeTwentyTwoCaches00.R03e04_data
    CFSGCoTwoNativeTwentyTwoProducts00.cache_R03e02 CFSGCoTwoNativeTwentyTwoProducts00.cache_R03e02
    (by decide : 22*(2-1)^2<32) checks_R03e04

private theorem check_R03e08_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 0 j%2 := by decide +kernel

private theorem check_R03e08_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 1 j%2 := by decide +kernel

private theorem check_R03e08_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 2 j%2 := by decide +kernel

private theorem check_R03e08_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 3 j%2 := by decide +kernel

private theorem check_R03e08_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 4 j%2 := by decide +kernel

private theorem check_R03e08_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 5 j%2 := by decide +kernel

private theorem check_R03e08_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 6 j%2 := by decide +kernel

private theorem check_R03e08_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 7 j%2 := by decide +kernel

private theorem check_R03e08_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 8 j%2 := by decide +kernel

private theorem check_R03e08_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 9 j%2 := by decide +kernel

private theorem check_R03e08_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 10 j%2 := by decide +kernel

private theorem check_R03e08_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 11 j%2 := by decide +kernel

private theorem check_R03e08_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 12 j%2 := by decide +kernel

private theorem check_R03e08_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 13 j%2 := by decide +kernel

private theorem check_R03e08_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 14 j%2 := by decide +kernel

private theorem check_R03e08_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 15 j%2 := by decide +kernel

private theorem check_R03e08_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 16 j%2 := by decide +kernel

private theorem check_R03e08_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 17 j%2 := by decide +kernel

private theorem check_R03e08_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 18 j%2 := by decide +kernel

private theorem check_R03e08_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 19 j%2 := by decide +kernel

private theorem check_R03e08_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 20 j%2 := by decide +kernel

private theorem check_R03e08_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit 21 j%2 := by decide +kernel

theorem checks_R03e08 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03e04_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.R03e04_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R03e08_00 j
  · exact check_R03e08_01 j
  · exact check_R03e08_02 j
  · exact check_R03e08_03 j
  · exact check_R03e08_04 j
  · exact check_R03e08_05 j
  · exact check_R03e08_06 j
  · exact check_R03e08_07 j
  · exact check_R03e08_08 j
  · exact check_R03e08_09 j
  · exact check_R03e08_10 j
  · exact check_R03e08_11 j
  · exact check_R03e08_12 j
  · exact check_R03e08_13 j
  · exact check_R03e08_14 j
  · exact check_R03e08_15 j
  · exact check_R03e08_16 j
  · exact check_R03e08_17 j
  · exact check_R03e08_18 j
  · exact check_R03e08_19 j
  · exact check_R03e08_20 j
  · exact check_R03e08_21 j

def matrix_R03e08 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts00.matrix_R03e04)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_R03e04)

theorem cache_R03e08 : matrix_R03e08=CFSGCoTwoNativeTwentyTwoCaches01.R03e08_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches00.R03e04_data CFSGCoTwoNativeTwentyTwoCaches00.R03e04_data CFSGCoTwoNativeTwentyTwoCaches01.R03e08_data
    CFSGCoTwoNativeTwentyTwoProducts00.cache_R03e04 CFSGCoTwoNativeTwentyTwoProducts00.cache_R03e04
    (by decide : 22*(2-1)^2<32) checks_R03e08

private theorem check_R03e09_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 0 j%2 := by decide +kernel

private theorem check_R03e09_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 1 j%2 := by decide +kernel

private theorem check_R03e09_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 2 j%2 := by decide +kernel

private theorem check_R03e09_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 3 j%2 := by decide +kernel

private theorem check_R03e09_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 4 j%2 := by decide +kernel

private theorem check_R03e09_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 5 j%2 := by decide +kernel

private theorem check_R03e09_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 6 j%2 := by decide +kernel

private theorem check_R03e09_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 7 j%2 := by decide +kernel

private theorem check_R03e09_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 8 j%2 := by decide +kernel

private theorem check_R03e09_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 9 j%2 := by decide +kernel

private theorem check_R03e09_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 10 j%2 := by decide +kernel

private theorem check_R03e09_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 11 j%2 := by decide +kernel

private theorem check_R03e09_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 12 j%2 := by decide +kernel

private theorem check_R03e09_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 13 j%2 := by decide +kernel

private theorem check_R03e09_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 14 j%2 := by decide +kernel

private theorem check_R03e09_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 15 j%2 := by decide +kernel

private theorem check_R03e09_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 16 j%2 := by decide +kernel

private theorem check_R03e09_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 17 j%2 := by decide +kernel

private theorem check_R03e09_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 18 j%2 := by decide +kernel

private theorem check_R03e09_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 19 j%2 := by decide +kernel

private theorem check_R03e09_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 20 j%2 := by decide +kernel

private theorem check_R03e09_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 21 j%2 := by decide +kernel

theorem checks_R03e09 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R03e08_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.R03p01_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R03e09_00 j
  · exact check_R03e09_01 j
  · exact check_R03e09_02 j
  · exact check_R03e09_03 j
  · exact check_R03e09_04 j
  · exact check_R03e09_05 j
  · exact check_R03e09_06 j
  · exact check_R03e09_07 j
  · exact check_R03e09_08 j
  · exact check_R03e09_09 j
  · exact check_R03e09_10 j
  · exact check_R03e09_11 j
  · exact check_R03e09_12 j
  · exact check_R03e09_13 j
  · exact check_R03e09_14 j
  · exact check_R03e09_15 j
  · exact check_R03e09_16 j
  · exact check_R03e09_17 j
  · exact check_R03e09_18 j
  · exact check_R03e09_19 j
  · exact check_R03e09_20 j
  · exact check_R03e09_21 j

def matrix_R03e09 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts00.matrix_R03e08)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_R03p01)

theorem cache_R03e09 : matrix_R03e09=CFSGCoTwoNativeTwentyTwoBaseCaches.I_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches01.R03e08_data CFSGCoTwoNativeTwentyTwoCaches00.R03p01_data CFSGCoTwoNativeTwentyTwoBaseCaches.I_data
    CFSGCoTwoNativeTwentyTwoProducts00.cache_R03e08 CFSGCoTwoNativeTwentyTwoProducts00.cache_R03p01
    (by decide : 22*(2-1)^2<32) checks_R03e09

private theorem check_R04p01_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 0 j%2 := by decide +kernel

private theorem check_R04p01_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 1 j%2 := by decide +kernel

private theorem check_R04p01_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 2 j%2 := by decide +kernel

private theorem check_R04p01_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 3 j%2 := by decide +kernel

private theorem check_R04p01_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 4 j%2 := by decide +kernel

private theorem check_R04p01_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 5 j%2 := by decide +kernel

private theorem check_R04p01_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 6 j%2 := by decide +kernel

private theorem check_R04p01_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 7 j%2 := by decide +kernel

private theorem check_R04p01_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 8 j%2 := by decide +kernel

private theorem check_R04p01_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 9 j%2 := by decide +kernel

private theorem check_R04p01_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 10 j%2 := by decide +kernel

private theorem check_R04p01_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 11 j%2 := by decide +kernel

private theorem check_R04p01_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 12 j%2 := by decide +kernel

private theorem check_R04p01_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 13 j%2 := by decide +kernel

private theorem check_R04p01_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 14 j%2 := by decide +kernel

private theorem check_R04p01_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 15 j%2 := by decide +kernel

private theorem check_R04p01_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 16 j%2 := by decide +kernel

private theorem check_R04p01_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 17 j%2 := by decide +kernel

private theorem check_R04p01_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 18 j%2 := by decide +kernel

private theorem check_R04p01_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 19 j%2 := by decide +kernel

private theorem check_R04p01_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 20 j%2 := by decide +kernel

private theorem check_R04p01_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit 21 j%2 := by decide +kernel

theorem checks_R04p01 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R04p01_00 j
  · exact check_R04p01_01 j
  · exact check_R04p01_02 j
  · exact check_R04p01_03 j
  · exact check_R04p01_04 j
  · exact check_R04p01_05 j
  · exact check_R04p01_06 j
  · exact check_R04p01_07 j
  · exact check_R04p01_08 j
  · exact check_R04p01_09 j
  · exact check_R04p01_10 j
  · exact check_R04p01_11 j
  · exact check_R04p01_12 j
  · exact check_R04p01_13 j
  · exact check_R04p01_14 j
  · exact check_R04p01_15 j
  · exact check_R04p01_16 j
  · exact check_R04p01_17 j
  · exact check_R04p01_18 j
  · exact check_R04p01_19 j
  · exact check_R04p01_20 j
  · exact check_R04p01_21 j

def matrix_R04p01 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B4)

theorem cache_R04p01 : matrix_R04p01=CFSGCoTwoNativeTwentyTwoCaches01.R04p01_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoBaseCaches.B4_data CFSGCoTwoNativeTwentyTwoCaches01.R04p01_data
    CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B4
    (by decide : 22*(2-1)^2<32) checks_R04p01

private theorem check_R04p02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 0 j%2 := by decide +kernel

private theorem check_R04p02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 1 j%2 := by decide +kernel

private theorem check_R04p02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 2 j%2 := by decide +kernel

private theorem check_R04p02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 3 j%2 := by decide +kernel

private theorem check_R04p02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 4 j%2 := by decide +kernel

private theorem check_R04p02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 5 j%2 := by decide +kernel

private theorem check_R04p02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 6 j%2 := by decide +kernel

private theorem check_R04p02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 7 j%2 := by decide +kernel

private theorem check_R04p02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 8 j%2 := by decide +kernel

private theorem check_R04p02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 9 j%2 := by decide +kernel

private theorem check_R04p02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 10 j%2 := by decide +kernel

private theorem check_R04p02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 11 j%2 := by decide +kernel

private theorem check_R04p02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 12 j%2 := by decide +kernel

private theorem check_R04p02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 13 j%2 := by decide +kernel

private theorem check_R04p02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 14 j%2 := by decide +kernel

private theorem check_R04p02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 15 j%2 := by decide +kernel

private theorem check_R04p02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 16 j%2 := by decide +kernel

private theorem check_R04p02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 17 j%2 := by decide +kernel

private theorem check_R04p02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 18 j%2 := by decide +kernel

private theorem check_R04p02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 19 j%2 := by decide +kernel

private theorem check_R04p02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 20 j%2 := by decide +kernel

private theorem check_R04p02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit 21 j%2 := by decide +kernel

theorem checks_R04p02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p01_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R04p02_00 j
  · exact check_R04p02_01 j
  · exact check_R04p02_02 j
  · exact check_R04p02_03 j
  · exact check_R04p02_04 j
  · exact check_R04p02_05 j
  · exact check_R04p02_06 j
  · exact check_R04p02_07 j
  · exact check_R04p02_08 j
  · exact check_R04p02_09 j
  · exact check_R04p02_10 j
  · exact check_R04p02_11 j
  · exact check_R04p02_12 j
  · exact check_R04p02_13 j
  · exact check_R04p02_14 j
  · exact check_R04p02_15 j
  · exact check_R04p02_16 j
  · exact check_R04p02_17 j
  · exact check_R04p02_18 j
  · exact check_R04p02_19 j
  · exact check_R04p02_20 j
  · exact check_R04p02_21 j

def matrix_R04p02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts00.matrix_R04p01)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R04p02 : matrix_R04p02=CFSGCoTwoNativeTwentyTwoCaches01.R04p02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches01.R04p01_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches01.R04p02_data
    CFSGCoTwoNativeTwentyTwoProducts00.cache_R04p01 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R04p02

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts00

end

end

section

/-! Fixed Co2 positive products; every whole matrix entry checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts01
open MatrixKroneckerProductReflection

private theorem check_R04p03_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 0 j%2 := by decide +kernel

private theorem check_R04p03_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 1 j%2 := by decide +kernel

private theorem check_R04p03_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 2 j%2 := by decide +kernel

private theorem check_R04p03_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 3 j%2 := by decide +kernel

private theorem check_R04p03_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 4 j%2 := by decide +kernel

private theorem check_R04p03_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 5 j%2 := by decide +kernel

private theorem check_R04p03_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 6 j%2 := by decide +kernel

private theorem check_R04p03_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 7 j%2 := by decide +kernel

private theorem check_R04p03_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 8 j%2 := by decide +kernel

private theorem check_R04p03_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 9 j%2 := by decide +kernel

private theorem check_R04p03_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 10 j%2 := by decide +kernel

private theorem check_R04p03_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 11 j%2 := by decide +kernel

private theorem check_R04p03_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 12 j%2 := by decide +kernel

private theorem check_R04p03_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 13 j%2 := by decide +kernel

private theorem check_R04p03_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 14 j%2 := by decide +kernel

private theorem check_R04p03_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 15 j%2 := by decide +kernel

private theorem check_R04p03_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 16 j%2 := by decide +kernel

private theorem check_R04p03_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 17 j%2 := by decide +kernel

private theorem check_R04p03_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 18 j%2 := by decide +kernel

private theorem check_R04p03_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 19 j%2 := by decide +kernel

private theorem check_R04p03_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 20 j%2 := by decide +kernel

private theorem check_R04p03_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit 21 j%2 := by decide +kernel

theorem checks_R04p03 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R04p03_00 j
  · exact check_R04p03_01 j
  · exact check_R04p03_02 j
  · exact check_R04p03_03 j
  · exact check_R04p03_04 j
  · exact check_R04p03_05 j
  · exact check_R04p03_06 j
  · exact check_R04p03_07 j
  · exact check_R04p03_08 j
  · exact check_R04p03_09 j
  · exact check_R04p03_10 j
  · exact check_R04p03_11 j
  · exact check_R04p03_12 j
  · exact check_R04p03_13 j
  · exact check_R04p03_14 j
  · exact check_R04p03_15 j
  · exact check_R04p03_16 j
  · exact check_R04p03_17 j
  · exact check_R04p03_18 j
  · exact check_R04p03_19 j
  · exact check_R04p03_20 j
  · exact check_R04p03_21 j

def matrix_R04p03 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts00.matrix_R04p02)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_R04p03 : matrix_R04p03=CFSGCoTwoNativeTwentyTwoCaches01.R04p03_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches01.R04p02_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches01.R04p03_data
    CFSGCoTwoNativeTwentyTwoProducts00.cache_R04p02 CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_R04p03

private theorem check_R04e02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 0 j%2 := by decide +kernel

private theorem check_R04e02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 1 j%2 := by decide +kernel

private theorem check_R04e02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 2 j%2 := by decide +kernel

private theorem check_R04e02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 3 j%2 := by decide +kernel

private theorem check_R04e02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 4 j%2 := by decide +kernel

private theorem check_R04e02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 5 j%2 := by decide +kernel

private theorem check_R04e02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 6 j%2 := by decide +kernel

private theorem check_R04e02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 7 j%2 := by decide +kernel

private theorem check_R04e02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 8 j%2 := by decide +kernel

private theorem check_R04e02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 9 j%2 := by decide +kernel

private theorem check_R04e02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 10 j%2 := by decide +kernel

private theorem check_R04e02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 11 j%2 := by decide +kernel

private theorem check_R04e02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 12 j%2 := by decide +kernel

private theorem check_R04e02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 13 j%2 := by decide +kernel

private theorem check_R04e02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 14 j%2 := by decide +kernel

private theorem check_R04e02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 15 j%2 := by decide +kernel

private theorem check_R04e02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 16 j%2 := by decide +kernel

private theorem check_R04e02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 17 j%2 := by decide +kernel

private theorem check_R04e02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 18 j%2 := by decide +kernel

private theorem check_R04e02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 19 j%2 := by decide +kernel

private theorem check_R04e02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 20 j%2 := by decide +kernel

private theorem check_R04e02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit 21 j%2 := by decide +kernel

theorem checks_R04e02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p03_rowCode i*CFSGCoTwoNativeTwentyTwoCaches01.R04p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R04e02_00 j
  · exact check_R04e02_01 j
  · exact check_R04e02_02 j
  · exact check_R04e02_03 j
  · exact check_R04e02_04 j
  · exact check_R04e02_05 j
  · exact check_R04e02_06 j
  · exact check_R04e02_07 j
  · exact check_R04e02_08 j
  · exact check_R04e02_09 j
  · exact check_R04e02_10 j
  · exact check_R04e02_11 j
  · exact check_R04e02_12 j
  · exact check_R04e02_13 j
  · exact check_R04e02_14 j
  · exact check_R04e02_15 j
  · exact check_R04e02_16 j
  · exact check_R04e02_17 j
  · exact check_R04e02_18 j
  · exact check_R04e02_19 j
  · exact check_R04e02_20 j
  · exact check_R04e02_21 j

def matrix_R04e02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts01.matrix_R04p03)*(CFSGCoTwoNativeTwentyTwoProducts01.matrix_R04p03)

theorem cache_R04e02 : matrix_R04e02=CFSGCoTwoNativeTwentyTwoCaches02.R04e02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches01.R04p03_data CFSGCoTwoNativeTwentyTwoCaches01.R04p03_data CFSGCoTwoNativeTwentyTwoCaches02.R04e02_data
    CFSGCoTwoNativeTwentyTwoProducts01.cache_R04p03 CFSGCoTwoNativeTwentyTwoProducts01.cache_R04p03
    (by decide : 22*(2-1)^2<32) checks_R04e02

private theorem check_R04e04_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 0 j%2 := by decide +kernel

private theorem check_R04e04_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 1 j%2 := by decide +kernel

private theorem check_R04e04_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 2 j%2 := by decide +kernel

private theorem check_R04e04_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 3 j%2 := by decide +kernel

private theorem check_R04e04_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 4 j%2 := by decide +kernel

private theorem check_R04e04_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 5 j%2 := by decide +kernel

private theorem check_R04e04_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 6 j%2 := by decide +kernel

private theorem check_R04e04_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 7 j%2 := by decide +kernel

private theorem check_R04e04_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 8 j%2 := by decide +kernel

private theorem check_R04e04_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 9 j%2 := by decide +kernel

private theorem check_R04e04_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 10 j%2 := by decide +kernel

private theorem check_R04e04_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 11 j%2 := by decide +kernel

private theorem check_R04e04_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 12 j%2 := by decide +kernel

private theorem check_R04e04_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 13 j%2 := by decide +kernel

private theorem check_R04e04_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 14 j%2 := by decide +kernel

private theorem check_R04e04_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 15 j%2 := by decide +kernel

private theorem check_R04e04_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 16 j%2 := by decide +kernel

private theorem check_R04e04_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 17 j%2 := by decide +kernel

private theorem check_R04e04_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 18 j%2 := by decide +kernel

private theorem check_R04e04_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 19 j%2 := by decide +kernel

private theorem check_R04e04_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 20 j%2 := by decide +kernel

private theorem check_R04e04_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 21 j%2 := by decide +kernel

theorem checks_R04e04 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R04e02_rowCode i*CFSGCoTwoNativeTwentyTwoCaches02.R04e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R04e04_00 j
  · exact check_R04e04_01 j
  · exact check_R04e04_02 j
  · exact check_R04e04_03 j
  · exact check_R04e04_04 j
  · exact check_R04e04_05 j
  · exact check_R04e04_06 j
  · exact check_R04e04_07 j
  · exact check_R04e04_08 j
  · exact check_R04e04_09 j
  · exact check_R04e04_10 j
  · exact check_R04e04_11 j
  · exact check_R04e04_12 j
  · exact check_R04e04_13 j
  · exact check_R04e04_14 j
  · exact check_R04e04_15 j
  · exact check_R04e04_16 j
  · exact check_R04e04_17 j
  · exact check_R04e04_18 j
  · exact check_R04e04_19 j
  · exact check_R04e04_20 j
  · exact check_R04e04_21 j

def matrix_R04e04 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts01.matrix_R04e02)*(CFSGCoTwoNativeTwentyTwoProducts01.matrix_R04e02)

theorem cache_R04e04 : matrix_R04e04=CFSGCoTwoNativeTwentyTwoBaseCaches.I_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches02.R04e02_data CFSGCoTwoNativeTwentyTwoCaches02.R04e02_data CFSGCoTwoNativeTwentyTwoBaseCaches.I_data
    CFSGCoTwoNativeTwentyTwoProducts01.cache_R04e02 CFSGCoTwoNativeTwentyTwoProducts01.cache_R04e02
    (by decide : 22*(2-1)^2<32) checks_R04e04

private theorem check_R05p01_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 0 j%2 := by decide +kernel

private theorem check_R05p01_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 1 j%2 := by decide +kernel

private theorem check_R05p01_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 2 j%2 := by decide +kernel

private theorem check_R05p01_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 3 j%2 := by decide +kernel

private theorem check_R05p01_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 4 j%2 := by decide +kernel

private theorem check_R05p01_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 5 j%2 := by decide +kernel

private theorem check_R05p01_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 6 j%2 := by decide +kernel

private theorem check_R05p01_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 7 j%2 := by decide +kernel

private theorem check_R05p01_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 8 j%2 := by decide +kernel

private theorem check_R05p01_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 9 j%2 := by decide +kernel

private theorem check_R05p01_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 10 j%2 := by decide +kernel

private theorem check_R05p01_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 11 j%2 := by decide +kernel

private theorem check_R05p01_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 12 j%2 := by decide +kernel

private theorem check_R05p01_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 13 j%2 := by decide +kernel

private theorem check_R05p01_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 14 j%2 := by decide +kernel

private theorem check_R05p01_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 15 j%2 := by decide +kernel

private theorem check_R05p01_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 16 j%2 := by decide +kernel

private theorem check_R05p01_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 17 j%2 := by decide +kernel

private theorem check_R05p01_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 18 j%2 := by decide +kernel

private theorem check_R05p01_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 19 j%2 := by decide +kernel

private theorem check_R05p01_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 20 j%2 := by decide +kernel

private theorem check_R05p01_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit 21 j%2 := by decide +kernel

theorem checks_R05p01 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R05p01_00 j
  · exact check_R05p01_01 j
  · exact check_R05p01_02 j
  · exact check_R05p01_03 j
  · exact check_R05p01_04 j
  · exact check_R05p01_05 j
  · exact check_R05p01_06 j
  · exact check_R05p01_07 j
  · exact check_R05p01_08 j
  · exact check_R05p01_09 j
  · exact check_R05p01_10 j
  · exact check_R05p01_11 j
  · exact check_R05p01_12 j
  · exact check_R05p01_13 j
  · exact check_R05p01_14 j
  · exact check_R05p01_15 j
  · exact check_R05p01_16 j
  · exact check_R05p01_17 j
  · exact check_R05p01_18 j
  · exact check_R05p01_19 j
  · exact check_R05p01_20 j
  · exact check_R05p01_21 j

def matrix_R05p01 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_B3)

theorem cache_R05p01 : matrix_R05p01=CFSGCoTwoNativeTwentyTwoCaches02.R05p01_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches00.B3_data CFSGCoTwoNativeTwentyTwoCaches02.R05p01_data
    CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding CFSGCoTwoNativeTwentyTwoProducts00.cache_B3
    (by decide : 22*(2-1)^2<32) checks_R05p01

private theorem check_R05p02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 0 j%2 := by decide +kernel

private theorem check_R05p02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 1 j%2 := by decide +kernel

private theorem check_R05p02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 2 j%2 := by decide +kernel

private theorem check_R05p02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 3 j%2 := by decide +kernel

private theorem check_R05p02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 4 j%2 := by decide +kernel

private theorem check_R05p02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 5 j%2 := by decide +kernel

private theorem check_R05p02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 6 j%2 := by decide +kernel

private theorem check_R05p02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 7 j%2 := by decide +kernel

private theorem check_R05p02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 8 j%2 := by decide +kernel

private theorem check_R05p02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 9 j%2 := by decide +kernel

private theorem check_R05p02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 10 j%2 := by decide +kernel

private theorem check_R05p02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 11 j%2 := by decide +kernel

private theorem check_R05p02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 12 j%2 := by decide +kernel

private theorem check_R05p02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 13 j%2 := by decide +kernel

private theorem check_R05p02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 14 j%2 := by decide +kernel

private theorem check_R05p02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 15 j%2 := by decide +kernel

private theorem check_R05p02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 16 j%2 := by decide +kernel

private theorem check_R05p02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 17 j%2 := by decide +kernel

private theorem check_R05p02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 18 j%2 := by decide +kernel

private theorem check_R05p02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 19 j%2 := by decide +kernel

private theorem check_R05p02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 20 j%2 := by decide +kernel

private theorem check_R05p02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit 21 j%2 := by decide +kernel

theorem checks_R05p02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p01_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R05p02_00 j
  · exact check_R05p02_01 j
  · exact check_R05p02_02 j
  · exact check_R05p02_03 j
  · exact check_R05p02_04 j
  · exact check_R05p02_05 j
  · exact check_R05p02_06 j
  · exact check_R05p02_07 j
  · exact check_R05p02_08 j
  · exact check_R05p02_09 j
  · exact check_R05p02_10 j
  · exact check_R05p02_11 j
  · exact check_R05p02_12 j
  · exact check_R05p02_13 j
  · exact check_R05p02_14 j
  · exact check_R05p02_15 j
  · exact check_R05p02_16 j
  · exact check_R05p02_17 j
  · exact check_R05p02_18 j
  · exact check_R05p02_19 j
  · exact check_R05p02_20 j
  · exact check_R05p02_21 j

def matrix_R05p02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts01.matrix_R05p01)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R05p02 : matrix_R05p02=CFSGCoTwoNativeTwentyTwoCaches02.R05p02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches02.R05p01_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches02.R05p02_data
    CFSGCoTwoNativeTwentyTwoProducts01.cache_R05p01 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R05p02

private theorem check_R05p03_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 0 j%2 := by decide +kernel

private theorem check_R05p03_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 1 j%2 := by decide +kernel

private theorem check_R05p03_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 2 j%2 := by decide +kernel

private theorem check_R05p03_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 3 j%2 := by decide +kernel

private theorem check_R05p03_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 4 j%2 := by decide +kernel

private theorem check_R05p03_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 5 j%2 := by decide +kernel

private theorem check_R05p03_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 6 j%2 := by decide +kernel

private theorem check_R05p03_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 7 j%2 := by decide +kernel

private theorem check_R05p03_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 8 j%2 := by decide +kernel

private theorem check_R05p03_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 9 j%2 := by decide +kernel

private theorem check_R05p03_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 10 j%2 := by decide +kernel

private theorem check_R05p03_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 11 j%2 := by decide +kernel

private theorem check_R05p03_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 12 j%2 := by decide +kernel

private theorem check_R05p03_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 13 j%2 := by decide +kernel

private theorem check_R05p03_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 14 j%2 := by decide +kernel

private theorem check_R05p03_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 15 j%2 := by decide +kernel

private theorem check_R05p03_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 16 j%2 := by decide +kernel

private theorem check_R05p03_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 17 j%2 := by decide +kernel

private theorem check_R05p03_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 18 j%2 := by decide +kernel

private theorem check_R05p03_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 19 j%2 := by decide +kernel

private theorem check_R05p03_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 20 j%2 := by decide +kernel

private theorem check_R05p03_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit 21 j%2 := by decide +kernel

theorem checks_R05p03 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R05p03_00 j
  · exact check_R05p03_01 j
  · exact check_R05p03_02 j
  · exact check_R05p03_03 j
  · exact check_R05p03_04 j
  · exact check_R05p03_05 j
  · exact check_R05p03_06 j
  · exact check_R05p03_07 j
  · exact check_R05p03_08 j
  · exact check_R05p03_09 j
  · exact check_R05p03_10 j
  · exact check_R05p03_11 j
  · exact check_R05p03_12 j
  · exact check_R05p03_13 j
  · exact check_R05p03_14 j
  · exact check_R05p03_15 j
  · exact check_R05p03_16 j
  · exact check_R05p03_17 j
  · exact check_R05p03_18 j
  · exact check_R05p03_19 j
  · exact check_R05p03_20 j
  · exact check_R05p03_21 j

def matrix_R05p03 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts01.matrix_R05p02)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B2)

theorem cache_R05p03 : matrix_R05p03=CFSGCoTwoNativeTwentyTwoCaches02.R05p03_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches02.R05p02_data CFSGCoTwoNativeTwentyTwoBaseCaches.B2_data CFSGCoTwoNativeTwentyTwoCaches02.R05p03_data
    CFSGCoTwoNativeTwentyTwoProducts01.cache_R05p02 CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B2
    (by decide : 22*(2-1)^2<32) checks_R05p03

private theorem check_R05e02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 0 j%2 := by decide +kernel

private theorem check_R05e02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 1 j%2 := by decide +kernel

private theorem check_R05e02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 2 j%2 := by decide +kernel

private theorem check_R05e02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 3 j%2 := by decide +kernel

private theorem check_R05e02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 4 j%2 := by decide +kernel

private theorem check_R05e02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 5 j%2 := by decide +kernel

private theorem check_R05e02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 6 j%2 := by decide +kernel

private theorem check_R05e02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 7 j%2 := by decide +kernel

private theorem check_R05e02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 8 j%2 := by decide +kernel

private theorem check_R05e02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 9 j%2 := by decide +kernel

private theorem check_R05e02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 10 j%2 := by decide +kernel

private theorem check_R05e02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 11 j%2 := by decide +kernel

private theorem check_R05e02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 12 j%2 := by decide +kernel

private theorem check_R05e02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 13 j%2 := by decide +kernel

private theorem check_R05e02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 14 j%2 := by decide +kernel

private theorem check_R05e02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 15 j%2 := by decide +kernel

private theorem check_R05e02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 16 j%2 := by decide +kernel

private theorem check_R05e02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 17 j%2 := by decide +kernel

private theorem check_R05e02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 18 j%2 := by decide +kernel

private theorem check_R05e02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 19 j%2 := by decide +kernel

private theorem check_R05e02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 20 j%2 := by decide +kernel

private theorem check_R05e02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit 21 j%2 := by decide +kernel

theorem checks_R05e02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p03_rowCode i*CFSGCoTwoNativeTwentyTwoCaches02.R05p03_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R05e02_00 j
  · exact check_R05e02_01 j
  · exact check_R05e02_02 j
  · exact check_R05e02_03 j
  · exact check_R05e02_04 j
  · exact check_R05e02_05 j
  · exact check_R05e02_06 j
  · exact check_R05e02_07 j
  · exact check_R05e02_08 j
  · exact check_R05e02_09 j
  · exact check_R05e02_10 j
  · exact check_R05e02_11 j
  · exact check_R05e02_12 j
  · exact check_R05e02_13 j
  · exact check_R05e02_14 j
  · exact check_R05e02_15 j
  · exact check_R05e02_16 j
  · exact check_R05e02_17 j
  · exact check_R05e02_18 j
  · exact check_R05e02_19 j
  · exact check_R05e02_20 j
  · exact check_R05e02_21 j

def matrix_R05e02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts01.matrix_R05p03)*(CFSGCoTwoNativeTwentyTwoProducts01.matrix_R05p03)

theorem cache_R05e02 : matrix_R05e02=CFSGCoTwoNativeTwentyTwoCaches03.R05e02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches02.R05p03_data CFSGCoTwoNativeTwentyTwoCaches02.R05p03_data CFSGCoTwoNativeTwentyTwoCaches03.R05e02_data
    CFSGCoTwoNativeTwentyTwoProducts01.cache_R05p03 CFSGCoTwoNativeTwentyTwoProducts01.cache_R05p03
    (by decide : 22*(2-1)^2<32) checks_R05e02

private theorem check_R05e04_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 0 j%2 := by decide +kernel

private theorem check_R05e04_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 1 j%2 := by decide +kernel

private theorem check_R05e04_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 2 j%2 := by decide +kernel

private theorem check_R05e04_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 3 j%2 := by decide +kernel

private theorem check_R05e04_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 4 j%2 := by decide +kernel

private theorem check_R05e04_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 5 j%2 := by decide +kernel

private theorem check_R05e04_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 6 j%2 := by decide +kernel

private theorem check_R05e04_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 7 j%2 := by decide +kernel

private theorem check_R05e04_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 8 j%2 := by decide +kernel

private theorem check_R05e04_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 9 j%2 := by decide +kernel

private theorem check_R05e04_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 10 j%2 := by decide +kernel

private theorem check_R05e04_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 11 j%2 := by decide +kernel

private theorem check_R05e04_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 12 j%2 := by decide +kernel

private theorem check_R05e04_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 13 j%2 := by decide +kernel

private theorem check_R05e04_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 14 j%2 := by decide +kernel

private theorem check_R05e04_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 15 j%2 := by decide +kernel

private theorem check_R05e04_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 16 j%2 := by decide +kernel

private theorem check_R05e04_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 17 j%2 := by decide +kernel

private theorem check_R05e04_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 18 j%2 := by decide +kernel

private theorem check_R05e04_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 19 j%2 := by decide +kernel

private theorem check_R05e04_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 20 j%2 := by decide +kernel

private theorem check_R05e04_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 21 j%2 := by decide +kernel

theorem checks_R05e04 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R05e02_rowCode i*CFSGCoTwoNativeTwentyTwoCaches03.R05e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R05e04_00 j
  · exact check_R05e04_01 j
  · exact check_R05e04_02 j
  · exact check_R05e04_03 j
  · exact check_R05e04_04 j
  · exact check_R05e04_05 j
  · exact check_R05e04_06 j
  · exact check_R05e04_07 j
  · exact check_R05e04_08 j
  · exact check_R05e04_09 j
  · exact check_R05e04_10 j
  · exact check_R05e04_11 j
  · exact check_R05e04_12 j
  · exact check_R05e04_13 j
  · exact check_R05e04_14 j
  · exact check_R05e04_15 j
  · exact check_R05e04_16 j
  · exact check_R05e04_17 j
  · exact check_R05e04_18 j
  · exact check_R05e04_19 j
  · exact check_R05e04_20 j
  · exact check_R05e04_21 j

def matrix_R05e04 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts01.matrix_R05e02)*(CFSGCoTwoNativeTwentyTwoProducts01.matrix_R05e02)

theorem cache_R05e04 : matrix_R05e04=CFSGCoTwoNativeTwentyTwoBaseCaches.I_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches03.R05e02_data CFSGCoTwoNativeTwentyTwoCaches03.R05e02_data CFSGCoTwoNativeTwentyTwoBaseCaches.I_data
    CFSGCoTwoNativeTwentyTwoProducts01.cache_R05e02 CFSGCoTwoNativeTwentyTwoProducts01.cache_R05e02
    (by decide : 22*(2-1)^2<32) checks_R05e04

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts01

end

end

section

/-! Fixed Co2 positive products; every whole matrix entry checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts02
open MatrixKroneckerProductReflection

private theorem check_R06p03_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 0 j%2 := by decide +kernel

private theorem check_R06p03_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 1 j%2 := by decide +kernel

private theorem check_R06p03_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 2 j%2 := by decide +kernel

private theorem check_R06p03_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 3 j%2 := by decide +kernel

private theorem check_R06p03_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 4 j%2 := by decide +kernel

private theorem check_R06p03_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 5 j%2 := by decide +kernel

private theorem check_R06p03_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 6 j%2 := by decide +kernel

private theorem check_R06p03_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 7 j%2 := by decide +kernel

private theorem check_R06p03_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 8 j%2 := by decide +kernel

private theorem check_R06p03_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 9 j%2 := by decide +kernel

private theorem check_R06p03_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 10 j%2 := by decide +kernel

private theorem check_R06p03_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 11 j%2 := by decide +kernel

private theorem check_R06p03_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 12 j%2 := by decide +kernel

private theorem check_R06p03_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 13 j%2 := by decide +kernel

private theorem check_R06p03_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 14 j%2 := by decide +kernel

private theorem check_R06p03_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 15 j%2 := by decide +kernel

private theorem check_R06p03_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 16 j%2 := by decide +kernel

private theorem check_R06p03_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 17 j%2 := by decide +kernel

private theorem check_R06p03_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 18 j%2 := by decide +kernel

private theorem check_R06p03_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 19 j%2 := by decide +kernel

private theorem check_R06p03_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 20 j%2 := by decide +kernel

private theorem check_R06p03_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit 21 j%2 := by decide +kernel

theorem checks_R06p03 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R06p03_00 j
  · exact check_R06p03_01 j
  · exact check_R06p03_02 j
  · exact check_R06p03_03 j
  · exact check_R06p03_04 j
  · exact check_R06p03_05 j
  · exact check_R06p03_06 j
  · exact check_R06p03_07 j
  · exact check_R06p03_08 j
  · exact check_R06p03_09 j
  · exact check_R06p03_10 j
  · exact check_R06p03_11 j
  · exact check_R06p03_12 j
  · exact check_R06p03_13 j
  · exact check_R06p03_14 j
  · exact check_R06p03_15 j
  · exact check_R06p03_16 j
  · exact check_R06p03_17 j
  · exact check_R06p03_18 j
  · exact check_R06p03_19 j
  · exact check_R06p03_20 j
  · exact check_R06p03_21 j

def matrix_R06p03 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts00.matrix_R04p02)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B4)

theorem cache_R06p03 : matrix_R06p03=CFSGCoTwoNativeTwentyTwoCaches03.R06p03_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches01.R04p02_data CFSGCoTwoNativeTwentyTwoBaseCaches.B4_data CFSGCoTwoNativeTwentyTwoCaches03.R06p03_data
    CFSGCoTwoNativeTwentyTwoProducts00.cache_R04p02 CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B4
    (by decide : 22*(2-1)^2<32) checks_R06p03

private theorem check_R06p04_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 0 j%2 := by decide +kernel

private theorem check_R06p04_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 1 j%2 := by decide +kernel

private theorem check_R06p04_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 2 j%2 := by decide +kernel

private theorem check_R06p04_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 3 j%2 := by decide +kernel

private theorem check_R06p04_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 4 j%2 := by decide +kernel

private theorem check_R06p04_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 5 j%2 := by decide +kernel

private theorem check_R06p04_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 6 j%2 := by decide +kernel

private theorem check_R06p04_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 7 j%2 := by decide +kernel

private theorem check_R06p04_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 8 j%2 := by decide +kernel

private theorem check_R06p04_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 9 j%2 := by decide +kernel

private theorem check_R06p04_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 10 j%2 := by decide +kernel

private theorem check_R06p04_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 11 j%2 := by decide +kernel

private theorem check_R06p04_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 12 j%2 := by decide +kernel

private theorem check_R06p04_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 13 j%2 := by decide +kernel

private theorem check_R06p04_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 14 j%2 := by decide +kernel

private theorem check_R06p04_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 15 j%2 := by decide +kernel

private theorem check_R06p04_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 16 j%2 := by decide +kernel

private theorem check_R06p04_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 17 j%2 := by decide +kernel

private theorem check_R06p04_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 18 j%2 := by decide +kernel

private theorem check_R06p04_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 19 j%2 := by decide +kernel

private theorem check_R06p04_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 20 j%2 := by decide +kernel

private theorem check_R06p04_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit 21 j%2 := by decide +kernel

theorem checks_R06p04 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p03_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R06p04_00 j
  · exact check_R06p04_01 j
  · exact check_R06p04_02 j
  · exact check_R06p04_03 j
  · exact check_R06p04_04 j
  · exact check_R06p04_05 j
  · exact check_R06p04_06 j
  · exact check_R06p04_07 j
  · exact check_R06p04_08 j
  · exact check_R06p04_09 j
  · exact check_R06p04_10 j
  · exact check_R06p04_11 j
  · exact check_R06p04_12 j
  · exact check_R06p04_13 j
  · exact check_R06p04_14 j
  · exact check_R06p04_15 j
  · exact check_R06p04_16 j
  · exact check_R06p04_17 j
  · exact check_R06p04_18 j
  · exact check_R06p04_19 j
  · exact check_R06p04_20 j
  · exact check_R06p04_21 j

def matrix_R06p04 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts02.matrix_R06p03)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R06p04 : matrix_R06p04=CFSGCoTwoNativeTwentyTwoCaches03.R06p04_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches03.R06p03_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches03.R06p04_data
    CFSGCoTwoNativeTwentyTwoProducts02.cache_R06p03 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R06p04

private theorem check_R06p05_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 0 j%2 := by decide +kernel

private theorem check_R06p05_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 1 j%2 := by decide +kernel

private theorem check_R06p05_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 2 j%2 := by decide +kernel

private theorem check_R06p05_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 3 j%2 := by decide +kernel

private theorem check_R06p05_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 4 j%2 := by decide +kernel

private theorem check_R06p05_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 5 j%2 := by decide +kernel

private theorem check_R06p05_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 6 j%2 := by decide +kernel

private theorem check_R06p05_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 7 j%2 := by decide +kernel

private theorem check_R06p05_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 8 j%2 := by decide +kernel

private theorem check_R06p05_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 9 j%2 := by decide +kernel

private theorem check_R06p05_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 10 j%2 := by decide +kernel

private theorem check_R06p05_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 11 j%2 := by decide +kernel

private theorem check_R06p05_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 12 j%2 := by decide +kernel

private theorem check_R06p05_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 13 j%2 := by decide +kernel

private theorem check_R06p05_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 14 j%2 := by decide +kernel

private theorem check_R06p05_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 15 j%2 := by decide +kernel

private theorem check_R06p05_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 16 j%2 := by decide +kernel

private theorem check_R06p05_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 17 j%2 := by decide +kernel

private theorem check_R06p05_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 18 j%2 := by decide +kernel

private theorem check_R06p05_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 19 j%2 := by decide +kernel

private theorem check_R06p05_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 20 j%2 := by decide +kernel

private theorem check_R06p05_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit 21 j%2 := by decide +kernel

theorem checks_R06p05 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p04_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R06p05_00 j
  · exact check_R06p05_01 j
  · exact check_R06p05_02 j
  · exact check_R06p05_03 j
  · exact check_R06p05_04 j
  · exact check_R06p05_05 j
  · exact check_R06p05_06 j
  · exact check_R06p05_07 j
  · exact check_R06p05_08 j
  · exact check_R06p05_09 j
  · exact check_R06p05_10 j
  · exact check_R06p05_11 j
  · exact check_R06p05_12 j
  · exact check_R06p05_13 j
  · exact check_R06p05_14 j
  · exact check_R06p05_15 j
  · exact check_R06p05_16 j
  · exact check_R06p05_17 j
  · exact check_R06p05_18 j
  · exact check_R06p05_19 j
  · exact check_R06p05_20 j
  · exact check_R06p05_21 j

def matrix_R06p05 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts02.matrix_R06p04)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_R06p05 : matrix_R06p05=CFSGCoTwoNativeTwentyTwoCaches03.R06p05_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches03.R06p04_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches03.R06p05_data
    CFSGCoTwoNativeTwentyTwoProducts02.cache_R06p04 CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_R06p05

private theorem check_R06p06_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 0 j%2 := by decide +kernel

private theorem check_R06p06_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 1 j%2 := by decide +kernel

private theorem check_R06p06_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 2 j%2 := by decide +kernel

private theorem check_R06p06_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 3 j%2 := by decide +kernel

private theorem check_R06p06_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 4 j%2 := by decide +kernel

private theorem check_R06p06_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 5 j%2 := by decide +kernel

private theorem check_R06p06_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 6 j%2 := by decide +kernel

private theorem check_R06p06_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 7 j%2 := by decide +kernel

private theorem check_R06p06_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 8 j%2 := by decide +kernel

private theorem check_R06p06_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 9 j%2 := by decide +kernel

private theorem check_R06p06_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 10 j%2 := by decide +kernel

private theorem check_R06p06_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 11 j%2 := by decide +kernel

private theorem check_R06p06_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 12 j%2 := by decide +kernel

private theorem check_R06p06_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 13 j%2 := by decide +kernel

private theorem check_R06p06_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 14 j%2 := by decide +kernel

private theorem check_R06p06_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 15 j%2 := by decide +kernel

private theorem check_R06p06_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 16 j%2 := by decide +kernel

private theorem check_R06p06_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 17 j%2 := by decide +kernel

private theorem check_R06p06_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 18 j%2 := by decide +kernel

private theorem check_R06p06_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 19 j%2 := by decide +kernel

private theorem check_R06p06_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 20 j%2 := by decide +kernel

private theorem check_R06p06_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit 21 j%2 := by decide +kernel

theorem checks_R06p06 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches03.R06p05_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R06p06_00 j
  · exact check_R06p06_01 j
  · exact check_R06p06_02 j
  · exact check_R06p06_03 j
  · exact check_R06p06_04 j
  · exact check_R06p06_05 j
  · exact check_R06p06_06 j
  · exact check_R06p06_07 j
  · exact check_R06p06_08 j
  · exact check_R06p06_09 j
  · exact check_R06p06_10 j
  · exact check_R06p06_11 j
  · exact check_R06p06_12 j
  · exact check_R06p06_13 j
  · exact check_R06p06_14 j
  · exact check_R06p06_15 j
  · exact check_R06p06_16 j
  · exact check_R06p06_17 j
  · exact check_R06p06_18 j
  · exact check_R06p06_19 j
  · exact check_R06p06_20 j
  · exact check_R06p06_21 j

def matrix_R06p06 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts02.matrix_R06p05)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R06p06 : matrix_R06p06=CFSGCoTwoNativeTwentyTwoCaches04.R06p06_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches03.R06p05_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches04.R06p06_data
    CFSGCoTwoNativeTwentyTwoProducts02.cache_R06p05 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R06p06

private theorem check_R06p07_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 0 j%2 := by decide +kernel

private theorem check_R06p07_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 1 j%2 := by decide +kernel

private theorem check_R06p07_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 2 j%2 := by decide +kernel

private theorem check_R06p07_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 3 j%2 := by decide +kernel

private theorem check_R06p07_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 4 j%2 := by decide +kernel

private theorem check_R06p07_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 5 j%2 := by decide +kernel

private theorem check_R06p07_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 6 j%2 := by decide +kernel

private theorem check_R06p07_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 7 j%2 := by decide +kernel

private theorem check_R06p07_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 8 j%2 := by decide +kernel

private theorem check_R06p07_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 9 j%2 := by decide +kernel

private theorem check_R06p07_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 10 j%2 := by decide +kernel

private theorem check_R06p07_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 11 j%2 := by decide +kernel

private theorem check_R06p07_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 12 j%2 := by decide +kernel

private theorem check_R06p07_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 13 j%2 := by decide +kernel

private theorem check_R06p07_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 14 j%2 := by decide +kernel

private theorem check_R06p07_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 15 j%2 := by decide +kernel

private theorem check_R06p07_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 16 j%2 := by decide +kernel

private theorem check_R06p07_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 17 j%2 := by decide +kernel

private theorem check_R06p07_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 18 j%2 := by decide +kernel

private theorem check_R06p07_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 19 j%2 := by decide +kernel

private theorem check_R06p07_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 20 j%2 := by decide +kernel

private theorem check_R06p07_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit 21 j%2 := by decide +kernel

theorem checks_R06p07 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p06_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R06p07_00 j
  · exact check_R06p07_01 j
  · exact check_R06p07_02 j
  · exact check_R06p07_03 j
  · exact check_R06p07_04 j
  · exact check_R06p07_05 j
  · exact check_R06p07_06 j
  · exact check_R06p07_07 j
  · exact check_R06p07_08 j
  · exact check_R06p07_09 j
  · exact check_R06p07_10 j
  · exact check_R06p07_11 j
  · exact check_R06p07_12 j
  · exact check_R06p07_13 j
  · exact check_R06p07_14 j
  · exact check_R06p07_15 j
  · exact check_R06p07_16 j
  · exact check_R06p07_17 j
  · exact check_R06p07_18 j
  · exact check_R06p07_19 j
  · exact check_R06p07_20 j
  · exact check_R06p07_21 j

def matrix_R06p07 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts02.matrix_R06p06)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_R06p07 : matrix_R06p07=CFSGCoTwoNativeTwentyTwoCaches04.R06p07_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches04.R06p06_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches04.R06p07_data
    CFSGCoTwoNativeTwentyTwoProducts02.cache_R06p06 CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_R06p07

private theorem check_R06e02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 0 j%2 := by decide +kernel

private theorem check_R06e02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 1 j%2 := by decide +kernel

private theorem check_R06e02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 2 j%2 := by decide +kernel

private theorem check_R06e02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 3 j%2 := by decide +kernel

private theorem check_R06e02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 4 j%2 := by decide +kernel

private theorem check_R06e02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 5 j%2 := by decide +kernel

private theorem check_R06e02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 6 j%2 := by decide +kernel

private theorem check_R06e02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 7 j%2 := by decide +kernel

private theorem check_R06e02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 8 j%2 := by decide +kernel

private theorem check_R06e02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 9 j%2 := by decide +kernel

private theorem check_R06e02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 10 j%2 := by decide +kernel

private theorem check_R06e02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 11 j%2 := by decide +kernel

private theorem check_R06e02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 12 j%2 := by decide +kernel

private theorem check_R06e02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 13 j%2 := by decide +kernel

private theorem check_R06e02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 14 j%2 := by decide +kernel

private theorem check_R06e02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 15 j%2 := by decide +kernel

private theorem check_R06e02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 16 j%2 := by decide +kernel

private theorem check_R06e02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 17 j%2 := by decide +kernel

private theorem check_R06e02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 18 j%2 := by decide +kernel

private theorem check_R06e02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 19 j%2 := by decide +kernel

private theorem check_R06e02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 20 j%2 := by decide +kernel

private theorem check_R06e02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit 21 j%2 := by decide +kernel

theorem checks_R06e02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06p07_rowCode i*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R06e02_00 j
  · exact check_R06e02_01 j
  · exact check_R06e02_02 j
  · exact check_R06e02_03 j
  · exact check_R06e02_04 j
  · exact check_R06e02_05 j
  · exact check_R06e02_06 j
  · exact check_R06e02_07 j
  · exact check_R06e02_08 j
  · exact check_R06e02_09 j
  · exact check_R06e02_10 j
  · exact check_R06e02_11 j
  · exact check_R06e02_12 j
  · exact check_R06e02_13 j
  · exact check_R06e02_14 j
  · exact check_R06e02_15 j
  · exact check_R06e02_16 j
  · exact check_R06e02_17 j
  · exact check_R06e02_18 j
  · exact check_R06e02_19 j
  · exact check_R06e02_20 j
  · exact check_R06e02_21 j

def matrix_R06e02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts02.matrix_R06p07)*(CFSGCoTwoNativeTwentyTwoProducts02.matrix_R06p07)

theorem cache_R06e02 : matrix_R06e02=CFSGCoTwoNativeTwentyTwoCaches04.R06e02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches04.R06p07_data CFSGCoTwoNativeTwentyTwoCaches04.R06p07_data CFSGCoTwoNativeTwentyTwoCaches04.R06e02_data
    CFSGCoTwoNativeTwentyTwoProducts02.cache_R06p07 CFSGCoTwoNativeTwentyTwoProducts02.cache_R06p07
    (by decide : 22*(2-1)^2<32) checks_R06e02

private theorem check_R06e03_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 0 j%2 := by decide +kernel

private theorem check_R06e03_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 1 j%2 := by decide +kernel

private theorem check_R06e03_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 2 j%2 := by decide +kernel

private theorem check_R06e03_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 3 j%2 := by decide +kernel

private theorem check_R06e03_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 4 j%2 := by decide +kernel

private theorem check_R06e03_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 5 j%2 := by decide +kernel

private theorem check_R06e03_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 6 j%2 := by decide +kernel

private theorem check_R06e03_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 7 j%2 := by decide +kernel

private theorem check_R06e03_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 8 j%2 := by decide +kernel

private theorem check_R06e03_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 9 j%2 := by decide +kernel

private theorem check_R06e03_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 10 j%2 := by decide +kernel

private theorem check_R06e03_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 11 j%2 := by decide +kernel

private theorem check_R06e03_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 12 j%2 := by decide +kernel

private theorem check_R06e03_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 13 j%2 := by decide +kernel

private theorem check_R06e03_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 14 j%2 := by decide +kernel

private theorem check_R06e03_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 15 j%2 := by decide +kernel

private theorem check_R06e03_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 16 j%2 := by decide +kernel

private theorem check_R06e03_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 17 j%2 := by decide +kernel

private theorem check_R06e03_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 18 j%2 := by decide +kernel

private theorem check_R06e03_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 19 j%2 := by decide +kernel

private theorem check_R06e03_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 20 j%2 := by decide +kernel

private theorem check_R06e03_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 21 j%2 := by decide +kernel

theorem checks_R06e03 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R06e02_rowCode i*CFSGCoTwoNativeTwentyTwoCaches04.R06p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R06e03_00 j
  · exact check_R06e03_01 j
  · exact check_R06e03_02 j
  · exact check_R06e03_03 j
  · exact check_R06e03_04 j
  · exact check_R06e03_05 j
  · exact check_R06e03_06 j
  · exact check_R06e03_07 j
  · exact check_R06e03_08 j
  · exact check_R06e03_09 j
  · exact check_R06e03_10 j
  · exact check_R06e03_11 j
  · exact check_R06e03_12 j
  · exact check_R06e03_13 j
  · exact check_R06e03_14 j
  · exact check_R06e03_15 j
  · exact check_R06e03_16 j
  · exact check_R06e03_17 j
  · exact check_R06e03_18 j
  · exact check_R06e03_19 j
  · exact check_R06e03_20 j
  · exact check_R06e03_21 j

def matrix_R06e03 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts02.matrix_R06e02)*(CFSGCoTwoNativeTwentyTwoProducts02.matrix_R06p07)

theorem cache_R06e03 : matrix_R06e03=CFSGCoTwoNativeTwentyTwoBaseCaches.I_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches04.R06e02_data CFSGCoTwoNativeTwentyTwoCaches04.R06p07_data CFSGCoTwoNativeTwentyTwoBaseCaches.I_data
    CFSGCoTwoNativeTwentyTwoProducts02.cache_R06e02 CFSGCoTwoNativeTwentyTwoProducts02.cache_R06p07
    (by decide : 22*(2-1)^2<32) checks_R06e03

private theorem check_R07p03_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 0 j%2 := by decide +kernel

private theorem check_R07p03_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 1 j%2 := by decide +kernel

private theorem check_R07p03_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 2 j%2 := by decide +kernel

private theorem check_R07p03_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 3 j%2 := by decide +kernel

private theorem check_R07p03_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 4 j%2 := by decide +kernel

private theorem check_R07p03_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 5 j%2 := by decide +kernel

private theorem check_R07p03_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 6 j%2 := by decide +kernel

private theorem check_R07p03_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 7 j%2 := by decide +kernel

private theorem check_R07p03_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 8 j%2 := by decide +kernel

private theorem check_R07p03_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 9 j%2 := by decide +kernel

private theorem check_R07p03_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 10 j%2 := by decide +kernel

private theorem check_R07p03_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 11 j%2 := by decide +kernel

private theorem check_R07p03_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 12 j%2 := by decide +kernel

private theorem check_R07p03_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 13 j%2 := by decide +kernel

private theorem check_R07p03_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 14 j%2 := by decide +kernel

private theorem check_R07p03_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 15 j%2 := by decide +kernel

private theorem check_R07p03_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 16 j%2 := by decide +kernel

private theorem check_R07p03_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 17 j%2 := by decide +kernel

private theorem check_R07p03_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 18 j%2 := by decide +kernel

private theorem check_R07p03_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 19 j%2 := by decide +kernel

private theorem check_R07p03_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 20 j%2 := by decide +kernel

private theorem check_R07p03_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit 21 j%2 := by decide +kernel

theorem checks_R07p03 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches01.R04p02_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07p03_00 j
  · exact check_R07p03_01 j
  · exact check_R07p03_02 j
  · exact check_R07p03_03 j
  · exact check_R07p03_04 j
  · exact check_R07p03_05 j
  · exact check_R07p03_06 j
  · exact check_R07p03_07 j
  · exact check_R07p03_08 j
  · exact check_R07p03_09 j
  · exact check_R07p03_10 j
  · exact check_R07p03_11 j
  · exact check_R07p03_12 j
  · exact check_R07p03_13 j
  · exact check_R07p03_14 j
  · exact check_R07p03_15 j
  · exact check_R07p03_16 j
  · exact check_R07p03_17 j
  · exact check_R07p03_18 j
  · exact check_R07p03_19 j
  · exact check_R07p03_20 j
  · exact check_R07p03_21 j

def matrix_R07p03 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts00.matrix_R04p02)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_B3)

theorem cache_R07p03 : matrix_R07p03=CFSGCoTwoNativeTwentyTwoCaches04.R07p03_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches01.R04p02_data CFSGCoTwoNativeTwentyTwoCaches00.B3_data CFSGCoTwoNativeTwentyTwoCaches04.R07p03_data
    CFSGCoTwoNativeTwentyTwoProducts00.cache_R04p02 CFSGCoTwoNativeTwentyTwoProducts00.cache_B3
    (by decide : 22*(2-1)^2<32) checks_R07p03

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts02

end

end

section

/-! Fixed Co2 positive products; every whole matrix entry checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts03
open MatrixKroneckerProductReflection

private theorem check_R07p04_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 0 j%2 := by decide +kernel

private theorem check_R07p04_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 1 j%2 := by decide +kernel

private theorem check_R07p04_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 2 j%2 := by decide +kernel

private theorem check_R07p04_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 3 j%2 := by decide +kernel

private theorem check_R07p04_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 4 j%2 := by decide +kernel

private theorem check_R07p04_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 5 j%2 := by decide +kernel

private theorem check_R07p04_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 6 j%2 := by decide +kernel

private theorem check_R07p04_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 7 j%2 := by decide +kernel

private theorem check_R07p04_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 8 j%2 := by decide +kernel

private theorem check_R07p04_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 9 j%2 := by decide +kernel

private theorem check_R07p04_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 10 j%2 := by decide +kernel

private theorem check_R07p04_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 11 j%2 := by decide +kernel

private theorem check_R07p04_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 12 j%2 := by decide +kernel

private theorem check_R07p04_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 13 j%2 := by decide +kernel

private theorem check_R07p04_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 14 j%2 := by decide +kernel

private theorem check_R07p04_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 15 j%2 := by decide +kernel

private theorem check_R07p04_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 16 j%2 := by decide +kernel

private theorem check_R07p04_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 17 j%2 := by decide +kernel

private theorem check_R07p04_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 18 j%2 := by decide +kernel

private theorem check_R07p04_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 19 j%2 := by decide +kernel

private theorem check_R07p04_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 20 j%2 := by decide +kernel

private theorem check_R07p04_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit 21 j%2 := by decide +kernel

theorem checks_R07p04 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches04.R07p03_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07p04_00 j
  · exact check_R07p04_01 j
  · exact check_R07p04_02 j
  · exact check_R07p04_03 j
  · exact check_R07p04_04 j
  · exact check_R07p04_05 j
  · exact check_R07p04_06 j
  · exact check_R07p04_07 j
  · exact check_R07p04_08 j
  · exact check_R07p04_09 j
  · exact check_R07p04_10 j
  · exact check_R07p04_11 j
  · exact check_R07p04_12 j
  · exact check_R07p04_13 j
  · exact check_R07p04_14 j
  · exact check_R07p04_15 j
  · exact check_R07p04_16 j
  · exact check_R07p04_17 j
  · exact check_R07p04_18 j
  · exact check_R07p04_19 j
  · exact check_R07p04_20 j
  · exact check_R07p04_21 j

def matrix_R07p04 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts02.matrix_R07p03)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R07p04 : matrix_R07p04=CFSGCoTwoNativeTwentyTwoCaches05.R07p04_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches04.R07p03_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches05.R07p04_data
    CFSGCoTwoNativeTwentyTwoProducts02.cache_R07p03 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R07p04

private theorem check_R07p05_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 0 j%2 := by decide +kernel

private theorem check_R07p05_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 1 j%2 := by decide +kernel

private theorem check_R07p05_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 2 j%2 := by decide +kernel

private theorem check_R07p05_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 3 j%2 := by decide +kernel

private theorem check_R07p05_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 4 j%2 := by decide +kernel

private theorem check_R07p05_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 5 j%2 := by decide +kernel

private theorem check_R07p05_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 6 j%2 := by decide +kernel

private theorem check_R07p05_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 7 j%2 := by decide +kernel

private theorem check_R07p05_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 8 j%2 := by decide +kernel

private theorem check_R07p05_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 9 j%2 := by decide +kernel

private theorem check_R07p05_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 10 j%2 := by decide +kernel

private theorem check_R07p05_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 11 j%2 := by decide +kernel

private theorem check_R07p05_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 12 j%2 := by decide +kernel

private theorem check_R07p05_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 13 j%2 := by decide +kernel

private theorem check_R07p05_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 14 j%2 := by decide +kernel

private theorem check_R07p05_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 15 j%2 := by decide +kernel

private theorem check_R07p05_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 16 j%2 := by decide +kernel

private theorem check_R07p05_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 17 j%2 := by decide +kernel

private theorem check_R07p05_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 18 j%2 := by decide +kernel

private theorem check_R07p05_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 19 j%2 := by decide +kernel

private theorem check_R07p05_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 20 j%2 := by decide +kernel

private theorem check_R07p05_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit 21 j%2 := by decide +kernel

theorem checks_R07p05 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p04_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07p05_00 j
  · exact check_R07p05_01 j
  · exact check_R07p05_02 j
  · exact check_R07p05_03 j
  · exact check_R07p05_04 j
  · exact check_R07p05_05 j
  · exact check_R07p05_06 j
  · exact check_R07p05_07 j
  · exact check_R07p05_08 j
  · exact check_R07p05_09 j
  · exact check_R07p05_10 j
  · exact check_R07p05_11 j
  · exact check_R07p05_12 j
  · exact check_R07p05_13 j
  · exact check_R07p05_14 j
  · exact check_R07p05_15 j
  · exact check_R07p05_16 j
  · exact check_R07p05_17 j
  · exact check_R07p05_18 j
  · exact check_R07p05_19 j
  · exact check_R07p05_20 j
  · exact check_R07p05_21 j

def matrix_R07p05 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts03.matrix_R07p04)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B4)

theorem cache_R07p05 : matrix_R07p05=CFSGCoTwoNativeTwentyTwoCaches05.R07p05_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches05.R07p04_data CFSGCoTwoNativeTwentyTwoBaseCaches.B4_data CFSGCoTwoNativeTwentyTwoCaches05.R07p05_data
    CFSGCoTwoNativeTwentyTwoProducts03.cache_R07p04 CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B4
    (by decide : 22*(2-1)^2<32) checks_R07p05

private theorem check_R07p06_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 0 j%2 := by decide +kernel

private theorem check_R07p06_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 1 j%2 := by decide +kernel

private theorem check_R07p06_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 2 j%2 := by decide +kernel

private theorem check_R07p06_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 3 j%2 := by decide +kernel

private theorem check_R07p06_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 4 j%2 := by decide +kernel

private theorem check_R07p06_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 5 j%2 := by decide +kernel

private theorem check_R07p06_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 6 j%2 := by decide +kernel

private theorem check_R07p06_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 7 j%2 := by decide +kernel

private theorem check_R07p06_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 8 j%2 := by decide +kernel

private theorem check_R07p06_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 9 j%2 := by decide +kernel

private theorem check_R07p06_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 10 j%2 := by decide +kernel

private theorem check_R07p06_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 11 j%2 := by decide +kernel

private theorem check_R07p06_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 12 j%2 := by decide +kernel

private theorem check_R07p06_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 13 j%2 := by decide +kernel

private theorem check_R07p06_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 14 j%2 := by decide +kernel

private theorem check_R07p06_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 15 j%2 := by decide +kernel

private theorem check_R07p06_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 16 j%2 := by decide +kernel

private theorem check_R07p06_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 17 j%2 := by decide +kernel

private theorem check_R07p06_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 18 j%2 := by decide +kernel

private theorem check_R07p06_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 19 j%2 := by decide +kernel

private theorem check_R07p06_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 20 j%2 := by decide +kernel

private theorem check_R07p06_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit 21 j%2 := by decide +kernel

theorem checks_R07p06 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p05_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07p06_00 j
  · exact check_R07p06_01 j
  · exact check_R07p06_02 j
  · exact check_R07p06_03 j
  · exact check_R07p06_04 j
  · exact check_R07p06_05 j
  · exact check_R07p06_06 j
  · exact check_R07p06_07 j
  · exact check_R07p06_08 j
  · exact check_R07p06_09 j
  · exact check_R07p06_10 j
  · exact check_R07p06_11 j
  · exact check_R07p06_12 j
  · exact check_R07p06_13 j
  · exact check_R07p06_14 j
  · exact check_R07p06_15 j
  · exact check_R07p06_16 j
  · exact check_R07p06_17 j
  · exact check_R07p06_18 j
  · exact check_R07p06_19 j
  · exact check_R07p06_20 j
  · exact check_R07p06_21 j

def matrix_R07p06 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts03.matrix_R07p05)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R07p06 : matrix_R07p06=CFSGCoTwoNativeTwentyTwoCaches05.R07p06_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches05.R07p05_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches05.R07p06_data
    CFSGCoTwoNativeTwentyTwoProducts03.cache_R07p05 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R07p06

private theorem check_R07p07_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 0 j%2 := by decide +kernel

private theorem check_R07p07_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 1 j%2 := by decide +kernel

private theorem check_R07p07_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 2 j%2 := by decide +kernel

private theorem check_R07p07_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 3 j%2 := by decide +kernel

private theorem check_R07p07_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 4 j%2 := by decide +kernel

private theorem check_R07p07_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 5 j%2 := by decide +kernel

private theorem check_R07p07_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 6 j%2 := by decide +kernel

private theorem check_R07p07_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 7 j%2 := by decide +kernel

private theorem check_R07p07_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 8 j%2 := by decide +kernel

private theorem check_R07p07_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 9 j%2 := by decide +kernel

private theorem check_R07p07_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 10 j%2 := by decide +kernel

private theorem check_R07p07_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 11 j%2 := by decide +kernel

private theorem check_R07p07_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 12 j%2 := by decide +kernel

private theorem check_R07p07_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 13 j%2 := by decide +kernel

private theorem check_R07p07_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 14 j%2 := by decide +kernel

private theorem check_R07p07_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 15 j%2 := by decide +kernel

private theorem check_R07p07_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 16 j%2 := by decide +kernel

private theorem check_R07p07_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 17 j%2 := by decide +kernel

private theorem check_R07p07_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 18 j%2 := by decide +kernel

private theorem check_R07p07_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 19 j%2 := by decide +kernel

private theorem check_R07p07_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 20 j%2 := by decide +kernel

private theorem check_R07p07_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit 21 j%2 := by decide +kernel

theorem checks_R07p07 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p06_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07p07_00 j
  · exact check_R07p07_01 j
  · exact check_R07p07_02 j
  · exact check_R07p07_03 j
  · exact check_R07p07_04 j
  · exact check_R07p07_05 j
  · exact check_R07p07_06 j
  · exact check_R07p07_07 j
  · exact check_R07p07_08 j
  · exact check_R07p07_09 j
  · exact check_R07p07_10 j
  · exact check_R07p07_11 j
  · exact check_R07p07_12 j
  · exact check_R07p07_13 j
  · exact check_R07p07_14 j
  · exact check_R07p07_15 j
  · exact check_R07p07_16 j
  · exact check_R07p07_17 j
  · exact check_R07p07_18 j
  · exact check_R07p07_19 j
  · exact check_R07p07_20 j
  · exact check_R07p07_21 j

def matrix_R07p07 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts03.matrix_R07p06)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_R07p07 : matrix_R07p07=CFSGCoTwoNativeTwentyTwoCaches05.R07p07_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches05.R07p06_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches05.R07p07_data
    CFSGCoTwoNativeTwentyTwoProducts03.cache_R07p06 CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_R07p07

private theorem check_R07p08_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 0 j%2 := by decide +kernel

private theorem check_R07p08_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 1 j%2 := by decide +kernel

private theorem check_R07p08_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 2 j%2 := by decide +kernel

private theorem check_R07p08_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 3 j%2 := by decide +kernel

private theorem check_R07p08_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 4 j%2 := by decide +kernel

private theorem check_R07p08_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 5 j%2 := by decide +kernel

private theorem check_R07p08_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 6 j%2 := by decide +kernel

private theorem check_R07p08_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 7 j%2 := by decide +kernel

private theorem check_R07p08_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 8 j%2 := by decide +kernel

private theorem check_R07p08_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 9 j%2 := by decide +kernel

private theorem check_R07p08_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 10 j%2 := by decide +kernel

private theorem check_R07p08_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 11 j%2 := by decide +kernel

private theorem check_R07p08_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 12 j%2 := by decide +kernel

private theorem check_R07p08_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 13 j%2 := by decide +kernel

private theorem check_R07p08_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 14 j%2 := by decide +kernel

private theorem check_R07p08_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 15 j%2 := by decide +kernel

private theorem check_R07p08_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 16 j%2 := by decide +kernel

private theorem check_R07p08_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 17 j%2 := by decide +kernel

private theorem check_R07p08_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 18 j%2 := by decide +kernel

private theorem check_R07p08_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 19 j%2 := by decide +kernel

private theorem check_R07p08_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 20 j%2 := by decide +kernel

private theorem check_R07p08_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit 21 j%2 := by decide +kernel

theorem checks_R07p08 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches05.R07p07_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07p08_00 j
  · exact check_R07p08_01 j
  · exact check_R07p08_02 j
  · exact check_R07p08_03 j
  · exact check_R07p08_04 j
  · exact check_R07p08_05 j
  · exact check_R07p08_06 j
  · exact check_R07p08_07 j
  · exact check_R07p08_08 j
  · exact check_R07p08_09 j
  · exact check_R07p08_10 j
  · exact check_R07p08_11 j
  · exact check_R07p08_12 j
  · exact check_R07p08_13 j
  · exact check_R07p08_14 j
  · exact check_R07p08_15 j
  · exact check_R07p08_16 j
  · exact check_R07p08_17 j
  · exact check_R07p08_18 j
  · exact check_R07p08_19 j
  · exact check_R07p08_20 j
  · exact check_R07p08_21 j

def matrix_R07p08 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts03.matrix_R07p07)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R07p08 : matrix_R07p08=CFSGCoTwoNativeTwentyTwoCaches06.R07p08_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches05.R07p07_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches06.R07p08_data
    CFSGCoTwoNativeTwentyTwoProducts03.cache_R07p07 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R07p08

private theorem check_R07p09_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 0 j%2 := by decide +kernel

private theorem check_R07p09_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 1 j%2 := by decide +kernel

private theorem check_R07p09_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 2 j%2 := by decide +kernel

private theorem check_R07p09_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 3 j%2 := by decide +kernel

private theorem check_R07p09_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 4 j%2 := by decide +kernel

private theorem check_R07p09_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 5 j%2 := by decide +kernel

private theorem check_R07p09_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 6 j%2 := by decide +kernel

private theorem check_R07p09_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 7 j%2 := by decide +kernel

private theorem check_R07p09_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 8 j%2 := by decide +kernel

private theorem check_R07p09_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 9 j%2 := by decide +kernel

private theorem check_R07p09_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 10 j%2 := by decide +kernel

private theorem check_R07p09_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 11 j%2 := by decide +kernel

private theorem check_R07p09_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 12 j%2 := by decide +kernel

private theorem check_R07p09_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 13 j%2 := by decide +kernel

private theorem check_R07p09_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 14 j%2 := by decide +kernel

private theorem check_R07p09_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 15 j%2 := by decide +kernel

private theorem check_R07p09_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 16 j%2 := by decide +kernel

private theorem check_R07p09_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 17 j%2 := by decide +kernel

private theorem check_R07p09_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 18 j%2 := by decide +kernel

private theorem check_R07p09_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 19 j%2 := by decide +kernel

private theorem check_R07p09_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 20 j%2 := by decide +kernel

private theorem check_R07p09_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit 21 j%2 := by decide +kernel

theorem checks_R07p09 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p08_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07p09_00 j
  · exact check_R07p09_01 j
  · exact check_R07p09_02 j
  · exact check_R07p09_03 j
  · exact check_R07p09_04 j
  · exact check_R07p09_05 j
  · exact check_R07p09_06 j
  · exact check_R07p09_07 j
  · exact check_R07p09_08 j
  · exact check_R07p09_09 j
  · exact check_R07p09_10 j
  · exact check_R07p09_11 j
  · exact check_R07p09_12 j
  · exact check_R07p09_13 j
  · exact check_R07p09_14 j
  · exact check_R07p09_15 j
  · exact check_R07p09_16 j
  · exact check_R07p09_17 j
  · exact check_R07p09_18 j
  · exact check_R07p09_19 j
  · exact check_R07p09_20 j
  · exact check_R07p09_21 j

def matrix_R07p09 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts03.matrix_R07p08)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B2)

theorem cache_R07p09 : matrix_R07p09=CFSGCoTwoNativeTwentyTwoCaches06.R07p09_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches06.R07p08_data CFSGCoTwoNativeTwentyTwoBaseCaches.B2_data CFSGCoTwoNativeTwentyTwoCaches06.R07p09_data
    CFSGCoTwoNativeTwentyTwoProducts03.cache_R07p08 CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B2
    (by decide : 22*(2-1)^2<32) checks_R07p09

private theorem check_R07p10_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 0 j%2 := by decide +kernel

private theorem check_R07p10_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 1 j%2 := by decide +kernel

private theorem check_R07p10_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 2 j%2 := by decide +kernel

private theorem check_R07p10_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 3 j%2 := by decide +kernel

private theorem check_R07p10_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 4 j%2 := by decide +kernel

private theorem check_R07p10_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 5 j%2 := by decide +kernel

private theorem check_R07p10_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 6 j%2 := by decide +kernel

private theorem check_R07p10_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 7 j%2 := by decide +kernel

private theorem check_R07p10_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 8 j%2 := by decide +kernel

private theorem check_R07p10_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 9 j%2 := by decide +kernel

private theorem check_R07p10_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 10 j%2 := by decide +kernel

private theorem check_R07p10_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 11 j%2 := by decide +kernel

private theorem check_R07p10_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 12 j%2 := by decide +kernel

private theorem check_R07p10_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 13 j%2 := by decide +kernel

private theorem check_R07p10_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 14 j%2 := by decide +kernel

private theorem check_R07p10_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 15 j%2 := by decide +kernel

private theorem check_R07p10_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 16 j%2 := by decide +kernel

private theorem check_R07p10_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 17 j%2 := by decide +kernel

private theorem check_R07p10_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 18 j%2 := by decide +kernel

private theorem check_R07p10_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 19 j%2 := by decide +kernel

private theorem check_R07p10_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 20 j%2 := by decide +kernel

private theorem check_R07p10_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit 21 j%2 := by decide +kernel

theorem checks_R07p10 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p09_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07p10_00 j
  · exact check_R07p10_01 j
  · exact check_R07p10_02 j
  · exact check_R07p10_03 j
  · exact check_R07p10_04 j
  · exact check_R07p10_05 j
  · exact check_R07p10_06 j
  · exact check_R07p10_07 j
  · exact check_R07p10_08 j
  · exact check_R07p10_09 j
  · exact check_R07p10_10 j
  · exact check_R07p10_11 j
  · exact check_R07p10_12 j
  · exact check_R07p10_13 j
  · exact check_R07p10_14 j
  · exact check_R07p10_15 j
  · exact check_R07p10_16 j
  · exact check_R07p10_17 j
  · exact check_R07p10_18 j
  · exact check_R07p10_19 j
  · exact check_R07p10_20 j
  · exact check_R07p10_21 j

def matrix_R07p10 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts03.matrix_R07p09)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R07p10 : matrix_R07p10=CFSGCoTwoNativeTwentyTwoCaches06.R07p10_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches06.R07p09_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches06.R07p10_data
    CFSGCoTwoNativeTwentyTwoProducts03.cache_R07p09 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R07p10

private theorem check_R07p11_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 0 j%2 := by decide +kernel

private theorem check_R07p11_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 1 j%2 := by decide +kernel

private theorem check_R07p11_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 2 j%2 := by decide +kernel

private theorem check_R07p11_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 3 j%2 := by decide +kernel

private theorem check_R07p11_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 4 j%2 := by decide +kernel

private theorem check_R07p11_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 5 j%2 := by decide +kernel

private theorem check_R07p11_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 6 j%2 := by decide +kernel

private theorem check_R07p11_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 7 j%2 := by decide +kernel

private theorem check_R07p11_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 8 j%2 := by decide +kernel

private theorem check_R07p11_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 9 j%2 := by decide +kernel

private theorem check_R07p11_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 10 j%2 := by decide +kernel

private theorem check_R07p11_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 11 j%2 := by decide +kernel

private theorem check_R07p11_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 12 j%2 := by decide +kernel

private theorem check_R07p11_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 13 j%2 := by decide +kernel

private theorem check_R07p11_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 14 j%2 := by decide +kernel

private theorem check_R07p11_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 15 j%2 := by decide +kernel

private theorem check_R07p11_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 16 j%2 := by decide +kernel

private theorem check_R07p11_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 17 j%2 := by decide +kernel

private theorem check_R07p11_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 18 j%2 := by decide +kernel

private theorem check_R07p11_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 19 j%2 := by decide +kernel

private theorem check_R07p11_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 20 j%2 := by decide +kernel

private theorem check_R07p11_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit 21 j%2 := by decide +kernel

theorem checks_R07p11 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p10_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07p11_00 j
  · exact check_R07p11_01 j
  · exact check_R07p11_02 j
  · exact check_R07p11_03 j
  · exact check_R07p11_04 j
  · exact check_R07p11_05 j
  · exact check_R07p11_06 j
  · exact check_R07p11_07 j
  · exact check_R07p11_08 j
  · exact check_R07p11_09 j
  · exact check_R07p11_10 j
  · exact check_R07p11_11 j
  · exact check_R07p11_12 j
  · exact check_R07p11_13 j
  · exact check_R07p11_14 j
  · exact check_R07p11_15 j
  · exact check_R07p11_16 j
  · exact check_R07p11_17 j
  · exact check_R07p11_18 j
  · exact check_R07p11_19 j
  · exact check_R07p11_20 j
  · exact check_R07p11_21 j

def matrix_R07p11 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts03.matrix_R07p10)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_R07p11 : matrix_R07p11=CFSGCoTwoNativeTwentyTwoCaches06.R07p11_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches06.R07p10_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches06.R07p11_data
    CFSGCoTwoNativeTwentyTwoProducts03.cache_R07p10 CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_R07p11

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts03

end

end

section

/-! Fixed Co2 positive products; every whole matrix entry checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts04
open MatrixKroneckerProductReflection

private theorem check_R07e02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 0 j%2 := by decide +kernel

private theorem check_R07e02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 1 j%2 := by decide +kernel

private theorem check_R07e02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 2 j%2 := by decide +kernel

private theorem check_R07e02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 3 j%2 := by decide +kernel

private theorem check_R07e02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 4 j%2 := by decide +kernel

private theorem check_R07e02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 5 j%2 := by decide +kernel

private theorem check_R07e02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 6 j%2 := by decide +kernel

private theorem check_R07e02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 7 j%2 := by decide +kernel

private theorem check_R07e02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 8 j%2 := by decide +kernel

private theorem check_R07e02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 9 j%2 := by decide +kernel

private theorem check_R07e02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 10 j%2 := by decide +kernel

private theorem check_R07e02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 11 j%2 := by decide +kernel

private theorem check_R07e02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 12 j%2 := by decide +kernel

private theorem check_R07e02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 13 j%2 := by decide +kernel

private theorem check_R07e02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 14 j%2 := by decide +kernel

private theorem check_R07e02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 15 j%2 := by decide +kernel

private theorem check_R07e02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 16 j%2 := by decide +kernel

private theorem check_R07e02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 17 j%2 := by decide +kernel

private theorem check_R07e02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 18 j%2 := by decide +kernel

private theorem check_R07e02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 19 j%2 := by decide +kernel

private theorem check_R07e02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 20 j%2 := by decide +kernel

private theorem check_R07e02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 21 j%2 := by decide +kernel

theorem checks_R07e02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches06.R07p11_rowCode i*CFSGCoTwoNativeTwentyTwoCaches06.R07p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R07e02_00 j
  · exact check_R07e02_01 j
  · exact check_R07e02_02 j
  · exact check_R07e02_03 j
  · exact check_R07e02_04 j
  · exact check_R07e02_05 j
  · exact check_R07e02_06 j
  · exact check_R07e02_07 j
  · exact check_R07e02_08 j
  · exact check_R07e02_09 j
  · exact check_R07e02_10 j
  · exact check_R07e02_11 j
  · exact check_R07e02_12 j
  · exact check_R07e02_13 j
  · exact check_R07e02_14 j
  · exact check_R07e02_15 j
  · exact check_R07e02_16 j
  · exact check_R07e02_17 j
  · exact check_R07e02_18 j
  · exact check_R07e02_19 j
  · exact check_R07e02_20 j
  · exact check_R07e02_21 j

def matrix_R07e02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts03.matrix_R07p11)*(CFSGCoTwoNativeTwentyTwoProducts03.matrix_R07p11)

theorem cache_R07e02 : matrix_R07e02=CFSGCoTwoNativeTwentyTwoBaseCaches.I_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches06.R07p11_data CFSGCoTwoNativeTwentyTwoCaches06.R07p11_data CFSGCoTwoNativeTwentyTwoBaseCaches.I_data
    CFSGCoTwoNativeTwentyTwoProducts03.cache_R07p11 CFSGCoTwoNativeTwentyTwoProducts03.cache_R07p11
    (by decide : 22*(2-1)^2<32) checks_R07e02

private theorem check_R08p02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 0 j%2 := by decide +kernel

private theorem check_R08p02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 1 j%2 := by decide +kernel

private theorem check_R08p02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 2 j%2 := by decide +kernel

private theorem check_R08p02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 3 j%2 := by decide +kernel

private theorem check_R08p02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 4 j%2 := by decide +kernel

private theorem check_R08p02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 5 j%2 := by decide +kernel

private theorem check_R08p02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 6 j%2 := by decide +kernel

private theorem check_R08p02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 7 j%2 := by decide +kernel

private theorem check_R08p02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 8 j%2 := by decide +kernel

private theorem check_R08p02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 9 j%2 := by decide +kernel

private theorem check_R08p02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 10 j%2 := by decide +kernel

private theorem check_R08p02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 11 j%2 := by decide +kernel

private theorem check_R08p02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 12 j%2 := by decide +kernel

private theorem check_R08p02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 13 j%2 := by decide +kernel

private theorem check_R08p02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 14 j%2 := by decide +kernel

private theorem check_R08p02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 15 j%2 := by decide +kernel

private theorem check_R08p02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 16 j%2 := by decide +kernel

private theorem check_R08p02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 17 j%2 := by decide +kernel

private theorem check_R08p02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 18 j%2 := by decide +kernel

private theorem check_R08p02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 19 j%2 := by decide +kernel

private theorem check_R08p02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 20 j%2 := by decide +kernel

private theorem check_R08p02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit 21 j%2 := by decide +kernel

theorem checks_R08p02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches00.R03p01_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R08p02_00 j
  · exact check_R08p02_01 j
  · exact check_R08p02_02 j
  · exact check_R08p02_03 j
  · exact check_R08p02_04 j
  · exact check_R08p02_05 j
  · exact check_R08p02_06 j
  · exact check_R08p02_07 j
  · exact check_R08p02_08 j
  · exact check_R08p02_09 j
  · exact check_R08p02_10 j
  · exact check_R08p02_11 j
  · exact check_R08p02_12 j
  · exact check_R08p02_13 j
  · exact check_R08p02_14 j
  · exact check_R08p02_15 j
  · exact check_R08p02_16 j
  · exact check_R08p02_17 j
  · exact check_R08p02_18 j
  · exact check_R08p02_19 j
  · exact check_R08p02_20 j
  · exact check_R08p02_21 j

def matrix_R08p02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts00.matrix_R03p01)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R08p02 : matrix_R08p02=CFSGCoTwoNativeTwentyTwoCaches07.R08p02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches00.R03p01_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches07.R08p02_data
    CFSGCoTwoNativeTwentyTwoProducts00.cache_R03p01 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R08p02

private theorem check_R08p03_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 0 j%2 := by decide +kernel

private theorem check_R08p03_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 1 j%2 := by decide +kernel

private theorem check_R08p03_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 2 j%2 := by decide +kernel

private theorem check_R08p03_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 3 j%2 := by decide +kernel

private theorem check_R08p03_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 4 j%2 := by decide +kernel

private theorem check_R08p03_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 5 j%2 := by decide +kernel

private theorem check_R08p03_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 6 j%2 := by decide +kernel

private theorem check_R08p03_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 7 j%2 := by decide +kernel

private theorem check_R08p03_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 8 j%2 := by decide +kernel

private theorem check_R08p03_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 9 j%2 := by decide +kernel

private theorem check_R08p03_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 10 j%2 := by decide +kernel

private theorem check_R08p03_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 11 j%2 := by decide +kernel

private theorem check_R08p03_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 12 j%2 := by decide +kernel

private theorem check_R08p03_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 13 j%2 := by decide +kernel

private theorem check_R08p03_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 14 j%2 := by decide +kernel

private theorem check_R08p03_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 15 j%2 := by decide +kernel

private theorem check_R08p03_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 16 j%2 := by decide +kernel

private theorem check_R08p03_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 17 j%2 := by decide +kernel

private theorem check_R08p03_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 18 j%2 := by decide +kernel

private theorem check_R08p03_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 19 j%2 := by decide +kernel

private theorem check_R08p03_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 20 j%2 := by decide +kernel

private theorem check_R08p03_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit 21 j%2 := by decide +kernel

theorem checks_R08p03 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p02_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R08p03_00 j
  · exact check_R08p03_01 j
  · exact check_R08p03_02 j
  · exact check_R08p03_03 j
  · exact check_R08p03_04 j
  · exact check_R08p03_05 j
  · exact check_R08p03_06 j
  · exact check_R08p03_07 j
  · exact check_R08p03_08 j
  · exact check_R08p03_09 j
  · exact check_R08p03_10 j
  · exact check_R08p03_11 j
  · exact check_R08p03_12 j
  · exact check_R08p03_13 j
  · exact check_R08p03_14 j
  · exact check_R08p03_15 j
  · exact check_R08p03_16 j
  · exact check_R08p03_17 j
  · exact check_R08p03_18 j
  · exact check_R08p03_19 j
  · exact check_R08p03_20 j
  · exact check_R08p03_21 j

def matrix_R08p03 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08p02)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B4)

theorem cache_R08p03 : matrix_R08p03=CFSGCoTwoNativeTwentyTwoCaches07.R08p03_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches07.R08p02_data CFSGCoTwoNativeTwentyTwoBaseCaches.B4_data CFSGCoTwoNativeTwentyTwoCaches07.R08p03_data
    CFSGCoTwoNativeTwentyTwoProducts04.cache_R08p02 CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B4
    (by decide : 22*(2-1)^2<32) checks_R08p03

private theorem check_R08p04_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 0 j%2 := by decide +kernel

private theorem check_R08p04_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 1 j%2 := by decide +kernel

private theorem check_R08p04_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 2 j%2 := by decide +kernel

private theorem check_R08p04_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 3 j%2 := by decide +kernel

private theorem check_R08p04_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 4 j%2 := by decide +kernel

private theorem check_R08p04_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 5 j%2 := by decide +kernel

private theorem check_R08p04_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 6 j%2 := by decide +kernel

private theorem check_R08p04_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 7 j%2 := by decide +kernel

private theorem check_R08p04_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 8 j%2 := by decide +kernel

private theorem check_R08p04_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 9 j%2 := by decide +kernel

private theorem check_R08p04_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 10 j%2 := by decide +kernel

private theorem check_R08p04_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 11 j%2 := by decide +kernel

private theorem check_R08p04_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 12 j%2 := by decide +kernel

private theorem check_R08p04_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 13 j%2 := by decide +kernel

private theorem check_R08p04_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 14 j%2 := by decide +kernel

private theorem check_R08p04_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 15 j%2 := by decide +kernel

private theorem check_R08p04_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 16 j%2 := by decide +kernel

private theorem check_R08p04_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 17 j%2 := by decide +kernel

private theorem check_R08p04_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 18 j%2 := by decide +kernel

private theorem check_R08p04_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 19 j%2 := by decide +kernel

private theorem check_R08p04_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 20 j%2 := by decide +kernel

private theorem check_R08p04_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit 21 j%2 := by decide +kernel

theorem checks_R08p04 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p03_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R08p04_00 j
  · exact check_R08p04_01 j
  · exact check_R08p04_02 j
  · exact check_R08p04_03 j
  · exact check_R08p04_04 j
  · exact check_R08p04_05 j
  · exact check_R08p04_06 j
  · exact check_R08p04_07 j
  · exact check_R08p04_08 j
  · exact check_R08p04_09 j
  · exact check_R08p04_10 j
  · exact check_R08p04_11 j
  · exact check_R08p04_12 j
  · exact check_R08p04_13 j
  · exact check_R08p04_14 j
  · exact check_R08p04_15 j
  · exact check_R08p04_16 j
  · exact check_R08p04_17 j
  · exact check_R08p04_18 j
  · exact check_R08p04_19 j
  · exact check_R08p04_20 j
  · exact check_R08p04_21 j

def matrix_R08p04 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08p03)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R08p04 : matrix_R08p04=CFSGCoTwoNativeTwentyTwoCaches07.R08p04_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches07.R08p03_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches07.R08p04_data
    CFSGCoTwoNativeTwentyTwoProducts04.cache_R08p03 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R08p04

private theorem check_R08p05_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 0 j%2 := by decide +kernel

private theorem check_R08p05_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 1 j%2 := by decide +kernel

private theorem check_R08p05_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 2 j%2 := by decide +kernel

private theorem check_R08p05_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 3 j%2 := by decide +kernel

private theorem check_R08p05_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 4 j%2 := by decide +kernel

private theorem check_R08p05_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 5 j%2 := by decide +kernel

private theorem check_R08p05_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 6 j%2 := by decide +kernel

private theorem check_R08p05_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 7 j%2 := by decide +kernel

private theorem check_R08p05_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 8 j%2 := by decide +kernel

private theorem check_R08p05_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 9 j%2 := by decide +kernel

private theorem check_R08p05_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 10 j%2 := by decide +kernel

private theorem check_R08p05_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 11 j%2 := by decide +kernel

private theorem check_R08p05_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 12 j%2 := by decide +kernel

private theorem check_R08p05_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 13 j%2 := by decide +kernel

private theorem check_R08p05_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 14 j%2 := by decide +kernel

private theorem check_R08p05_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 15 j%2 := by decide +kernel

private theorem check_R08p05_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 16 j%2 := by decide +kernel

private theorem check_R08p05_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 17 j%2 := by decide +kernel

private theorem check_R08p05_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 18 j%2 := by decide +kernel

private theorem check_R08p05_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 19 j%2 := by decide +kernel

private theorem check_R08p05_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 20 j%2 := by decide +kernel

private theorem check_R08p05_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit 21 j%2 := by decide +kernel

theorem checks_R08p05 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R08p05_00 j
  · exact check_R08p05_01 j
  · exact check_R08p05_02 j
  · exact check_R08p05_03 j
  · exact check_R08p05_04 j
  · exact check_R08p05_05 j
  · exact check_R08p05_06 j
  · exact check_R08p05_07 j
  · exact check_R08p05_08 j
  · exact check_R08p05_09 j
  · exact check_R08p05_10 j
  · exact check_R08p05_11 j
  · exact check_R08p05_12 j
  · exact check_R08p05_13 j
  · exact check_R08p05_14 j
  · exact check_R08p05_15 j
  · exact check_R08p05_16 j
  · exact check_R08p05_17 j
  · exact check_R08p05_18 j
  · exact check_R08p05_19 j
  · exact check_R08p05_20 j
  · exact check_R08p05_21 j

def matrix_R08p05 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08p04)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_R08p05 : matrix_R08p05=CFSGCoTwoNativeTwentyTwoCaches07.R08p05_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches07.R08p04_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches07.R08p05_data
    CFSGCoTwoNativeTwentyTwoProducts04.cache_R08p04 CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_R08p05

private theorem check_R08p06_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 0 j%2 := by decide +kernel

private theorem check_R08p06_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 1 j%2 := by decide +kernel

private theorem check_R08p06_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 2 j%2 := by decide +kernel

private theorem check_R08p06_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 3 j%2 := by decide +kernel

private theorem check_R08p06_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 4 j%2 := by decide +kernel

private theorem check_R08p06_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 5 j%2 := by decide +kernel

private theorem check_R08p06_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 6 j%2 := by decide +kernel

private theorem check_R08p06_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 7 j%2 := by decide +kernel

private theorem check_R08p06_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 8 j%2 := by decide +kernel

private theorem check_R08p06_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 9 j%2 := by decide +kernel

private theorem check_R08p06_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 10 j%2 := by decide +kernel

private theorem check_R08p06_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 11 j%2 := by decide +kernel

private theorem check_R08p06_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 12 j%2 := by decide +kernel

private theorem check_R08p06_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 13 j%2 := by decide +kernel

private theorem check_R08p06_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 14 j%2 := by decide +kernel

private theorem check_R08p06_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 15 j%2 := by decide +kernel

private theorem check_R08p06_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 16 j%2 := by decide +kernel

private theorem check_R08p06_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 17 j%2 := by decide +kernel

private theorem check_R08p06_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 18 j%2 := by decide +kernel

private theorem check_R08p06_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 19 j%2 := by decide +kernel

private theorem check_R08p06_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 20 j%2 := by decide +kernel

private theorem check_R08p06_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit 21 j%2 := by decide +kernel

theorem checks_R08p06 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p05_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R08p06_00 j
  · exact check_R08p06_01 j
  · exact check_R08p06_02 j
  · exact check_R08p06_03 j
  · exact check_R08p06_04 j
  · exact check_R08p06_05 j
  · exact check_R08p06_06 j
  · exact check_R08p06_07 j
  · exact check_R08p06_08 j
  · exact check_R08p06_09 j
  · exact check_R08p06_10 j
  · exact check_R08p06_11 j
  · exact check_R08p06_12 j
  · exact check_R08p06_13 j
  · exact check_R08p06_14 j
  · exact check_R08p06_15 j
  · exact check_R08p06_16 j
  · exact check_R08p06_17 j
  · exact check_R08p06_18 j
  · exact check_R08p06_19 j
  · exact check_R08p06_20 j
  · exact check_R08p06_21 j

def matrix_R08p06 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08p05)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R08p06 : matrix_R08p06=CFSGCoTwoNativeTwentyTwoCaches08.R08p06_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches07.R08p05_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches08.R08p06_data
    CFSGCoTwoNativeTwentyTwoProducts04.cache_R08p05 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R08p06

private theorem check_R08p07_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 0 j%2 := by decide +kernel

private theorem check_R08p07_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 1 j%2 := by decide +kernel

private theorem check_R08p07_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 2 j%2 := by decide +kernel

private theorem check_R08p07_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 3 j%2 := by decide +kernel

private theorem check_R08p07_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 4 j%2 := by decide +kernel

private theorem check_R08p07_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 5 j%2 := by decide +kernel

private theorem check_R08p07_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 6 j%2 := by decide +kernel

private theorem check_R08p07_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 7 j%2 := by decide +kernel

private theorem check_R08p07_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 8 j%2 := by decide +kernel

private theorem check_R08p07_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 9 j%2 := by decide +kernel

private theorem check_R08p07_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 10 j%2 := by decide +kernel

private theorem check_R08p07_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 11 j%2 := by decide +kernel

private theorem check_R08p07_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 12 j%2 := by decide +kernel

private theorem check_R08p07_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 13 j%2 := by decide +kernel

private theorem check_R08p07_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 14 j%2 := by decide +kernel

private theorem check_R08p07_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 15 j%2 := by decide +kernel

private theorem check_R08p07_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 16 j%2 := by decide +kernel

private theorem check_R08p07_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 17 j%2 := by decide +kernel

private theorem check_R08p07_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 18 j%2 := by decide +kernel

private theorem check_R08p07_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 19 j%2 := by decide +kernel

private theorem check_R08p07_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 20 j%2 := by decide +kernel

private theorem check_R08p07_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit 21 j%2 := by decide +kernel

theorem checks_R08p07 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p06_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R08p07_00 j
  · exact check_R08p07_01 j
  · exact check_R08p07_02 j
  · exact check_R08p07_03 j
  · exact check_R08p07_04 j
  · exact check_R08p07_05 j
  · exact check_R08p07_06 j
  · exact check_R08p07_07 j
  · exact check_R08p07_08 j
  · exact check_R08p07_09 j
  · exact check_R08p07_10 j
  · exact check_R08p07_11 j
  · exact check_R08p07_12 j
  · exact check_R08p07_13 j
  · exact check_R08p07_14 j
  · exact check_R08p07_15 j
  · exact check_R08p07_16 j
  · exact check_R08p07_17 j
  · exact check_R08p07_18 j
  · exact check_R08p07_19 j
  · exact check_R08p07_20 j
  · exact check_R08p07_21 j

def matrix_R08p07 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08p06)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_B3)

theorem cache_R08p07 : matrix_R08p07=CFSGCoTwoNativeTwentyTwoCaches08.R08p07_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches08.R08p06_data CFSGCoTwoNativeTwentyTwoCaches00.B3_data CFSGCoTwoNativeTwentyTwoCaches08.R08p07_data
    CFSGCoTwoNativeTwentyTwoProducts04.cache_R08p06 CFSGCoTwoNativeTwentyTwoProducts00.cache_B3
    (by decide : 22*(2-1)^2<32) checks_R08p07

private theorem check_R08e02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 0 j%2 := by decide +kernel

private theorem check_R08e02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 1 j%2 := by decide +kernel

private theorem check_R08e02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 2 j%2 := by decide +kernel

private theorem check_R08e02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 3 j%2 := by decide +kernel

private theorem check_R08e02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 4 j%2 := by decide +kernel

private theorem check_R08e02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 5 j%2 := by decide +kernel

private theorem check_R08e02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 6 j%2 := by decide +kernel

private theorem check_R08e02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 7 j%2 := by decide +kernel

private theorem check_R08e02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 8 j%2 := by decide +kernel

private theorem check_R08e02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 9 j%2 := by decide +kernel

private theorem check_R08e02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 10 j%2 := by decide +kernel

private theorem check_R08e02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 11 j%2 := by decide +kernel

private theorem check_R08e02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 12 j%2 := by decide +kernel

private theorem check_R08e02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 13 j%2 := by decide +kernel

private theorem check_R08e02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 14 j%2 := by decide +kernel

private theorem check_R08e02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 15 j%2 := by decide +kernel

private theorem check_R08e02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 16 j%2 := by decide +kernel

private theorem check_R08e02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 17 j%2 := by decide +kernel

private theorem check_R08e02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 18 j%2 := by decide +kernel

private theorem check_R08e02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 19 j%2 := by decide +kernel

private theorem check_R08e02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 20 j%2 := by decide +kernel

private theorem check_R08e02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit 21 j%2 := by decide +kernel

theorem checks_R08e02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08p07_rowCode i*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R08e02_00 j
  · exact check_R08e02_01 j
  · exact check_R08e02_02 j
  · exact check_R08e02_03 j
  · exact check_R08e02_04 j
  · exact check_R08e02_05 j
  · exact check_R08e02_06 j
  · exact check_R08e02_07 j
  · exact check_R08e02_08 j
  · exact check_R08e02_09 j
  · exact check_R08e02_10 j
  · exact check_R08e02_11 j
  · exact check_R08e02_12 j
  · exact check_R08e02_13 j
  · exact check_R08e02_14 j
  · exact check_R08e02_15 j
  · exact check_R08e02_16 j
  · exact check_R08e02_17 j
  · exact check_R08e02_18 j
  · exact check_R08e02_19 j
  · exact check_R08e02_20 j
  · exact check_R08e02_21 j

def matrix_R08e02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08p07)*(CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08p07)

theorem cache_R08e02 : matrix_R08e02=CFSGCoTwoNativeTwentyTwoCaches08.R08e02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches08.R08p07_data CFSGCoTwoNativeTwentyTwoCaches08.R08p07_data CFSGCoTwoNativeTwentyTwoCaches08.R08e02_data
    CFSGCoTwoNativeTwentyTwoProducts04.cache_R08p07 CFSGCoTwoNativeTwentyTwoProducts04.cache_R08p07
    (by decide : 22*(2-1)^2<32) checks_R08e02

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts04

end

end

section

/-! Fixed Co2 positive products; every whole matrix entry checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts05
open MatrixKroneckerProductReflection

private theorem check_R08e03_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 0 j%2 := by decide +kernel

private theorem check_R08e03_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 1 j%2 := by decide +kernel

private theorem check_R08e03_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 2 j%2 := by decide +kernel

private theorem check_R08e03_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 3 j%2 := by decide +kernel

private theorem check_R08e03_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 4 j%2 := by decide +kernel

private theorem check_R08e03_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 5 j%2 := by decide +kernel

private theorem check_R08e03_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 6 j%2 := by decide +kernel

private theorem check_R08e03_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 7 j%2 := by decide +kernel

private theorem check_R08e03_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 8 j%2 := by decide +kernel

private theorem check_R08e03_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 9 j%2 := by decide +kernel

private theorem check_R08e03_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 10 j%2 := by decide +kernel

private theorem check_R08e03_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 11 j%2 := by decide +kernel

private theorem check_R08e03_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 12 j%2 := by decide +kernel

private theorem check_R08e03_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 13 j%2 := by decide +kernel

private theorem check_R08e03_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 14 j%2 := by decide +kernel

private theorem check_R08e03_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 15 j%2 := by decide +kernel

private theorem check_R08e03_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 16 j%2 := by decide +kernel

private theorem check_R08e03_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 17 j%2 := by decide +kernel

private theorem check_R08e03_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 18 j%2 := by decide +kernel

private theorem check_R08e03_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 19 j%2 := by decide +kernel

private theorem check_R08e03_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 20 j%2 := by decide +kernel

private theorem check_R08e03_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 21 j%2 := by decide +kernel

theorem checks_R08e03 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R08e02_rowCode i*CFSGCoTwoNativeTwentyTwoCaches08.R08p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R08e03_00 j
  · exact check_R08e03_01 j
  · exact check_R08e03_02 j
  · exact check_R08e03_03 j
  · exact check_R08e03_04 j
  · exact check_R08e03_05 j
  · exact check_R08e03_06 j
  · exact check_R08e03_07 j
  · exact check_R08e03_08 j
  · exact check_R08e03_09 j
  · exact check_R08e03_10 j
  · exact check_R08e03_11 j
  · exact check_R08e03_12 j
  · exact check_R08e03_13 j
  · exact check_R08e03_14 j
  · exact check_R08e03_15 j
  · exact check_R08e03_16 j
  · exact check_R08e03_17 j
  · exact check_R08e03_18 j
  · exact check_R08e03_19 j
  · exact check_R08e03_20 j
  · exact check_R08e03_21 j

def matrix_R08e03 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08e02)*(CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08p07)

theorem cache_R08e03 : matrix_R08e03=CFSGCoTwoNativeTwentyTwoBaseCaches.I_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches08.R08e02_data CFSGCoTwoNativeTwentyTwoCaches08.R08p07_data CFSGCoTwoNativeTwentyTwoBaseCaches.I_data
    CFSGCoTwoNativeTwentyTwoProducts04.cache_R08e02 CFSGCoTwoNativeTwentyTwoProducts04.cache_R08p07
    (by decide : 22*(2-1)^2<32) checks_R08e03

private theorem check_R09p05_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 0 j%2 := by decide +kernel

private theorem check_R09p05_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 1 j%2 := by decide +kernel

private theorem check_R09p05_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 2 j%2 := by decide +kernel

private theorem check_R09p05_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 3 j%2 := by decide +kernel

private theorem check_R09p05_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 4 j%2 := by decide +kernel

private theorem check_R09p05_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 5 j%2 := by decide +kernel

private theorem check_R09p05_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 6 j%2 := by decide +kernel

private theorem check_R09p05_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 7 j%2 := by decide +kernel

private theorem check_R09p05_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 8 j%2 := by decide +kernel

private theorem check_R09p05_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 9 j%2 := by decide +kernel

private theorem check_R09p05_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 10 j%2 := by decide +kernel

private theorem check_R09p05_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 11 j%2 := by decide +kernel

private theorem check_R09p05_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 12 j%2 := by decide +kernel

private theorem check_R09p05_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 13 j%2 := by decide +kernel

private theorem check_R09p05_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 14 j%2 := by decide +kernel

private theorem check_R09p05_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 15 j%2 := by decide +kernel

private theorem check_R09p05_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 16 j%2 := by decide +kernel

private theorem check_R09p05_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 17 j%2 := by decide +kernel

private theorem check_R09p05_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 18 j%2 := by decide +kernel

private theorem check_R09p05_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 19 j%2 := by decide +kernel

private theorem check_R09p05_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 20 j%2 := by decide +kernel

private theorem check_R09p05_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit 21 j%2 := by decide +kernel

theorem checks_R09p05 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches07.R08p04_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R09p05_00 j
  · exact check_R09p05_01 j
  · exact check_R09p05_02 j
  · exact check_R09p05_03 j
  · exact check_R09p05_04 j
  · exact check_R09p05_05 j
  · exact check_R09p05_06 j
  · exact check_R09p05_07 j
  · exact check_R09p05_08 j
  · exact check_R09p05_09 j
  · exact check_R09p05_10 j
  · exact check_R09p05_11 j
  · exact check_R09p05_12 j
  · exact check_R09p05_13 j
  · exact check_R09p05_14 j
  · exact check_R09p05_15 j
  · exact check_R09p05_16 j
  · exact check_R09p05_17 j
  · exact check_R09p05_18 j
  · exact check_R09p05_19 j
  · exact check_R09p05_20 j
  · exact check_R09p05_21 j

def matrix_R09p05 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts04.matrix_R08p04)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B2)

theorem cache_R09p05 : matrix_R09p05=CFSGCoTwoNativeTwentyTwoCaches08.R09p05_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches07.R08p04_data CFSGCoTwoNativeTwentyTwoBaseCaches.B2_data CFSGCoTwoNativeTwentyTwoCaches08.R09p05_data
    CFSGCoTwoNativeTwentyTwoProducts04.cache_R08p04 CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B2
    (by decide : 22*(2-1)^2<32) checks_R09p05

private theorem check_R09p06_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 0 j%2 := by decide +kernel

private theorem check_R09p06_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 1 j%2 := by decide +kernel

private theorem check_R09p06_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 2 j%2 := by decide +kernel

private theorem check_R09p06_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 3 j%2 := by decide +kernel

private theorem check_R09p06_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 4 j%2 := by decide +kernel

private theorem check_R09p06_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 5 j%2 := by decide +kernel

private theorem check_R09p06_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 6 j%2 := by decide +kernel

private theorem check_R09p06_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 7 j%2 := by decide +kernel

private theorem check_R09p06_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 8 j%2 := by decide +kernel

private theorem check_R09p06_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 9 j%2 := by decide +kernel

private theorem check_R09p06_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 10 j%2 := by decide +kernel

private theorem check_R09p06_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 11 j%2 := by decide +kernel

private theorem check_R09p06_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 12 j%2 := by decide +kernel

private theorem check_R09p06_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 13 j%2 := by decide +kernel

private theorem check_R09p06_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 14 j%2 := by decide +kernel

private theorem check_R09p06_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 15 j%2 := by decide +kernel

private theorem check_R09p06_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 16 j%2 := by decide +kernel

private theorem check_R09p06_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 17 j%2 := by decide +kernel

private theorem check_R09p06_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 18 j%2 := by decide +kernel

private theorem check_R09p06_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 19 j%2 := by decide +kernel

private theorem check_R09p06_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 20 j%2 := by decide +kernel

private theorem check_R09p06_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit 21 j%2 := by decide +kernel

theorem checks_R09p06 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches08.R09p05_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R09p06_00 j
  · exact check_R09p06_01 j
  · exact check_R09p06_02 j
  · exact check_R09p06_03 j
  · exact check_R09p06_04 j
  · exact check_R09p06_05 j
  · exact check_R09p06_06 j
  · exact check_R09p06_07 j
  · exact check_R09p06_08 j
  · exact check_R09p06_09 j
  · exact check_R09p06_10 j
  · exact check_R09p06_11 j
  · exact check_R09p06_12 j
  · exact check_R09p06_13 j
  · exact check_R09p06_14 j
  · exact check_R09p06_15 j
  · exact check_R09p06_16 j
  · exact check_R09p06_17 j
  · exact check_R09p06_18 j
  · exact check_R09p06_19 j
  · exact check_R09p06_20 j
  · exact check_R09p06_21 j

def matrix_R09p06 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts05.matrix_R09p05)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R09p06 : matrix_R09p06=CFSGCoTwoNativeTwentyTwoCaches09.R09p06_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches08.R09p05_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches09.R09p06_data
    CFSGCoTwoNativeTwentyTwoProducts05.cache_R09p05 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R09p06

private theorem check_R09p07_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 0 j%2 := by decide +kernel

private theorem check_R09p07_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 1 j%2 := by decide +kernel

private theorem check_R09p07_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 2 j%2 := by decide +kernel

private theorem check_R09p07_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 3 j%2 := by decide +kernel

private theorem check_R09p07_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 4 j%2 := by decide +kernel

private theorem check_R09p07_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 5 j%2 := by decide +kernel

private theorem check_R09p07_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 6 j%2 := by decide +kernel

private theorem check_R09p07_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 7 j%2 := by decide +kernel

private theorem check_R09p07_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 8 j%2 := by decide +kernel

private theorem check_R09p07_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 9 j%2 := by decide +kernel

private theorem check_R09p07_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 10 j%2 := by decide +kernel

private theorem check_R09p07_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 11 j%2 := by decide +kernel

private theorem check_R09p07_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 12 j%2 := by decide +kernel

private theorem check_R09p07_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 13 j%2 := by decide +kernel

private theorem check_R09p07_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 14 j%2 := by decide +kernel

private theorem check_R09p07_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 15 j%2 := by decide +kernel

private theorem check_R09p07_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 16 j%2 := by decide +kernel

private theorem check_R09p07_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 17 j%2 := by decide +kernel

private theorem check_R09p07_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 18 j%2 := by decide +kernel

private theorem check_R09p07_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 19 j%2 := by decide +kernel

private theorem check_R09p07_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 20 j%2 := by decide +kernel

private theorem check_R09p07_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit 21 j%2 := by decide +kernel

theorem checks_R09p07 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p06_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R09p07_00 j
  · exact check_R09p07_01 j
  · exact check_R09p07_02 j
  · exact check_R09p07_03 j
  · exact check_R09p07_04 j
  · exact check_R09p07_05 j
  · exact check_R09p07_06 j
  · exact check_R09p07_07 j
  · exact check_R09p07_08 j
  · exact check_R09p07_09 j
  · exact check_R09p07_10 j
  · exact check_R09p07_11 j
  · exact check_R09p07_12 j
  · exact check_R09p07_13 j
  · exact check_R09p07_14 j
  · exact check_R09p07_15 j
  · exact check_R09p07_16 j
  · exact check_R09p07_17 j
  · exact check_R09p07_18 j
  · exact check_R09p07_19 j
  · exact check_R09p07_20 j
  · exact check_R09p07_21 j

def matrix_R09p07 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts05.matrix_R09p06)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_B3)

theorem cache_R09p07 : matrix_R09p07=CFSGCoTwoNativeTwentyTwoCaches09.R09p07_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches09.R09p06_data CFSGCoTwoNativeTwentyTwoCaches00.B3_data CFSGCoTwoNativeTwentyTwoCaches09.R09p07_data
    CFSGCoTwoNativeTwentyTwoProducts05.cache_R09p06 CFSGCoTwoNativeTwentyTwoProducts00.cache_B3
    (by decide : 22*(2-1)^2<32) checks_R09p07

private theorem check_R09p08_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 0 j%2 := by decide +kernel

private theorem check_R09p08_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 1 j%2 := by decide +kernel

private theorem check_R09p08_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 2 j%2 := by decide +kernel

private theorem check_R09p08_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 3 j%2 := by decide +kernel

private theorem check_R09p08_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 4 j%2 := by decide +kernel

private theorem check_R09p08_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 5 j%2 := by decide +kernel

private theorem check_R09p08_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 6 j%2 := by decide +kernel

private theorem check_R09p08_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 7 j%2 := by decide +kernel

private theorem check_R09p08_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 8 j%2 := by decide +kernel

private theorem check_R09p08_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 9 j%2 := by decide +kernel

private theorem check_R09p08_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 10 j%2 := by decide +kernel

private theorem check_R09p08_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 11 j%2 := by decide +kernel

private theorem check_R09p08_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 12 j%2 := by decide +kernel

private theorem check_R09p08_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 13 j%2 := by decide +kernel

private theorem check_R09p08_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 14 j%2 := by decide +kernel

private theorem check_R09p08_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 15 j%2 := by decide +kernel

private theorem check_R09p08_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 16 j%2 := by decide +kernel

private theorem check_R09p08_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 17 j%2 := by decide +kernel

private theorem check_R09p08_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 18 j%2 := by decide +kernel

private theorem check_R09p08_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 19 j%2 := by decide +kernel

private theorem check_R09p08_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 20 j%2 := by decide +kernel

private theorem check_R09p08_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit 21 j%2 := by decide +kernel

theorem checks_R09p08 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p07_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R09p08_00 j
  · exact check_R09p08_01 j
  · exact check_R09p08_02 j
  · exact check_R09p08_03 j
  · exact check_R09p08_04 j
  · exact check_R09p08_05 j
  · exact check_R09p08_06 j
  · exact check_R09p08_07 j
  · exact check_R09p08_08 j
  · exact check_R09p08_09 j
  · exact check_R09p08_10 j
  · exact check_R09p08_11 j
  · exact check_R09p08_12 j
  · exact check_R09p08_13 j
  · exact check_R09p08_14 j
  · exact check_R09p08_15 j
  · exact check_R09p08_16 j
  · exact check_R09p08_17 j
  · exact check_R09p08_18 j
  · exact check_R09p08_19 j
  · exact check_R09p08_20 j
  · exact check_R09p08_21 j

def matrix_R09p08 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts05.matrix_R09p07)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R09p08 : matrix_R09p08=CFSGCoTwoNativeTwentyTwoCaches09.R09p08_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches09.R09p07_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches09.R09p08_data
    CFSGCoTwoNativeTwentyTwoProducts05.cache_R09p07 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R09p08

private theorem check_R09p09_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 0 j%2 := by decide +kernel

private theorem check_R09p09_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 1 j%2 := by decide +kernel

private theorem check_R09p09_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 2 j%2 := by decide +kernel

private theorem check_R09p09_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 3 j%2 := by decide +kernel

private theorem check_R09p09_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 4 j%2 := by decide +kernel

private theorem check_R09p09_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 5 j%2 := by decide +kernel

private theorem check_R09p09_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 6 j%2 := by decide +kernel

private theorem check_R09p09_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 7 j%2 := by decide +kernel

private theorem check_R09p09_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 8 j%2 := by decide +kernel

private theorem check_R09p09_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 9 j%2 := by decide +kernel

private theorem check_R09p09_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 10 j%2 := by decide +kernel

private theorem check_R09p09_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 11 j%2 := by decide +kernel

private theorem check_R09p09_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 12 j%2 := by decide +kernel

private theorem check_R09p09_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 13 j%2 := by decide +kernel

private theorem check_R09p09_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 14 j%2 := by decide +kernel

private theorem check_R09p09_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 15 j%2 := by decide +kernel

private theorem check_R09p09_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 16 j%2 := by decide +kernel

private theorem check_R09p09_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 17 j%2 := by decide +kernel

private theorem check_R09p09_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 18 j%2 := by decide +kernel

private theorem check_R09p09_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 19 j%2 := by decide +kernel

private theorem check_R09p09_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 20 j%2 := by decide +kernel

private theorem check_R09p09_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit 21 j%2 := by decide +kernel

theorem checks_R09p09 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p08_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R09p09_00 j
  · exact check_R09p09_01 j
  · exact check_R09p09_02 j
  · exact check_R09p09_03 j
  · exact check_R09p09_04 j
  · exact check_R09p09_05 j
  · exact check_R09p09_06 j
  · exact check_R09p09_07 j
  · exact check_R09p09_08 j
  · exact check_R09p09_09 j
  · exact check_R09p09_10 j
  · exact check_R09p09_11 j
  · exact check_R09p09_12 j
  · exact check_R09p09_13 j
  · exact check_R09p09_14 j
  · exact check_R09p09_15 j
  · exact check_R09p09_16 j
  · exact check_R09p09_17 j
  · exact check_R09p09_18 j
  · exact check_R09p09_19 j
  · exact check_R09p09_20 j
  · exact check_R09p09_21 j

def matrix_R09p09 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts05.matrix_R09p08)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_R09p09 : matrix_R09p09=CFSGCoTwoNativeTwentyTwoCaches09.R09p09_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches09.R09p08_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches09.R09p09_data
    CFSGCoTwoNativeTwentyTwoProducts05.cache_R09p08 CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_R09p09

private theorem check_R09p10_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 0 j%2 := by decide +kernel

private theorem check_R09p10_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 1 j%2 := by decide +kernel

private theorem check_R09p10_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 2 j%2 := by decide +kernel

private theorem check_R09p10_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 3 j%2 := by decide +kernel

private theorem check_R09p10_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 4 j%2 := by decide +kernel

private theorem check_R09p10_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 5 j%2 := by decide +kernel

private theorem check_R09p10_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 6 j%2 := by decide +kernel

private theorem check_R09p10_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 7 j%2 := by decide +kernel

private theorem check_R09p10_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 8 j%2 := by decide +kernel

private theorem check_R09p10_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 9 j%2 := by decide +kernel

private theorem check_R09p10_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 10 j%2 := by decide +kernel

private theorem check_R09p10_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 11 j%2 := by decide +kernel

private theorem check_R09p10_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 12 j%2 := by decide +kernel

private theorem check_R09p10_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 13 j%2 := by decide +kernel

private theorem check_R09p10_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 14 j%2 := by decide +kernel

private theorem check_R09p10_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 15 j%2 := by decide +kernel

private theorem check_R09p10_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 16 j%2 := by decide +kernel

private theorem check_R09p10_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 17 j%2 := by decide +kernel

private theorem check_R09p10_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 18 j%2 := by decide +kernel

private theorem check_R09p10_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 19 j%2 := by decide +kernel

private theorem check_R09p10_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 20 j%2 := by decide +kernel

private theorem check_R09p10_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit 21 j%2 := by decide +kernel

theorem checks_R09p10 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches09.R09p09_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R09p10_00 j
  · exact check_R09p10_01 j
  · exact check_R09p10_02 j
  · exact check_R09p10_03 j
  · exact check_R09p10_04 j
  · exact check_R09p10_05 j
  · exact check_R09p10_06 j
  · exact check_R09p10_07 j
  · exact check_R09p10_08 j
  · exact check_R09p10_09 j
  · exact check_R09p10_10 j
  · exact check_R09p10_11 j
  · exact check_R09p10_12 j
  · exact check_R09p10_13 j
  · exact check_R09p10_14 j
  · exact check_R09p10_15 j
  · exact check_R09p10_16 j
  · exact check_R09p10_17 j
  · exact check_R09p10_18 j
  · exact check_R09p10_19 j
  · exact check_R09p10_20 j
  · exact check_R09p10_21 j

def matrix_R09p10 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts05.matrix_R09p09)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R09p10 : matrix_R09p10=CFSGCoTwoNativeTwentyTwoCaches10.R09p10_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches09.R09p09_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches10.R09p10_data
    CFSGCoTwoNativeTwentyTwoProducts05.cache_R09p09 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R09p10

private theorem check_R09p11_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 0 j%2 := by decide +kernel

private theorem check_R09p11_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 1 j%2 := by decide +kernel

private theorem check_R09p11_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 2 j%2 := by decide +kernel

private theorem check_R09p11_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 3 j%2 := by decide +kernel

private theorem check_R09p11_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 4 j%2 := by decide +kernel

private theorem check_R09p11_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 5 j%2 := by decide +kernel

private theorem check_R09p11_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 6 j%2 := by decide +kernel

private theorem check_R09p11_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 7 j%2 := by decide +kernel

private theorem check_R09p11_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 8 j%2 := by decide +kernel

private theorem check_R09p11_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 9 j%2 := by decide +kernel

private theorem check_R09p11_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 10 j%2 := by decide +kernel

private theorem check_R09p11_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 11 j%2 := by decide +kernel

private theorem check_R09p11_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 12 j%2 := by decide +kernel

private theorem check_R09p11_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 13 j%2 := by decide +kernel

private theorem check_R09p11_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 14 j%2 := by decide +kernel

private theorem check_R09p11_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 15 j%2 := by decide +kernel

private theorem check_R09p11_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 16 j%2 := by decide +kernel

private theorem check_R09p11_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 17 j%2 := by decide +kernel

private theorem check_R09p11_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 18 j%2 := by decide +kernel

private theorem check_R09p11_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 19 j%2 := by decide +kernel

private theorem check_R09p11_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 20 j%2 := by decide +kernel

private theorem check_R09p11_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit 21 j%2 := by decide +kernel

theorem checks_R09p11 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p10_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R09p11_00 j
  · exact check_R09p11_01 j
  · exact check_R09p11_02 j
  · exact check_R09p11_03 j
  · exact check_R09p11_04 j
  · exact check_R09p11_05 j
  · exact check_R09p11_06 j
  · exact check_R09p11_07 j
  · exact check_R09p11_08 j
  · exact check_R09p11_09 j
  · exact check_R09p11_10 j
  · exact check_R09p11_11 j
  · exact check_R09p11_12 j
  · exact check_R09p11_13 j
  · exact check_R09p11_14 j
  · exact check_R09p11_15 j
  · exact check_R09p11_16 j
  · exact check_R09p11_17 j
  · exact check_R09p11_18 j
  · exact check_R09p11_19 j
  · exact check_R09p11_20 j
  · exact check_R09p11_21 j

def matrix_R09p11 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts05.matrix_R09p10)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_B3)

theorem cache_R09p11 : matrix_R09p11=CFSGCoTwoNativeTwentyTwoCaches10.R09p11_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches10.R09p10_data CFSGCoTwoNativeTwentyTwoCaches00.B3_data CFSGCoTwoNativeTwentyTwoCaches10.R09p11_data
    CFSGCoTwoNativeTwentyTwoProducts05.cache_R09p10 CFSGCoTwoNativeTwentyTwoProducts00.cache_B3
    (by decide : 22*(2-1)^2<32) checks_R09p11

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts05

end

end

section

/-! Fixed Co2 positive products; every whole matrix entry checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts06
open MatrixKroneckerProductReflection

private theorem check_R09e02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 0 j%2 := by decide +kernel

private theorem check_R09e02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 1 j%2 := by decide +kernel

private theorem check_R09e02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 2 j%2 := by decide +kernel

private theorem check_R09e02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 3 j%2 := by decide +kernel

private theorem check_R09e02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 4 j%2 := by decide +kernel

private theorem check_R09e02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 5 j%2 := by decide +kernel

private theorem check_R09e02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 6 j%2 := by decide +kernel

private theorem check_R09e02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 7 j%2 := by decide +kernel

private theorem check_R09e02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 8 j%2 := by decide +kernel

private theorem check_R09e02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 9 j%2 := by decide +kernel

private theorem check_R09e02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 10 j%2 := by decide +kernel

private theorem check_R09e02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 11 j%2 := by decide +kernel

private theorem check_R09e02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 12 j%2 := by decide +kernel

private theorem check_R09e02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 13 j%2 := by decide +kernel

private theorem check_R09e02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 14 j%2 := by decide +kernel

private theorem check_R09e02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 15 j%2 := by decide +kernel

private theorem check_R09e02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 16 j%2 := by decide +kernel

private theorem check_R09e02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 17 j%2 := by decide +kernel

private theorem check_R09e02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 18 j%2 := by decide +kernel

private theorem check_R09e02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 19 j%2 := by decide +kernel

private theorem check_R09e02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 20 j%2 := by decide +kernel

private theorem check_R09e02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 21 j%2 := by decide +kernel

theorem checks_R09e02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R09p11_rowCode i*CFSGCoTwoNativeTwentyTwoCaches10.R09p11_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R09e02_00 j
  · exact check_R09e02_01 j
  · exact check_R09e02_02 j
  · exact check_R09e02_03 j
  · exact check_R09e02_04 j
  · exact check_R09e02_05 j
  · exact check_R09e02_06 j
  · exact check_R09e02_07 j
  · exact check_R09e02_08 j
  · exact check_R09e02_09 j
  · exact check_R09e02_10 j
  · exact check_R09e02_11 j
  · exact check_R09e02_12 j
  · exact check_R09e02_13 j
  · exact check_R09e02_14 j
  · exact check_R09e02_15 j
  · exact check_R09e02_16 j
  · exact check_R09e02_17 j
  · exact check_R09e02_18 j
  · exact check_R09e02_19 j
  · exact check_R09e02_20 j
  · exact check_R09e02_21 j

def matrix_R09e02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts05.matrix_R09p11)*(CFSGCoTwoNativeTwentyTwoProducts05.matrix_R09p11)

theorem cache_R09e02 : matrix_R09e02=CFSGCoTwoNativeTwentyTwoBaseCaches.I_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches10.R09p11_data CFSGCoTwoNativeTwentyTwoCaches10.R09p11_data CFSGCoTwoNativeTwentyTwoBaseCaches.I_data
    CFSGCoTwoNativeTwentyTwoProducts05.cache_R09p11 CFSGCoTwoNativeTwentyTwoProducts05.cache_R09p11
    (by decide : 22*(2-1)^2<32) checks_R09e02

private theorem check_R10p01_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 0 j%2 := by decide +kernel

private theorem check_R10p01_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 1 j%2 := by decide +kernel

private theorem check_R10p01_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 2 j%2 := by decide +kernel

private theorem check_R10p01_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 3 j%2 := by decide +kernel

private theorem check_R10p01_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 4 j%2 := by decide +kernel

private theorem check_R10p01_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 5 j%2 := by decide +kernel

private theorem check_R10p01_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 6 j%2 := by decide +kernel

private theorem check_R10p01_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 7 j%2 := by decide +kernel

private theorem check_R10p01_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 8 j%2 := by decide +kernel

private theorem check_R10p01_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 9 j%2 := by decide +kernel

private theorem check_R10p01_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 10 j%2 := by decide +kernel

private theorem check_R10p01_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 11 j%2 := by decide +kernel

private theorem check_R10p01_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 12 j%2 := by decide +kernel

private theorem check_R10p01_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 13 j%2 := by decide +kernel

private theorem check_R10p01_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 14 j%2 := by decide +kernel

private theorem check_R10p01_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 15 j%2 := by decide +kernel

private theorem check_R10p01_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 16 j%2 := by decide +kernel

private theorem check_R10p01_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 17 j%2 := by decide +kernel

private theorem check_R10p01_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 18 j%2 := by decide +kernel

private theorem check_R10p01_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 19 j%2 := by decide +kernel

private theorem check_R10p01_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 20 j%2 := by decide +kernel

private theorem check_R10p01_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit 21 j%2 := by decide +kernel

theorem checks_R10p01 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoBaseCaches.A_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10p01_00 j
  · exact check_R10p01_01 j
  · exact check_R10p01_02 j
  · exact check_R10p01_03 j
  · exact check_R10p01_04 j
  · exact check_R10p01_05 j
  · exact check_R10p01_06 j
  · exact check_R10p01_07 j
  · exact check_R10p01_08 j
  · exact check_R10p01_09 j
  · exact check_R10p01_10 j
  · exact check_R10p01_11 j
  · exact check_R10p01_12 j
  · exact check_R10p01_13 j
  · exact check_R10p01_14 j
  · exact check_R10p01_15 j
  · exact check_R10p01_16 j
  · exact check_R10p01_17 j
  · exact check_R10p01_18 j
  · exact check_R10p01_19 j
  · exact check_R10p01_20 j
  · exact check_R10p01_21 j

def matrix_R10p01 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_R10p01 : matrix_R10p01=CFSGCoTwoNativeTwentyTwoCaches10.R10p01_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches10.R10p01_data
    CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_R10p01

private theorem check_R10p02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 0 j%2 := by decide +kernel

private theorem check_R10p02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 1 j%2 := by decide +kernel

private theorem check_R10p02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 2 j%2 := by decide +kernel

private theorem check_R10p02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 3 j%2 := by decide +kernel

private theorem check_R10p02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 4 j%2 := by decide +kernel

private theorem check_R10p02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 5 j%2 := by decide +kernel

private theorem check_R10p02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 6 j%2 := by decide +kernel

private theorem check_R10p02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 7 j%2 := by decide +kernel

private theorem check_R10p02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 8 j%2 := by decide +kernel

private theorem check_R10p02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 9 j%2 := by decide +kernel

private theorem check_R10p02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 10 j%2 := by decide +kernel

private theorem check_R10p02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 11 j%2 := by decide +kernel

private theorem check_R10p02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 12 j%2 := by decide +kernel

private theorem check_R10p02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 13 j%2 := by decide +kernel

private theorem check_R10p02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 14 j%2 := by decide +kernel

private theorem check_R10p02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 15 j%2 := by decide +kernel

private theorem check_R10p02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 16 j%2 := by decide +kernel

private theorem check_R10p02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 17 j%2 := by decide +kernel

private theorem check_R10p02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 18 j%2 := by decide +kernel

private theorem check_R10p02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 19 j%2 := by decide +kernel

private theorem check_R10p02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 20 j%2 := by decide +kernel

private theorem check_R10p02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit 21 j%2 := by decide +kernel

theorem checks_R10p02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p01_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10p02_00 j
  · exact check_R10p02_01 j
  · exact check_R10p02_02 j
  · exact check_R10p02_03 j
  · exact check_R10p02_04 j
  · exact check_R10p02_05 j
  · exact check_R10p02_06 j
  · exact check_R10p02_07 j
  · exact check_R10p02_08 j
  · exact check_R10p02_09 j
  · exact check_R10p02_10 j
  · exact check_R10p02_11 j
  · exact check_R10p02_12 j
  · exact check_R10p02_13 j
  · exact check_R10p02_14 j
  · exact check_R10p02_15 j
  · exact check_R10p02_16 j
  · exact check_R10p02_17 j
  · exact check_R10p02_18 j
  · exact check_R10p02_19 j
  · exact check_R10p02_20 j
  · exact check_R10p02_21 j

def matrix_R10p02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts06.matrix_R10p01)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R10p02 : matrix_R10p02=CFSGCoTwoNativeTwentyTwoCaches10.R10p02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches10.R10p01_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches10.R10p02_data
    CFSGCoTwoNativeTwentyTwoProducts06.cache_R10p01 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R10p02

private theorem check_R10p03_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 0 j%2 := by decide +kernel

private theorem check_R10p03_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 1 j%2 := by decide +kernel

private theorem check_R10p03_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 2 j%2 := by decide +kernel

private theorem check_R10p03_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 3 j%2 := by decide +kernel

private theorem check_R10p03_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 4 j%2 := by decide +kernel

private theorem check_R10p03_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 5 j%2 := by decide +kernel

private theorem check_R10p03_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 6 j%2 := by decide +kernel

private theorem check_R10p03_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 7 j%2 := by decide +kernel

private theorem check_R10p03_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 8 j%2 := by decide +kernel

private theorem check_R10p03_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 9 j%2 := by decide +kernel

private theorem check_R10p03_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 10 j%2 := by decide +kernel

private theorem check_R10p03_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 11 j%2 := by decide +kernel

private theorem check_R10p03_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 12 j%2 := by decide +kernel

private theorem check_R10p03_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 13 j%2 := by decide +kernel

private theorem check_R10p03_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 14 j%2 := by decide +kernel

private theorem check_R10p03_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 15 j%2 := by decide +kernel

private theorem check_R10p03_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 16 j%2 := by decide +kernel

private theorem check_R10p03_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 17 j%2 := by decide +kernel

private theorem check_R10p03_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 18 j%2 := by decide +kernel

private theorem check_R10p03_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 19 j%2 := by decide +kernel

private theorem check_R10p03_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 20 j%2 := by decide +kernel

private theorem check_R10p03_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit 21 j%2 := by decide +kernel

theorem checks_R10p03 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches10.R10p02_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10p03_00 j
  · exact check_R10p03_01 j
  · exact check_R10p03_02 j
  · exact check_R10p03_03 j
  · exact check_R10p03_04 j
  · exact check_R10p03_05 j
  · exact check_R10p03_06 j
  · exact check_R10p03_07 j
  · exact check_R10p03_08 j
  · exact check_R10p03_09 j
  · exact check_R10p03_10 j
  · exact check_R10p03_11 j
  · exact check_R10p03_12 j
  · exact check_R10p03_13 j
  · exact check_R10p03_14 j
  · exact check_R10p03_15 j
  · exact check_R10p03_16 j
  · exact check_R10p03_17 j
  · exact check_R10p03_18 j
  · exact check_R10p03_19 j
  · exact check_R10p03_20 j
  · exact check_R10p03_21 j

def matrix_R10p03 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts06.matrix_R10p02)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B2)

theorem cache_R10p03 : matrix_R10p03=CFSGCoTwoNativeTwentyTwoCaches11.R10p03_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches10.R10p02_data CFSGCoTwoNativeTwentyTwoBaseCaches.B2_data CFSGCoTwoNativeTwentyTwoCaches11.R10p03_data
    CFSGCoTwoNativeTwentyTwoProducts06.cache_R10p02 CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B2
    (by decide : 22*(2-1)^2<32) checks_R10p03

private theorem check_R10p04_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 0 j%2 := by decide +kernel

private theorem check_R10p04_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 1 j%2 := by decide +kernel

private theorem check_R10p04_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 2 j%2 := by decide +kernel

private theorem check_R10p04_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 3 j%2 := by decide +kernel

private theorem check_R10p04_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 4 j%2 := by decide +kernel

private theorem check_R10p04_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 5 j%2 := by decide +kernel

private theorem check_R10p04_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 6 j%2 := by decide +kernel

private theorem check_R10p04_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 7 j%2 := by decide +kernel

private theorem check_R10p04_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 8 j%2 := by decide +kernel

private theorem check_R10p04_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 9 j%2 := by decide +kernel

private theorem check_R10p04_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 10 j%2 := by decide +kernel

private theorem check_R10p04_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 11 j%2 := by decide +kernel

private theorem check_R10p04_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 12 j%2 := by decide +kernel

private theorem check_R10p04_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 13 j%2 := by decide +kernel

private theorem check_R10p04_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 14 j%2 := by decide +kernel

private theorem check_R10p04_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 15 j%2 := by decide +kernel

private theorem check_R10p04_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 16 j%2 := by decide +kernel

private theorem check_R10p04_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 17 j%2 := by decide +kernel

private theorem check_R10p04_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 18 j%2 := by decide +kernel

private theorem check_R10p04_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 19 j%2 := by decide +kernel

private theorem check_R10p04_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 20 j%2 := by decide +kernel

private theorem check_R10p04_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit 21 j%2 := by decide +kernel

theorem checks_R10p04 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p03_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10p04_00 j
  · exact check_R10p04_01 j
  · exact check_R10p04_02 j
  · exact check_R10p04_03 j
  · exact check_R10p04_04 j
  · exact check_R10p04_05 j
  · exact check_R10p04_06 j
  · exact check_R10p04_07 j
  · exact check_R10p04_08 j
  · exact check_R10p04_09 j
  · exact check_R10p04_10 j
  · exact check_R10p04_11 j
  · exact check_R10p04_12 j
  · exact check_R10p04_13 j
  · exact check_R10p04_14 j
  · exact check_R10p04_15 j
  · exact check_R10p04_16 j
  · exact check_R10p04_17 j
  · exact check_R10p04_18 j
  · exact check_R10p04_19 j
  · exact check_R10p04_20 j
  · exact check_R10p04_21 j

def matrix_R10p04 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts06.matrix_R10p03)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R10p04 : matrix_R10p04=CFSGCoTwoNativeTwentyTwoCaches11.R10p04_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches11.R10p03_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches11.R10p04_data
    CFSGCoTwoNativeTwentyTwoProducts06.cache_R10p03 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R10p04

private theorem check_R10p05_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 0 j%2 := by decide +kernel

private theorem check_R10p05_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 1 j%2 := by decide +kernel

private theorem check_R10p05_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 2 j%2 := by decide +kernel

private theorem check_R10p05_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 3 j%2 := by decide +kernel

private theorem check_R10p05_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 4 j%2 := by decide +kernel

private theorem check_R10p05_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 5 j%2 := by decide +kernel

private theorem check_R10p05_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 6 j%2 := by decide +kernel

private theorem check_R10p05_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 7 j%2 := by decide +kernel

private theorem check_R10p05_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 8 j%2 := by decide +kernel

private theorem check_R10p05_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 9 j%2 := by decide +kernel

private theorem check_R10p05_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 10 j%2 := by decide +kernel

private theorem check_R10p05_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 11 j%2 := by decide +kernel

private theorem check_R10p05_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 12 j%2 := by decide +kernel

private theorem check_R10p05_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 13 j%2 := by decide +kernel

private theorem check_R10p05_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 14 j%2 := by decide +kernel

private theorem check_R10p05_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 15 j%2 := by decide +kernel

private theorem check_R10p05_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 16 j%2 := by decide +kernel

private theorem check_R10p05_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 17 j%2 := by decide +kernel

private theorem check_R10p05_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 18 j%2 := by decide +kernel

private theorem check_R10p05_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 19 j%2 := by decide +kernel

private theorem check_R10p05_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 20 j%2 := by decide +kernel

private theorem check_R10p05_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit 21 j%2 := by decide +kernel

theorem checks_R10p05 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p04_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B4_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10p05_00 j
  · exact check_R10p05_01 j
  · exact check_R10p05_02 j
  · exact check_R10p05_03 j
  · exact check_R10p05_04 j
  · exact check_R10p05_05 j
  · exact check_R10p05_06 j
  · exact check_R10p05_07 j
  · exact check_R10p05_08 j
  · exact check_R10p05_09 j
  · exact check_R10p05_10 j
  · exact check_R10p05_11 j
  · exact check_R10p05_12 j
  · exact check_R10p05_13 j
  · exact check_R10p05_14 j
  · exact check_R10p05_15 j
  · exact check_R10p05_16 j
  · exact check_R10p05_17 j
  · exact check_R10p05_18 j
  · exact check_R10p05_19 j
  · exact check_R10p05_20 j
  · exact check_R10p05_21 j

def matrix_R10p05 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts06.matrix_R10p04)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B4)

theorem cache_R10p05 : matrix_R10p05=CFSGCoTwoNativeTwentyTwoCaches11.R10p05_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches11.R10p04_data CFSGCoTwoNativeTwentyTwoBaseCaches.B4_data CFSGCoTwoNativeTwentyTwoCaches11.R10p05_data
    CFSGCoTwoNativeTwentyTwoProducts06.cache_R10p04 CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B4
    (by decide : 22*(2-1)^2<32) checks_R10p05

private theorem check_R10p06_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 0 j%2 := by decide +kernel

private theorem check_R10p06_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 1 j%2 := by decide +kernel

private theorem check_R10p06_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 2 j%2 := by decide +kernel

private theorem check_R10p06_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 3 j%2 := by decide +kernel

private theorem check_R10p06_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 4 j%2 := by decide +kernel

private theorem check_R10p06_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 5 j%2 := by decide +kernel

private theorem check_R10p06_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 6 j%2 := by decide +kernel

private theorem check_R10p06_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 7 j%2 := by decide +kernel

private theorem check_R10p06_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 8 j%2 := by decide +kernel

private theorem check_R10p06_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 9 j%2 := by decide +kernel

private theorem check_R10p06_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 10 j%2 := by decide +kernel

private theorem check_R10p06_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 11 j%2 := by decide +kernel

private theorem check_R10p06_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 12 j%2 := by decide +kernel

private theorem check_R10p06_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 13 j%2 := by decide +kernel

private theorem check_R10p06_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 14 j%2 := by decide +kernel

private theorem check_R10p06_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 15 j%2 := by decide +kernel

private theorem check_R10p06_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 16 j%2 := by decide +kernel

private theorem check_R10p06_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 17 j%2 := by decide +kernel

private theorem check_R10p06_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 18 j%2 := by decide +kernel

private theorem check_R10p06_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 19 j%2 := by decide +kernel

private theorem check_R10p06_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 20 j%2 := by decide +kernel

private theorem check_R10p06_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit 21 j%2 := by decide +kernel

theorem checks_R10p06 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p05_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10p06_00 j
  · exact check_R10p06_01 j
  · exact check_R10p06_02 j
  · exact check_R10p06_03 j
  · exact check_R10p06_04 j
  · exact check_R10p06_05 j
  · exact check_R10p06_06 j
  · exact check_R10p06_07 j
  · exact check_R10p06_08 j
  · exact check_R10p06_09 j
  · exact check_R10p06_10 j
  · exact check_R10p06_11 j
  · exact check_R10p06_12 j
  · exact check_R10p06_13 j
  · exact check_R10p06_14 j
  · exact check_R10p06_15 j
  · exact check_R10p06_16 j
  · exact check_R10p06_17 j
  · exact check_R10p06_18 j
  · exact check_R10p06_19 j
  · exact check_R10p06_20 j
  · exact check_R10p06_21 j

def matrix_R10p06 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts06.matrix_R10p05)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_R10p06 : matrix_R10p06=CFSGCoTwoNativeTwentyTwoCaches11.R10p06_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches11.R10p05_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches11.R10p06_data
    CFSGCoTwoNativeTwentyTwoProducts06.cache_R10p05 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_R10p06

private theorem check_R10p07_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 0 j%2 := by decide +kernel

private theorem check_R10p07_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 1 j%2 := by decide +kernel

private theorem check_R10p07_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 2 j%2 := by decide +kernel

private theorem check_R10p07_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 3 j%2 := by decide +kernel

private theorem check_R10p07_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 4 j%2 := by decide +kernel

private theorem check_R10p07_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 5 j%2 := by decide +kernel

private theorem check_R10p07_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 6 j%2 := by decide +kernel

private theorem check_R10p07_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 7 j%2 := by decide +kernel

private theorem check_R10p07_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 8 j%2 := by decide +kernel

private theorem check_R10p07_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 9 j%2 := by decide +kernel

private theorem check_R10p07_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 10 j%2 := by decide +kernel

private theorem check_R10p07_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 11 j%2 := by decide +kernel

private theorem check_R10p07_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 12 j%2 := by decide +kernel

private theorem check_R10p07_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 13 j%2 := by decide +kernel

private theorem check_R10p07_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 14 j%2 := by decide +kernel

private theorem check_R10p07_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 15 j%2 := by decide +kernel

private theorem check_R10p07_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 16 j%2 := by decide +kernel

private theorem check_R10p07_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 17 j%2 := by decide +kernel

private theorem check_R10p07_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 18 j%2 := by decide +kernel

private theorem check_R10p07_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 19 j%2 := by decide +kernel

private theorem check_R10p07_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 20 j%2 := by decide +kernel

private theorem check_R10p07_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit 21 j%2 := by decide +kernel

theorem checks_R10p07 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches11.R10p06_rowCode i*CFSGCoTwoNativeTwentyTwoCaches00.B3_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10p07_00 j
  · exact check_R10p07_01 j
  · exact check_R10p07_02 j
  · exact check_R10p07_03 j
  · exact check_R10p07_04 j
  · exact check_R10p07_05 j
  · exact check_R10p07_06 j
  · exact check_R10p07_07 j
  · exact check_R10p07_08 j
  · exact check_R10p07_09 j
  · exact check_R10p07_10 j
  · exact check_R10p07_11 j
  · exact check_R10p07_12 j
  · exact check_R10p07_13 j
  · exact check_R10p07_14 j
  · exact check_R10p07_15 j
  · exact check_R10p07_16 j
  · exact check_R10p07_17 j
  · exact check_R10p07_18 j
  · exact check_R10p07_19 j
  · exact check_R10p07_20 j
  · exact check_R10p07_21 j

def matrix_R10p07 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts06.matrix_R10p06)*(CFSGCoTwoNativeTwentyTwoProducts00.matrix_B3)

theorem cache_R10p07 : matrix_R10p07=CFSGCoTwoNativeTwentyTwoCaches12.R10p07_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches11.R10p06_data CFSGCoTwoNativeTwentyTwoCaches00.B3_data CFSGCoTwoNativeTwentyTwoCaches12.R10p07_data
    CFSGCoTwoNativeTwentyTwoProducts06.cache_R10p06 CFSGCoTwoNativeTwentyTwoProducts00.cache_B3
    (by decide : 22*(2-1)^2<32) checks_R10p07

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts06

end

end

section

/-! Fixed Co2 positive products; every whole matrix entry checked. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts07
open MatrixKroneckerProductReflection

private theorem check_R10e02_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 0 j%2 := by decide +kernel

private theorem check_R10e02_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 1 j%2 := by decide +kernel

private theorem check_R10e02_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 2 j%2 := by decide +kernel

private theorem check_R10e02_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 3 j%2 := by decide +kernel

private theorem check_R10e02_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 4 j%2 := by decide +kernel

private theorem check_R10e02_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 5 j%2 := by decide +kernel

private theorem check_R10e02_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 6 j%2 := by decide +kernel

private theorem check_R10e02_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 7 j%2 := by decide +kernel

private theorem check_R10e02_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 8 j%2 := by decide +kernel

private theorem check_R10e02_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 9 j%2 := by decide +kernel

private theorem check_R10e02_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 10 j%2 := by decide +kernel

private theorem check_R10e02_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 11 j%2 := by decide +kernel

private theorem check_R10e02_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 12 j%2 := by decide +kernel

private theorem check_R10e02_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 13 j%2 := by decide +kernel

private theorem check_R10e02_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 14 j%2 := by decide +kernel

private theorem check_R10e02_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 15 j%2 := by decide +kernel

private theorem check_R10e02_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 16 j%2 := by decide +kernel

private theorem check_R10e02_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 17 j%2 := by decide +kernel

private theorem check_R10e02_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 18 j%2 := by decide +kernel

private theorem check_R10e02_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 19 j%2 := by decide +kernel

private theorem check_R10e02_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 20 j%2 := by decide +kernel

private theorem check_R10e02_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit 21 j%2 := by decide +kernel

theorem checks_R10e02 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10p07_rowCode i*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10e02_00 j
  · exact check_R10e02_01 j
  · exact check_R10e02_02 j
  · exact check_R10e02_03 j
  · exact check_R10e02_04 j
  · exact check_R10e02_05 j
  · exact check_R10e02_06 j
  · exact check_R10e02_07 j
  · exact check_R10e02_08 j
  · exact check_R10e02_09 j
  · exact check_R10e02_10 j
  · exact check_R10e02_11 j
  · exact check_R10e02_12 j
  · exact check_R10e02_13 j
  · exact check_R10e02_14 j
  · exact check_R10e02_15 j
  · exact check_R10e02_16 j
  · exact check_R10e02_17 j
  · exact check_R10e02_18 j
  · exact check_R10e02_19 j
  · exact check_R10e02_20 j
  · exact check_R10e02_21 j

def matrix_R10e02 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts06.matrix_R10p07)*(CFSGCoTwoNativeTwentyTwoProducts06.matrix_R10p07)

theorem cache_R10e02 : matrix_R10e02=CFSGCoTwoNativeTwentyTwoCaches12.R10e02_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches12.R10p07_data CFSGCoTwoNativeTwentyTwoCaches12.R10p07_data CFSGCoTwoNativeTwentyTwoCaches12.R10e02_data
    CFSGCoTwoNativeTwentyTwoProducts06.cache_R10p07 CFSGCoTwoNativeTwentyTwoProducts06.cache_R10p07
    (by decide : 22*(2-1)^2<32) checks_R10e02

private theorem check_R10e04_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 0 j%2 := by decide +kernel

private theorem check_R10e04_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 1 j%2 := by decide +kernel

private theorem check_R10e04_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 2 j%2 := by decide +kernel

private theorem check_R10e04_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 3 j%2 := by decide +kernel

private theorem check_R10e04_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 4 j%2 := by decide +kernel

private theorem check_R10e04_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 5 j%2 := by decide +kernel

private theorem check_R10e04_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 6 j%2 := by decide +kernel

private theorem check_R10e04_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 7 j%2 := by decide +kernel

private theorem check_R10e04_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 8 j%2 := by decide +kernel

private theorem check_R10e04_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 9 j%2 := by decide +kernel

private theorem check_R10e04_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 10 j%2 := by decide +kernel

private theorem check_R10e04_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 11 j%2 := by decide +kernel

private theorem check_R10e04_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 12 j%2 := by decide +kernel

private theorem check_R10e04_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 13 j%2 := by decide +kernel

private theorem check_R10e04_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 14 j%2 := by decide +kernel

private theorem check_R10e04_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 15 j%2 := by decide +kernel

private theorem check_R10e04_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 16 j%2 := by decide +kernel

private theorem check_R10e04_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 17 j%2 := by decide +kernel

private theorem check_R10e04_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 18 j%2 := by decide +kernel

private theorem check_R10e04_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 19 j%2 := by decide +kernel

private theorem check_R10e04_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 20 j%2 := by decide +kernel

private theorem check_R10e04_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit 21 j%2 := by decide +kernel

theorem checks_R10e04 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e02_rowCode i*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10e04_00 j
  · exact check_R10e04_01 j
  · exact check_R10e04_02 j
  · exact check_R10e04_03 j
  · exact check_R10e04_04 j
  · exact check_R10e04_05 j
  · exact check_R10e04_06 j
  · exact check_R10e04_07 j
  · exact check_R10e04_08 j
  · exact check_R10e04_09 j
  · exact check_R10e04_10 j
  · exact check_R10e04_11 j
  · exact check_R10e04_12 j
  · exact check_R10e04_13 j
  · exact check_R10e04_14 j
  · exact check_R10e04_15 j
  · exact check_R10e04_16 j
  · exact check_R10e04_17 j
  · exact check_R10e04_18 j
  · exact check_R10e04_19 j
  · exact check_R10e04_20 j
  · exact check_R10e04_21 j

def matrix_R10e04 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts07.matrix_R10e02)*(CFSGCoTwoNativeTwentyTwoProducts07.matrix_R10e02)

theorem cache_R10e04 : matrix_R10e04=CFSGCoTwoNativeTwentyTwoCaches12.R10e04_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches12.R10e02_data CFSGCoTwoNativeTwentyTwoCaches12.R10e02_data CFSGCoTwoNativeTwentyTwoCaches12.R10e04_data
    CFSGCoTwoNativeTwentyTwoProducts07.cache_R10e02 CFSGCoTwoNativeTwentyTwoProducts07.cache_R10e02
    (by decide : 22*(2-1)^2<32) checks_R10e04

private theorem check_R10e06_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 0 j%2 := by decide +kernel

private theorem check_R10e06_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 1 j%2 := by decide +kernel

private theorem check_R10e06_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 2 j%2 := by decide +kernel

private theorem check_R10e06_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 3 j%2 := by decide +kernel

private theorem check_R10e06_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 4 j%2 := by decide +kernel

private theorem check_R10e06_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 5 j%2 := by decide +kernel

private theorem check_R10e06_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 6 j%2 := by decide +kernel

private theorem check_R10e06_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 7 j%2 := by decide +kernel

private theorem check_R10e06_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 8 j%2 := by decide +kernel

private theorem check_R10e06_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 9 j%2 := by decide +kernel

private theorem check_R10e06_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 10 j%2 := by decide +kernel

private theorem check_R10e06_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 11 j%2 := by decide +kernel

private theorem check_R10e06_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 12 j%2 := by decide +kernel

private theorem check_R10e06_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 13 j%2 := by decide +kernel

private theorem check_R10e06_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 14 j%2 := by decide +kernel

private theorem check_R10e06_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 15 j%2 := by decide +kernel

private theorem check_R10e06_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 16 j%2 := by decide +kernel

private theorem check_R10e06_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 17 j%2 := by decide +kernel

private theorem check_R10e06_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 18 j%2 := by decide +kernel

private theorem check_R10e06_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 19 j%2 := by decide +kernel

private theorem check_R10e06_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 20 j%2 := by decide +kernel

private theorem check_R10e06_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit 21 j%2 := by decide +kernel

theorem checks_R10e06 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e04_rowCode i*CFSGCoTwoNativeTwentyTwoCaches12.R10e02_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10e06_00 j
  · exact check_R10e06_01 j
  · exact check_R10e06_02 j
  · exact check_R10e06_03 j
  · exact check_R10e06_04 j
  · exact check_R10e06_05 j
  · exact check_R10e06_06 j
  · exact check_R10e06_07 j
  · exact check_R10e06_08 j
  · exact check_R10e06_09 j
  · exact check_R10e06_10 j
  · exact check_R10e06_11 j
  · exact check_R10e06_12 j
  · exact check_R10e06_13 j
  · exact check_R10e06_14 j
  · exact check_R10e06_15 j
  · exact check_R10e06_16 j
  · exact check_R10e06_17 j
  · exact check_R10e06_18 j
  · exact check_R10e06_19 j
  · exact check_R10e06_20 j
  · exact check_R10e06_21 j

def matrix_R10e06 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts07.matrix_R10e04)*(CFSGCoTwoNativeTwentyTwoProducts07.matrix_R10e02)

theorem cache_R10e06 : matrix_R10e06=CFSGCoTwoNativeTwentyTwoCaches12.R10e06_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches12.R10e04_data CFSGCoTwoNativeTwentyTwoCaches12.R10e02_data CFSGCoTwoNativeTwentyTwoCaches12.R10e06_data
    CFSGCoTwoNativeTwentyTwoProducts07.cache_R10e04 CFSGCoTwoNativeTwentyTwoProducts07.cache_R10e02
    (by decide : 22*(2-1)^2<32) checks_R10e06

private theorem check_R10e07_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 0*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 0 j%2 := by decide +kernel

private theorem check_R10e07_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 1*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 1 j%2 := by decide +kernel

private theorem check_R10e07_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 2*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 2 j%2 := by decide +kernel

private theorem check_R10e07_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 3*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 3 j%2 := by decide +kernel

private theorem check_R10e07_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 4*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 4 j%2 := by decide +kernel

private theorem check_R10e07_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 5*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 5 j%2 := by decide +kernel

private theorem check_R10e07_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 6*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 6 j%2 := by decide +kernel

private theorem check_R10e07_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 7*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 7 j%2 := by decide +kernel

private theorem check_R10e07_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 8*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 8 j%2 := by decide +kernel

private theorem check_R10e07_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 9*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 9 j%2 := by decide +kernel

private theorem check_R10e07_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 10*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 10 j%2 := by decide +kernel

private theorem check_R10e07_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 11*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 11 j%2 := by decide +kernel

private theorem check_R10e07_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 12*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 12 j%2 := by decide +kernel

private theorem check_R10e07_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 13*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 13 j%2 := by decide +kernel

private theorem check_R10e07_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 14*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 14 j%2 := by decide +kernel

private theorem check_R10e07_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 15*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 15 j%2 := by decide +kernel

private theorem check_R10e07_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 16*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 16 j%2 := by decide +kernel

private theorem check_R10e07_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 17*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 17 j%2 := by decide +kernel

private theorem check_R10e07_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 18*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 18 j%2 := by decide +kernel

private theorem check_R10e07_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 19*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 19 j%2 := by decide +kernel

private theorem check_R10e07_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 20*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 20 j%2 := by decide +kernel

private theorem check_R10e07_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode 21*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit 21 j%2 := by decide +kernel

theorem checks_R10e07 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches12.R10e06_rowCode i*CFSGCoTwoNativeTwentyTwoCaches12.R10p07_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoBaseCaches.I_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_R10e07_00 j
  · exact check_R10e07_01 j
  · exact check_R10e07_02 j
  · exact check_R10e07_03 j
  · exact check_R10e07_04 j
  · exact check_R10e07_05 j
  · exact check_R10e07_06 j
  · exact check_R10e07_07 j
  · exact check_R10e07_08 j
  · exact check_R10e07_09 j
  · exact check_R10e07_10 j
  · exact check_R10e07_11 j
  · exact check_R10e07_12 j
  · exact check_R10e07_13 j
  · exact check_R10e07_14 j
  · exact check_R10e07_15 j
  · exact check_R10e07_16 j
  · exact check_R10e07_17 j
  · exact check_R10e07_18 j
  · exact check_R10e07_19 j
  · exact check_R10e07_20 j
  · exact check_R10e07_21 j

def matrix_R10e07 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts07.matrix_R10e06)*(CFSGCoTwoNativeTwentyTwoProducts06.matrix_R10p07)

theorem cache_R10e07 : matrix_R10e07=CFSGCoTwoNativeTwentyTwoBaseCaches.I_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches12.R10e06_data CFSGCoTwoNativeTwentyTwoCaches12.R10p07_data CFSGCoTwoNativeTwentyTwoBaseCaches.I_data
    CFSGCoTwoNativeTwentyTwoProducts07.cache_R10e06 CFSGCoTwoNativeTwentyTwoProducts06.cache_R10p07
    (by decide : 22*(2-1)^2<32) checks_R10e07

private theorem check_Wp03_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 0 j%2 := by decide +kernel

private theorem check_Wp03_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 1 j%2 := by decide +kernel

private theorem check_Wp03_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 2 j%2 := by decide +kernel

private theorem check_Wp03_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 3 j%2 := by decide +kernel

private theorem check_Wp03_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 4 j%2 := by decide +kernel

private theorem check_Wp03_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 5 j%2 := by decide +kernel

private theorem check_Wp03_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 6 j%2 := by decide +kernel

private theorem check_Wp03_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 7 j%2 := by decide +kernel

private theorem check_Wp03_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 8 j%2 := by decide +kernel

private theorem check_Wp03_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 9 j%2 := by decide +kernel

private theorem check_Wp03_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 10 j%2 := by decide +kernel

private theorem check_Wp03_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 11 j%2 := by decide +kernel

private theorem check_Wp03_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 12 j%2 := by decide +kernel

private theorem check_Wp03_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 13 j%2 := by decide +kernel

private theorem check_Wp03_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 14 j%2 := by decide +kernel

private theorem check_Wp03_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 15 j%2 := by decide +kernel

private theorem check_Wp03_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 16 j%2 := by decide +kernel

private theorem check_Wp03_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 17 j%2 := by decide +kernel

private theorem check_Wp03_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 18 j%2 := by decide +kernel

private theorem check_Wp03_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 19 j%2 := by decide +kernel

private theorem check_Wp03_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 20 j%2 := by decide +kernel

private theorem check_Wp03_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit 21 j%2 := by decide +kernel

theorem checks_Wp03 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches02.R05p02_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_Wp03_00 j
  · exact check_Wp03_01 j
  · exact check_Wp03_02 j
  · exact check_Wp03_03 j
  · exact check_Wp03_04 j
  · exact check_Wp03_05 j
  · exact check_Wp03_06 j
  · exact check_Wp03_07 j
  · exact check_Wp03_08 j
  · exact check_Wp03_09 j
  · exact check_Wp03_10 j
  · exact check_Wp03_11 j
  · exact check_Wp03_12 j
  · exact check_Wp03_13 j
  · exact check_Wp03_14 j
  · exact check_Wp03_15 j
  · exact check_Wp03_16 j
  · exact check_Wp03_17 j
  · exact check_Wp03_18 j
  · exact check_Wp03_19 j
  · exact check_Wp03_20 j
  · exact check_Wp03_21 j

def matrix_Wp03 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts01.matrix_R05p02)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixB)

theorem cache_Wp03 : matrix_Wp03=CFSGCoTwoNativeTwentyTwoCaches13.Wp03_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches02.R05p02_data CFSGCoTwoNativeTwentyTwoBaseCaches.B_data CFSGCoTwoNativeTwentyTwoCaches13.Wp03_data
    CFSGCoTwoNativeTwentyTwoProducts01.cache_R05p02 CFSGCoTwoNativeTwentyTwoBaseCaches.B_source_binding
    (by decide : 22*(2-1)^2<32) checks_Wp03

private theorem check_Wp04_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 0 j%2 := by decide +kernel

private theorem check_Wp04_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 1 j%2 := by decide +kernel

private theorem check_Wp04_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 2 j%2 := by decide +kernel

private theorem check_Wp04_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 3 j%2 := by decide +kernel

private theorem check_Wp04_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 4 j%2 := by decide +kernel

private theorem check_Wp04_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 5 j%2 := by decide +kernel

private theorem check_Wp04_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 6 j%2 := by decide +kernel

private theorem check_Wp04_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 7 j%2 := by decide +kernel

private theorem check_Wp04_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 8 j%2 := by decide +kernel

private theorem check_Wp04_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 9 j%2 := by decide +kernel

private theorem check_Wp04_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 10 j%2 := by decide +kernel

private theorem check_Wp04_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 11 j%2 := by decide +kernel

private theorem check_Wp04_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 12 j%2 := by decide +kernel

private theorem check_Wp04_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 13 j%2 := by decide +kernel

private theorem check_Wp04_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 14 j%2 := by decide +kernel

private theorem check_Wp04_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 15 j%2 := by decide +kernel

private theorem check_Wp04_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 16 j%2 := by decide +kernel

private theorem check_Wp04_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 17 j%2 := by decide +kernel

private theorem check_Wp04_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 18 j%2 := by decide +kernel

private theorem check_Wp04_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 19 j%2 := by decide +kernel

private theorem check_Wp04_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 20 j%2 := by decide +kernel

private theorem check_Wp04_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit 21 j%2 := by decide +kernel

theorem checks_Wp04 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp03_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.A_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_Wp04_00 j
  · exact check_Wp04_01 j
  · exact check_Wp04_02 j
  · exact check_Wp04_03 j
  · exact check_Wp04_04 j
  · exact check_Wp04_05 j
  · exact check_Wp04_06 j
  · exact check_Wp04_07 j
  · exact check_Wp04_08 j
  · exact check_Wp04_09 j
  · exact check_Wp04_10 j
  · exact check_Wp04_11 j
  · exact check_Wp04_12 j
  · exact check_Wp04_13 j
  · exact check_Wp04_14 j
  · exact check_Wp04_15 j
  · exact check_Wp04_16 j
  · exact check_Wp04_17 j
  · exact check_Wp04_18 j
  · exact check_Wp04_19 j
  · exact check_Wp04_20 j
  · exact check_Wp04_21 j

def matrix_Wp04 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts07.matrix_Wp03)*(CFSGCoTwoNativeTwentyTwoBaseCaches.matrixA)

theorem cache_Wp04 : matrix_Wp04=CFSGCoTwoNativeTwentyTwoCaches13.Wp04_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches13.Wp03_data CFSGCoTwoNativeTwentyTwoBaseCaches.A_data CFSGCoTwoNativeTwentyTwoCaches13.Wp04_data
    CFSGCoTwoNativeTwentyTwoProducts07.cache_Wp03 CFSGCoTwoNativeTwentyTwoBaseCaches.A_source_binding
    (by decide : 22*(2-1)^2<32) checks_Wp04

private theorem check_Wp05_00 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 0*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 0 j%2 := by decide +kernel

private theorem check_Wp05_01 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 1*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 1 j%2 := by decide +kernel

private theorem check_Wp05_02 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 2*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 2 j%2 := by decide +kernel

private theorem check_Wp05_03 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 3*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 3 j%2 := by decide +kernel

private theorem check_Wp05_04 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 4*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 4 j%2 := by decide +kernel

private theorem check_Wp05_05 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 5*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 5 j%2 := by decide +kernel

private theorem check_Wp05_06 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 6*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 6 j%2 := by decide +kernel

private theorem check_Wp05_07 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 7*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 7 j%2 := by decide +kernel

private theorem check_Wp05_08 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 8*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 8 j%2 := by decide +kernel

private theorem check_Wp05_09 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 9*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 9 j%2 := by decide +kernel

private theorem check_Wp05_10 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 10*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 10 j%2 := by decide +kernel

private theorem check_Wp05_11 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 11*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 11 j%2 := by decide +kernel

private theorem check_Wp05_12 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 12*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 12 j%2 := by decide +kernel

private theorem check_Wp05_13 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 13*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 13 j%2 := by decide +kernel

private theorem check_Wp05_14 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 14*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 14 j%2 := by decide +kernel

private theorem check_Wp05_15 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 15*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 15 j%2 := by decide +kernel

private theorem check_Wp05_16 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 16*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 16 j%2 := by decide +kernel

private theorem check_Wp05_17 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 17*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 17 j%2 := by decide +kernel

private theorem check_Wp05_18 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 18*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 18 j%2 := by decide +kernel

private theorem check_Wp05_19 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 19*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 19 j%2 := by decide +kernel

private theorem check_Wp05_20 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 20*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 20 j%2 := by decide +kernel

private theorem check_Wp05_21 : ∀ j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode 21*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit 21 j%2 := by decide +kernel

theorem checks_Wp05 : ∀ i j : Fin 22,
    (((CFSGCoTwoNativeTwentyTwoCaches13.Wp04_rowCode i*CFSGCoTwoNativeTwentyTwoBaseCaches.B2_columnCode j)/32^21)%32)%2=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_digit i j%2 := by
  intro i j
  fin_cases i
  · exact check_Wp05_00 j
  · exact check_Wp05_01 j
  · exact check_Wp05_02 j
  · exact check_Wp05_03 j
  · exact check_Wp05_04 j
  · exact check_Wp05_05 j
  · exact check_Wp05_06 j
  · exact check_Wp05_07 j
  · exact check_Wp05_08 j
  · exact check_Wp05_09 j
  · exact check_Wp05_10 j
  · exact check_Wp05_11 j
  · exact check_Wp05_12 j
  · exact check_Wp05_13 j
  · exact check_Wp05_14 j
  · exact check_Wp05_15 j
  · exact check_Wp05_16 j
  · exact check_Wp05_17 j
  · exact check_Wp05_18 j
  · exact check_Wp05_19 j
  · exact check_Wp05_20 j
  · exact check_Wp05_21 j

def matrix_Wp05 : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  (CFSGCoTwoNativeTwentyTwoProducts07.matrix_Wp04)*(CFSGCoTwoNativeTwentyTwoPowerPilot.matrix_B2)

theorem cache_Wp05 : matrix_Wp05=CFSGCoTwoNativeTwentyTwoCaches13.Wp05_data.matrix 2 := by
  exact product_eq_of_data (by decide : 0<22) _ _
    CFSGCoTwoNativeTwentyTwoCaches13.Wp04_data CFSGCoTwoNativeTwentyTwoBaseCaches.B2_data CFSGCoTwoNativeTwentyTwoCaches13.Wp05_data
    CFSGCoTwoNativeTwentyTwoProducts07.cache_Wp04 CFSGCoTwoNativeTwentyTwoPowerPilot.cache_B2
    (by decide : 22*(2-1)^2<32) checks_Wp05

end SymmetricSubgroupAsymptotics.CFSGCoTwoNativeTwentyTwoProducts07

end

end
