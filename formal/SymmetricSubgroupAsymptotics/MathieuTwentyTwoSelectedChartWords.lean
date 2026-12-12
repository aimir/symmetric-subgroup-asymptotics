import Mathlib.GroupTheory.Perm.Cycle.Concrete
import SymmetricSubgroupAsymptotics.External.CFSG.Certificates.Mathieu22.Certificates.Words
import Mathlib.Tactic.FinCases

/-! Generated SELECTED data, unchecked until primary kernel passes. Only two
literal22-coordinate word equalities are reduced. No native_decide or
Lean.ofReduceBool; no whole group action table or recognition premise. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.MathieuTwentyTwoSelectedChartWords
open CFSG.Certificates.Mathieu22.M22Certificates

def chart : Equiv.Perm (Fin 22) where
  toFun i := ![0, 1, 2, 9, 17, 3, 21, 18, 15, 7, 20, 10, 5, 11, 13, 8, 14, 4, 12, 6, 16, 19] i
  invFun i := ![0, 1, 2, 5, 17, 12, 19, 9, 15, 3, 11, 13, 18, 14, 16, 8, 20, 4, 7, 21, 10, 6] i
  left_inv := by
    intro i
    fin_cases i <;> decide +kernel
  right_inv := by
    intro i
    fin_cases i <;> decide +kernel

def nativeA : Equiv.Perm (Fin 22) :=
  List.formPerm [0, 12] * List.formPerm [1, 7] * List.formPerm [2, 15] * List.formPerm [3, 11] *
    List.formPerm [5, 21] * List.formPerm [6, 16] * List.formPerm [8, 9] * List.formPerm [10, 13]

def nativeB : Equiv.Perm (Fin 22) :=
  List.formPerm [0, 21, 2, 20] * List.formPerm [1, 17, 3, 12] * List.formPerm [4, 11] *
    List.formPerm [5, 10, 6, 14] * List.formPerm [7, 13, 19, 9] * List.formPerm [16, 18]

def wordA : Word := [Gen.bInv, Gen.a, Gen.a, Gen.b, Gen.aInv, Gen.b, Gen.b, Gen.a, Gen.a, Gen.bInv, Gen.aInv, Gen.b, Gen.b, Gen.b, Gen.b, Gen.a, Gen.bInv, Gen.bInv, Gen.a, Gen.b, Gen.aInv, Gen.bInv, Gen.bInv, Gen.bInv, Gen.aInv, Gen.b, Gen.b, Gen.a, Gen.aInv, Gen.aInv, Gen.bInv, Gen.bInv, Gen.bInv, Gen.aInv, Gen.bInv, Gen.aInv]

def wordB : Word := [Gen.aInv, Gen.aInv, Gen.bInv, Gen.bInv, Gen.a, Gen.bInv, Gen.aInv, Gen.aInv, Gen.b, Gen.a, Gen.b, Gen.a, Gen.b, Gen.aInv, Gen.bInv, Gen.bInv, Gen.aInv, Gen.b, Gen.b, Gen.a, Gen.b, Gen.b, Gen.a, Gen.a, Gen.bInv, Gen.aInv, Gen.b, Gen.aInv, Gen.aInv, Gen.a, Gen.b, Gen.b, Gen.b, Gen.a, Gen.a, Gen.aInv, Gen.bInv]

theorem nativeA_word : chart.symm * nativeA * chart = Word.eval wordA := by
  ext i
  fin_cases i <;> decide +kernel

theorem nativeB_word : chart.symm * nativeB * chart = Word.eval wordB := by
  ext i
  fin_cases i <;> decide +kernel

end SymmetricSubgroupAsymptotics.MathieuTwentyTwoSelectedChartWords
