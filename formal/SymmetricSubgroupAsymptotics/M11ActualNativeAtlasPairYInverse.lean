import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.FinCases

/-! UNCHECKED selected actual-native seed test, not a carrier equivalence.
These literals are exactly CFSG.Sporadic.Bridge.M11.gen0/gen1.
Each of the five old Atlas relations must pass all11coordinate kernel checks. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.M11ActualNativeAtlasPairYInverse

def x : Equiv.Perm (Fin 11) :=
  List.formPerm [1,9] * List.formPerm [3,10] * List.formPerm [4,6] * List.formPerm [7,8]
def nativeY : Equiv.Perm (Fin 11) :=
  List.formPerm [0,3,2,7] * List.formPerm [1,4,5,8]
def y : Equiv.Perm (Fin 11) := nativeY⁻¹

theorem recover_nativeY : y⁻¹ = nativeY := by simp [y]

theorem relator_zero : x^2=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem relator_one : y^4=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem relator_two : (x*y)^11=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem relator_three : (x*y^2)^6=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem relator_four :
    (((((((((((((((((x*y)*x)*y)*x)*((y⁻¹)^1))*x)*y)*x)*(y^2))*x)*((y⁻¹)^1))*x)*y)*x)*((y⁻¹)^1))*x)*((y⁻¹)^1))=1 := by
  ext i
  fin_cases i <;> decide +kernel


end SymmetricSubgroupAsymptotics.M11ActualNativeAtlasPairYInverse
