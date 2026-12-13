import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.FinCases

/-! SOURCE ONLY: six exact AtlasM12 relators on actual native seeds. No pass or carrier equivalence claim. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.M12ActualNativeAtlasDirect

def x : Equiv.Perm (Fin 12) :=
  List.formPerm [0,3] * List.formPerm [2,9] * List.formPerm [4,10] * List.formPerm [5,11]
def nativeY : Equiv.Perm (Fin 12) :=
  List.formPerm [0,7,8] * List.formPerm [1,2,3] * List.formPerm [4,11,10] * List.formPerm [5,9,6]
def y : Equiv.Perm (Fin 12) := nativeY

theorem relator0 : x^2=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem relator1 : y^3=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem relator2 : (x*y)^11=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem relator3 : (x⁻¹*y⁻¹*x*y)^6=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem relator4 : (x*y*x*y*x*y⁻¹)^6=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem relator5 : (x⁻¹*(y*x*y)⁻¹*x*(y*x*y))^5=1 := by
  ext i
  fin_cases i <;> decide +kernel

theorem recover_nativeY : y = nativeY := by simp [y]

end SymmetricSubgroupAsymptotics.M12ActualNativeAtlasDirect
