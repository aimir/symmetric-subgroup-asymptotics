import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoSelectedKrylovData

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
private theorem right_inverse_row00 :
    (K * L : M) (0 : Fin 22) = (1 : M) (0 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row01 :
    (K * L : M) (1 : Fin 22) = (1 : M) (1 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row02 :
    (K * L : M) (2 : Fin 22) = (1 : M) (2 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row03 :
    (K * L : M) (3 : Fin 22) = (1 : M) (3 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row04 :
    (K * L : M) (4 : Fin 22) = (1 : M) (4 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row05 :
    (K * L : M) (5 : Fin 22) = (1 : M) (5 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row06 :
    (K * L : M) (6 : Fin 22) = (1 : M) (6 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row07 :
    (K * L : M) (7 : Fin 22) = (1 : M) (7 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row08 :
    (K * L : M) (8 : Fin 22) = (1 : M) (8 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row09 :
    (K * L : M) (9 : Fin 22) = (1 : M) (9 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row10 :
    (K * L : M) (10 : Fin 22) = (1 : M) (10 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row11 :
    (K * L : M) (11 : Fin 22) = (1 : M) (11 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row12 :
    (K * L : M) (12 : Fin 22) = (1 : M) (12 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row13 :
    (K * L : M) (13 : Fin 22) = (1 : M) (13 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row14 :
    (K * L : M) (14 : Fin 22) = (1 : M) (14 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row15 :
    (K * L : M) (15 : Fin 22) = (1 : M) (15 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row16 :
    (K * L : M) (16 : Fin 22) = (1 : M) (16 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row17 :
    (K * L : M) (17 : Fin 22) = (1 : M) (17 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row18 :
    (K * L : M) (18 : Fin 22) = (1 : M) (18 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row19 :
    (K * L : M) (19 : Fin 22) = (1 : M) (19 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row20 :
    (K * L : M) (20 : Fin 22) = (1 : M) (20 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem right_inverse_row21 :
    (K * L : M) (21 : Fin 22) = (1 : M) (21 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
theorem right_inverse : K * L = 1 := by
  funext i
  fin_cases i
  · exact right_inverse_row00
  · exact right_inverse_row01
  · exact right_inverse_row02
  · exact right_inverse_row03
  · exact right_inverse_row04
  · exact right_inverse_row05
  · exact right_inverse_row06
  · exact right_inverse_row07
  · exact right_inverse_row08
  · exact right_inverse_row09
  · exact right_inverse_row10
  · exact right_inverse_row11
  · exact right_inverse_row12
  · exact right_inverse_row13
  · exact right_inverse_row14
  · exact right_inverse_row15
  · exact right_inverse_row16
  · exact right_inverse_row17
  · exact right_inverse_row18
  · exact right_inverse_row19
  · exact right_inverse_row20
  · exact right_inverse_row21
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
