import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovData

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
private theorem stage6_row00 :
    (m5 * m1 : M) (0 : Fin 22) = (m6 : M) (0 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row01 :
    (m5 * m1 : M) (1 : Fin 22) = (m6 : M) (1 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row02 :
    (m5 * m1 : M) (2 : Fin 22) = (m6 : M) (2 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row03 :
    (m5 * m1 : M) (3 : Fin 22) = (m6 : M) (3 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row04 :
    (m5 * m1 : M) (4 : Fin 22) = (m6 : M) (4 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row05 :
    (m5 * m1 : M) (5 : Fin 22) = (m6 : M) (5 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row06 :
    (m5 * m1 : M) (6 : Fin 22) = (m6 : M) (6 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row07 :
    (m5 * m1 : M) (7 : Fin 22) = (m6 : M) (7 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row08 :
    (m5 * m1 : M) (8 : Fin 22) = (m6 : M) (8 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row09 :
    (m5 * m1 : M) (9 : Fin 22) = (m6 : M) (9 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row10 :
    (m5 * m1 : M) (10 : Fin 22) = (m6 : M) (10 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row11 :
    (m5 * m1 : M) (11 : Fin 22) = (m6 : M) (11 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row12 :
    (m5 * m1 : M) (12 : Fin 22) = (m6 : M) (12 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row13 :
    (m5 * m1 : M) (13 : Fin 22) = (m6 : M) (13 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row14 :
    (m5 * m1 : M) (14 : Fin 22) = (m6 : M) (14 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row15 :
    (m5 * m1 : M) (15 : Fin 22) = (m6 : M) (15 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row16 :
    (m5 * m1 : M) (16 : Fin 22) = (m6 : M) (16 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row17 :
    (m5 * m1 : M) (17 : Fin 22) = (m6 : M) (17 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row18 :
    (m5 * m1 : M) (18 : Fin 22) = (m6 : M) (18 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row19 :
    (m5 * m1 : M) (19 : Fin 22) = (m6 : M) (19 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row20 :
    (m5 * m1 : M) (20 : Fin 22) = (m6 : M) (20 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage6_row21 :
    (m5 * m1 : M) (21 : Fin 22) = (m6 : M) (21 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
theorem stage6 : m5 * m1 = m6 := by
  funext i
  fin_cases i
  · exact stage6_row00
  · exact stage6_row01
  · exact stage6_row02
  · exact stage6_row03
  · exact stage6_row04
  · exact stage6_row05
  · exact stage6_row06
  · exact stage6_row07
  · exact stage6_row08
  · exact stage6_row09
  · exact stage6_row10
  · exact stage6_row11
  · exact stage6_row12
  · exact stage6_row13
  · exact stage6_row14
  · exact stage6_row15
  · exact stage6_row16
  · exact stage6_row17
  · exact stage6_row18
  · exact stage6_row19
  · exact stage6_row20
  · exact stage6_row21
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
