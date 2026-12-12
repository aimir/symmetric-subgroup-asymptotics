import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovData

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
private theorem stage2_row00 :
    (m1 * m1 : M) (0 : Fin 22) = (m2 : M) (0 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row01 :
    (m1 * m1 : M) (1 : Fin 22) = (m2 : M) (1 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row02 :
    (m1 * m1 : M) (2 : Fin 22) = (m2 : M) (2 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row03 :
    (m1 * m1 : M) (3 : Fin 22) = (m2 : M) (3 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row04 :
    (m1 * m1 : M) (4 : Fin 22) = (m2 : M) (4 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row05 :
    (m1 * m1 : M) (5 : Fin 22) = (m2 : M) (5 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row06 :
    (m1 * m1 : M) (6 : Fin 22) = (m2 : M) (6 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row07 :
    (m1 * m1 : M) (7 : Fin 22) = (m2 : M) (7 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row08 :
    (m1 * m1 : M) (8 : Fin 22) = (m2 : M) (8 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row09 :
    (m1 * m1 : M) (9 : Fin 22) = (m2 : M) (9 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row10 :
    (m1 * m1 : M) (10 : Fin 22) = (m2 : M) (10 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row11 :
    (m1 * m1 : M) (11 : Fin 22) = (m2 : M) (11 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row12 :
    (m1 * m1 : M) (12 : Fin 22) = (m2 : M) (12 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row13 :
    (m1 * m1 : M) (13 : Fin 22) = (m2 : M) (13 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row14 :
    (m1 * m1 : M) (14 : Fin 22) = (m2 : M) (14 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row15 :
    (m1 * m1 : M) (15 : Fin 22) = (m2 : M) (15 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row16 :
    (m1 * m1 : M) (16 : Fin 22) = (m2 : M) (16 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row17 :
    (m1 * m1 : M) (17 : Fin 22) = (m2 : M) (17 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row18 :
    (m1 * m1 : M) (18 : Fin 22) = (m2 : M) (18 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row19 :
    (m1 * m1 : M) (19 : Fin 22) = (m2 : M) (19 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row20 :
    (m1 * m1 : M) (20 : Fin 22) = (m2 : M) (20 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage2_row21 :
    (m1 * m1 : M) (21 : Fin 22) = (m2 : M) (21 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
theorem stage2 : m1 * m1 = m2 := by
  funext i
  fin_cases i
  · exact stage2_row00
  · exact stage2_row01
  · exact stage2_row02
  · exact stage2_row03
  · exact stage2_row04
  · exact stage2_row05
  · exact stage2_row06
  · exact stage2_row07
  · exact stage2_row08
  · exact stage2_row09
  · exact stage2_row10
  · exact stage2_row11
  · exact stage2_row12
  · exact stage2_row13
  · exact stage2_row14
  · exact stage2_row15
  · exact stage2_row16
  · exact stage2_row17
  · exact stage2_row18
  · exact stage2_row19
  · exact stage2_row20
  · exact stage2_row21
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
