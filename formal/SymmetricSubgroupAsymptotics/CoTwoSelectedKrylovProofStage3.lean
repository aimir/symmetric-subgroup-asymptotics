import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovData

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
private theorem stage3_row00 :
    (m2 * m1 : M) (0 : Fin 22) = (m3 : M) (0 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row01 :
    (m2 * m1 : M) (1 : Fin 22) = (m3 : M) (1 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row02 :
    (m2 * m1 : M) (2 : Fin 22) = (m3 : M) (2 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row03 :
    (m2 * m1 : M) (3 : Fin 22) = (m3 : M) (3 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row04 :
    (m2 * m1 : M) (4 : Fin 22) = (m3 : M) (4 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row05 :
    (m2 * m1 : M) (5 : Fin 22) = (m3 : M) (5 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row06 :
    (m2 * m1 : M) (6 : Fin 22) = (m3 : M) (6 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row07 :
    (m2 * m1 : M) (7 : Fin 22) = (m3 : M) (7 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row08 :
    (m2 * m1 : M) (8 : Fin 22) = (m3 : M) (8 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row09 :
    (m2 * m1 : M) (9 : Fin 22) = (m3 : M) (9 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row10 :
    (m2 * m1 : M) (10 : Fin 22) = (m3 : M) (10 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row11 :
    (m2 * m1 : M) (11 : Fin 22) = (m3 : M) (11 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row12 :
    (m2 * m1 : M) (12 : Fin 22) = (m3 : M) (12 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row13 :
    (m2 * m1 : M) (13 : Fin 22) = (m3 : M) (13 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row14 :
    (m2 * m1 : M) (14 : Fin 22) = (m3 : M) (14 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row15 :
    (m2 * m1 : M) (15 : Fin 22) = (m3 : M) (15 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row16 :
    (m2 * m1 : M) (16 : Fin 22) = (m3 : M) (16 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row17 :
    (m2 * m1 : M) (17 : Fin 22) = (m3 : M) (17 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row18 :
    (m2 * m1 : M) (18 : Fin 22) = (m3 : M) (18 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row19 :
    (m2 * m1 : M) (19 : Fin 22) = (m3 : M) (19 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row20 :
    (m2 * m1 : M) (20 : Fin 22) = (m3 : M) (20 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage3_row21 :
    (m2 * m1 : M) (21 : Fin 22) = (m3 : M) (21 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
theorem stage3 : m2 * m1 = m3 := by
  funext i
  fin_cases i
  · exact stage3_row00
  · exact stage3_row01
  · exact stage3_row02
  · exact stage3_row03
  · exact stage3_row04
  · exact stage3_row05
  · exact stage3_row06
  · exact stage3_row07
  · exact stage3_row08
  · exact stage3_row09
  · exact stage3_row10
  · exact stage3_row11
  · exact stage3_row12
  · exact stage3_row13
  · exact stage3_row14
  · exact stage3_row15
  · exact stage3_row16
  · exact stage3_row17
  · exact stage3_row18
  · exact stage3_row19
  · exact stage3_row20
  · exact stage3_row21
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
