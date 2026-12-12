import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovData

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
private theorem stage8_row00 :
    (m7 * m2 : M) (0 : Fin 22) = (m8 : M) (0 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row01 :
    (m7 * m2 : M) (1 : Fin 22) = (m8 : M) (1 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row02 :
    (m7 * m2 : M) (2 : Fin 22) = (m8 : M) (2 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row03 :
    (m7 * m2 : M) (3 : Fin 22) = (m8 : M) (3 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row04 :
    (m7 * m2 : M) (4 : Fin 22) = (m8 : M) (4 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row05 :
    (m7 * m2 : M) (5 : Fin 22) = (m8 : M) (5 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row06 :
    (m7 * m2 : M) (6 : Fin 22) = (m8 : M) (6 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row07 :
    (m7 * m2 : M) (7 : Fin 22) = (m8 : M) (7 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row08 :
    (m7 * m2 : M) (8 : Fin 22) = (m8 : M) (8 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row09 :
    (m7 * m2 : M) (9 : Fin 22) = (m8 : M) (9 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row10 :
    (m7 * m2 : M) (10 : Fin 22) = (m8 : M) (10 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row11 :
    (m7 * m2 : M) (11 : Fin 22) = (m8 : M) (11 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row12 :
    (m7 * m2 : M) (12 : Fin 22) = (m8 : M) (12 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row13 :
    (m7 * m2 : M) (13 : Fin 22) = (m8 : M) (13 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row14 :
    (m7 * m2 : M) (14 : Fin 22) = (m8 : M) (14 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row15 :
    (m7 * m2 : M) (15 : Fin 22) = (m8 : M) (15 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row16 :
    (m7 * m2 : M) (16 : Fin 22) = (m8 : M) (16 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row17 :
    (m7 * m2 : M) (17 : Fin 22) = (m8 : M) (17 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row18 :
    (m7 * m2 : M) (18 : Fin 22) = (m8 : M) (18 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row19 :
    (m7 * m2 : M) (19 : Fin 22) = (m8 : M) (19 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row20 :
    (m7 * m2 : M) (20 : Fin 22) = (m8 : M) (20 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage8_row21 :
    (m7 * m2 : M) (21 : Fin 22) = (m8 : M) (21 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
theorem stage8 : m7 * m2 = m8 := by
  funext i
  fin_cases i
  · exact stage8_row00
  · exact stage8_row01
  · exact stage8_row02
  · exact stage8_row03
  · exact stage8_row04
  · exact stage8_row05
  · exact stage8_row06
  · exact stage8_row07
  · exact stage8_row08
  · exact stage8_row09
  · exact stage8_row10
  · exact stage8_row11
  · exact stage8_row12
  · exact stage8_row13
  · exact stage8_row14
  · exact stage8_row15
  · exact stage8_row16
  · exact stage8_row17
  · exact stage8_row18
  · exact stage8_row19
  · exact stage8_row20
  · exact stage8_row21
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
