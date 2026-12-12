import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovData

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
private theorem stage7_row00 :
    (m6 * m0 : M) (0 : Fin 22) = (m7 : M) (0 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row01 :
    (m6 * m0 : M) (1 : Fin 22) = (m7 : M) (1 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row02 :
    (m6 * m0 : M) (2 : Fin 22) = (m7 : M) (2 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row03 :
    (m6 * m0 : M) (3 : Fin 22) = (m7 : M) (3 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row04 :
    (m6 * m0 : M) (4 : Fin 22) = (m7 : M) (4 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row05 :
    (m6 * m0 : M) (5 : Fin 22) = (m7 : M) (5 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row06 :
    (m6 * m0 : M) (6 : Fin 22) = (m7 : M) (6 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row07 :
    (m6 * m0 : M) (7 : Fin 22) = (m7 : M) (7 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row08 :
    (m6 * m0 : M) (8 : Fin 22) = (m7 : M) (8 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row09 :
    (m6 * m0 : M) (9 : Fin 22) = (m7 : M) (9 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row10 :
    (m6 * m0 : M) (10 : Fin 22) = (m7 : M) (10 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row11 :
    (m6 * m0 : M) (11 : Fin 22) = (m7 : M) (11 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row12 :
    (m6 * m0 : M) (12 : Fin 22) = (m7 : M) (12 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row13 :
    (m6 * m0 : M) (13 : Fin 22) = (m7 : M) (13 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row14 :
    (m6 * m0 : M) (14 : Fin 22) = (m7 : M) (14 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row15 :
    (m6 * m0 : M) (15 : Fin 22) = (m7 : M) (15 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row16 :
    (m6 * m0 : M) (16 : Fin 22) = (m7 : M) (16 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row17 :
    (m6 * m0 : M) (17 : Fin 22) = (m7 : M) (17 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row18 :
    (m6 * m0 : M) (18 : Fin 22) = (m7 : M) (18 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row19 :
    (m6 * m0 : M) (19 : Fin 22) = (m7 : M) (19 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row20 :
    (m6 * m0 : M) (20 : Fin 22) = (m7 : M) (20 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage7_row21 :
    (m6 * m0 : M) (21 : Fin 22) = (m7 : M) (21 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
theorem stage7 : m6 * m0 = m7 := by
  funext i
  fin_cases i
  · exact stage7_row00
  · exact stage7_row01
  · exact stage7_row02
  · exact stage7_row03
  · exact stage7_row04
  · exact stage7_row05
  · exact stage7_row06
  · exact stage7_row07
  · exact stage7_row08
  · exact stage7_row09
  · exact stage7_row10
  · exact stage7_row11
  · exact stage7_row12
  · exact stage7_row13
  · exact stage7_row14
  · exact stage7_row15
  · exact stage7_row16
  · exact stage7_row17
  · exact stage7_row18
  · exact stage7_row19
  · exact stage7_row20
  · exact stage7_row21
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
