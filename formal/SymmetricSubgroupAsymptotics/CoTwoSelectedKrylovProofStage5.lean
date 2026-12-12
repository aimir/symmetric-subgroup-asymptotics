import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovData

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
private theorem stage5_row00 :
    (m4 * m0 : M) (0 : Fin 22) = (m5 : M) (0 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row01 :
    (m4 * m0 : M) (1 : Fin 22) = (m5 : M) (1 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row02 :
    (m4 * m0 : M) (2 : Fin 22) = (m5 : M) (2 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row03 :
    (m4 * m0 : M) (3 : Fin 22) = (m5 : M) (3 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row04 :
    (m4 * m0 : M) (4 : Fin 22) = (m5 : M) (4 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row05 :
    (m4 * m0 : M) (5 : Fin 22) = (m5 : M) (5 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row06 :
    (m4 * m0 : M) (6 : Fin 22) = (m5 : M) (6 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row07 :
    (m4 * m0 : M) (7 : Fin 22) = (m5 : M) (7 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row08 :
    (m4 * m0 : M) (8 : Fin 22) = (m5 : M) (8 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row09 :
    (m4 * m0 : M) (9 : Fin 22) = (m5 : M) (9 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row10 :
    (m4 * m0 : M) (10 : Fin 22) = (m5 : M) (10 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row11 :
    (m4 * m0 : M) (11 : Fin 22) = (m5 : M) (11 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row12 :
    (m4 * m0 : M) (12 : Fin 22) = (m5 : M) (12 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row13 :
    (m4 * m0 : M) (13 : Fin 22) = (m5 : M) (13 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row14 :
    (m4 * m0 : M) (14 : Fin 22) = (m5 : M) (14 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row15 :
    (m4 * m0 : M) (15 : Fin 22) = (m5 : M) (15 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row16 :
    (m4 * m0 : M) (16 : Fin 22) = (m5 : M) (16 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row17 :
    (m4 * m0 : M) (17 : Fin 22) = (m5 : M) (17 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row18 :
    (m4 * m0 : M) (18 : Fin 22) = (m5 : M) (18 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row19 :
    (m4 * m0 : M) (19 : Fin 22) = (m5 : M) (19 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row20 :
    (m4 * m0 : M) (20 : Fin 22) = (m5 : M) (20 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage5_row21 :
    (m4 * m0 : M) (21 : Fin 22) = (m5 : M) (21 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
theorem stage5 : m4 * m0 = m5 := by
  funext i
  fin_cases i
  · exact stage5_row00
  · exact stage5_row01
  · exact stage5_row02
  · exact stage5_row03
  · exact stage5_row04
  · exact stage5_row05
  · exact stage5_row06
  · exact stage5_row07
  · exact stage5_row08
  · exact stage5_row09
  · exact stage5_row10
  · exact stage5_row11
  · exact stage5_row12
  · exact stage5_row13
  · exact stage5_row14
  · exact stage5_row15
  · exact stage5_row16
  · exact stage5_row17
  · exact stage5_row18
  · exact stage5_row19
  · exact stage5_row20
  · exact stage5_row21
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
