import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovData

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
private theorem stage4_row00 :
    (m0 * m3 : M) (0 : Fin 22) = (m4 : M) (0 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row01 :
    (m0 * m3 : M) (1 : Fin 22) = (m4 : M) (1 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row02 :
    (m0 * m3 : M) (2 : Fin 22) = (m4 : M) (2 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row03 :
    (m0 * m3 : M) (3 : Fin 22) = (m4 : M) (3 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row04 :
    (m0 * m3 : M) (4 : Fin 22) = (m4 : M) (4 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row05 :
    (m0 * m3 : M) (5 : Fin 22) = (m4 : M) (5 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row06 :
    (m0 * m3 : M) (6 : Fin 22) = (m4 : M) (6 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row07 :
    (m0 * m3 : M) (7 : Fin 22) = (m4 : M) (7 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row08 :
    (m0 * m3 : M) (8 : Fin 22) = (m4 : M) (8 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row09 :
    (m0 * m3 : M) (9 : Fin 22) = (m4 : M) (9 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row10 :
    (m0 * m3 : M) (10 : Fin 22) = (m4 : M) (10 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row11 :
    (m0 * m3 : M) (11 : Fin 22) = (m4 : M) (11 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row12 :
    (m0 * m3 : M) (12 : Fin 22) = (m4 : M) (12 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row13 :
    (m0 * m3 : M) (13 : Fin 22) = (m4 : M) (13 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row14 :
    (m0 * m3 : M) (14 : Fin 22) = (m4 : M) (14 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row15 :
    (m0 * m3 : M) (15 : Fin 22) = (m4 : M) (15 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row16 :
    (m0 * m3 : M) (16 : Fin 22) = (m4 : M) (16 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row17 :
    (m0 * m3 : M) (17 : Fin 22) = (m4 : M) (17 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row18 :
    (m0 * m3 : M) (18 : Fin 22) = (m4 : M) (18 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row19 :
    (m0 * m3 : M) (19 : Fin 22) = (m4 : M) (19 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row20 :
    (m0 * m3 : M) (20 : Fin 22) = (m4 : M) (20 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem stage4_row21 :
    (m0 * m3 : M) (21 : Fin 22) = (m4 : M) (21 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
theorem stage4 : m0 * m3 = m4 := by
  funext i
  fin_cases i
  · exact stage4_row00
  · exact stage4_row01
  · exact stage4_row02
  · exact stage4_row03
  · exact stage4_row04
  · exact stage4_row05
  · exact stage4_row06
  · exact stage4_row07
  · exact stage4_row08
  · exact stage4_row09
  · exact stage4_row10
  · exact stage4_row11
  · exact stage4_row12
  · exact stage4_row13
  · exact stage4_row14
  · exact stage4_row15
  · exact stage4_row16
  · exact stage4_row17
  · exact stage4_row18
  · exact stage4_row19
  · exact stage4_row20
  · exact stage4_row21
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
