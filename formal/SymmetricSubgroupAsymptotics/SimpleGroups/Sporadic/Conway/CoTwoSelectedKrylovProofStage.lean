import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoSelectedKrylovData
section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end
