import SymmetricSubgroupAsymptotics.Binary.BinarySplitRegular46ParityZeroStabilizerCountData
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightOriginalRowActions
import SymmetricSubgroupAsymptotics.Binary.BinarySplitRegular46FullConstantOriginalRows
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_1 : Fin 3 → Fin 128 := ![0,16,32]

private theorem sep_1_0_1 :
    rowAction (orbitRows_code_1 0) (sectionMap (binaryVectorOfMask 8 1)) -
      rowAction (orbitRows_code_1 1) (sectionMap (binaryVectorOfMask 8 1)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_1_0_2 :
    rowAction (orbitRows_code_1 0) (sectionMap (binaryVectorOfMask 8 1)) -
      rowAction (orbitRows_code_1 2) (sectionMap (binaryVectorOfMask 8 1)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_1_1_2 :
    rowAction (orbitRows_code_1 1) (sectionMap (binaryVectorOfMask 8 1)) -
      rowAction (orbitRows_code_1 2) (sectionMap (binaryVectorOfMask 8 1)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_1 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_1 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_1 i) (sectionMap (binaryVectorOfMask 8 1)) -
      rowAction (orbitRows_code_1 j) (sectionMap (binaryVectorOfMask 8 1)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_1_0_1
  · exact sep_1_0_2
  · exact reverse_sep_1 _ _ sep_1_0_1
  · exact False.elim (hij rfl)
  · exact sep_1_1_2
  · exact reverse_sep_1 _ _ sep_1_0_2
  · exact reverse_sep_1 _ _ sep_1_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_1 (i : Fin 3) :
    topPermutation (orbitRows_code_1 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_1 (i : Fin 3) :
    destinationOffset (orbitRows_code_1 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_2 : Fin 3 → Fin 128 := ![0,1,16]

private theorem sep_2_0_1 :
    rowAction (orbitRows_code_2 0) (sectionMap (binaryVectorOfMask 8 2)) -
      rowAction (orbitRows_code_2 1) (sectionMap (binaryVectorOfMask 8 2)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_2_0_2 :
    rowAction (orbitRows_code_2 0) (sectionMap (binaryVectorOfMask 8 2)) -
      rowAction (orbitRows_code_2 2) (sectionMap (binaryVectorOfMask 8 2)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_2_1_2 :
    rowAction (orbitRows_code_2 1) (sectionMap (binaryVectorOfMask 8 2)) -
      rowAction (orbitRows_code_2 2) (sectionMap (binaryVectorOfMask 8 2)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_2 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_2 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_2 i) (sectionMap (binaryVectorOfMask 8 2)) -
      rowAction (orbitRows_code_2 j) (sectionMap (binaryVectorOfMask 8 2)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_2_0_1
  · exact sep_2_0_2
  · exact reverse_sep_2 _ _ sep_2_0_1
  · exact False.elim (hij rfl)
  · exact sep_2_1_2
  · exact reverse_sep_2 _ _ sep_2_0_2
  · exact reverse_sep_2 _ _ sep_2_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_2 (i : Fin 3) :
    topPermutation (orbitRows_code_2 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_2 (i : Fin 3) :
    destinationOffset (orbitRows_code_2 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_3 : Fin 3 → Fin 128 := ![0,1,16]

private theorem sep_3_0_1 :
    rowAction (orbitRows_code_3 0) (sectionMap (binaryVectorOfMask 8 3)) -
      rowAction (orbitRows_code_3 1) (sectionMap (binaryVectorOfMask 8 3)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_3_0_2 :
    rowAction (orbitRows_code_3 0) (sectionMap (binaryVectorOfMask 8 3)) -
      rowAction (orbitRows_code_3 2) (sectionMap (binaryVectorOfMask 8 3)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_3_1_2 :
    rowAction (orbitRows_code_3 1) (sectionMap (binaryVectorOfMask 8 3)) -
      rowAction (orbitRows_code_3 2) (sectionMap (binaryVectorOfMask 8 3)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_3 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_3 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_3 i) (sectionMap (binaryVectorOfMask 8 3)) -
      rowAction (orbitRows_code_3 j) (sectionMap (binaryVectorOfMask 8 3)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_3_0_1
  · exact sep_3_0_2
  · exact reverse_sep_3 _ _ sep_3_0_1
  · exact False.elim (hij rfl)
  · exact sep_3_1_2
  · exact reverse_sep_3 _ _ sep_3_0_2
  · exact reverse_sep_3 _ _ sep_3_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_3 (i : Fin 3) :
    topPermutation (orbitRows_code_3 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_3 (i : Fin 3) :
    destinationOffset (orbitRows_code_3 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_4 : Fin 3 → Fin 128 := ![0,1,16]

private theorem sep_4_0_1 :
    rowAction (orbitRows_code_4 0) (sectionMap (binaryVectorOfMask 8 4)) -
      rowAction (orbitRows_code_4 1) (sectionMap (binaryVectorOfMask 8 4)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_4_0_2 :
    rowAction (orbitRows_code_4 0) (sectionMap (binaryVectorOfMask 8 4)) -
      rowAction (orbitRows_code_4 2) (sectionMap (binaryVectorOfMask 8 4)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_4_1_2 :
    rowAction (orbitRows_code_4 1) (sectionMap (binaryVectorOfMask 8 4)) -
      rowAction (orbitRows_code_4 2) (sectionMap (binaryVectorOfMask 8 4)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_4 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_4 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_4 i) (sectionMap (binaryVectorOfMask 8 4)) -
      rowAction (orbitRows_code_4 j) (sectionMap (binaryVectorOfMask 8 4)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_4_0_1
  · exact sep_4_0_2
  · exact reverse_sep_4 _ _ sep_4_0_1
  · exact False.elim (hij rfl)
  · exact sep_4_1_2
  · exact reverse_sep_4 _ _ sep_4_0_2
  · exact reverse_sep_4 _ _ sep_4_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_4 (i : Fin 3) :
    topPermutation (orbitRows_code_4 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_4 (i : Fin 3) :
    destinationOffset (orbitRows_code_4 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_5 : Fin 3 → Fin 128 := ![0,1,16]

private theorem sep_5_0_1 :
    rowAction (orbitRows_code_5 0) (sectionMap (binaryVectorOfMask 8 5)) -
      rowAction (orbitRows_code_5 1) (sectionMap (binaryVectorOfMask 8 5)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_5_0_2 :
    rowAction (orbitRows_code_5 0) (sectionMap (binaryVectorOfMask 8 5)) -
      rowAction (orbitRows_code_5 2) (sectionMap (binaryVectorOfMask 8 5)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_5_1_2 :
    rowAction (orbitRows_code_5 1) (sectionMap (binaryVectorOfMask 8 5)) -
      rowAction (orbitRows_code_5 2) (sectionMap (binaryVectorOfMask 8 5)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_5 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_5 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_5 i) (sectionMap (binaryVectorOfMask 8 5)) -
      rowAction (orbitRows_code_5 j) (sectionMap (binaryVectorOfMask 8 5)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_5_0_1
  · exact sep_5_0_2
  · exact reverse_sep_5 _ _ sep_5_0_1
  · exact False.elim (hij rfl)
  · exact sep_5_1_2
  · exact reverse_sep_5 _ _ sep_5_0_2
  · exact reverse_sep_5 _ _ sep_5_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_5 (i : Fin 3) :
    topPermutation (orbitRows_code_5 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_5 (i : Fin 3) :
    destinationOffset (orbitRows_code_5 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_6 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_6_0_1 :
    rowAction (orbitRows_code_6 0) (sectionMap (binaryVectorOfMask 8 6)) -
      rowAction (orbitRows_code_6 1) (sectionMap (binaryVectorOfMask 8 6)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_6_0_2 :
    rowAction (orbitRows_code_6 0) (sectionMap (binaryVectorOfMask 8 6)) -
      rowAction (orbitRows_code_6 2) (sectionMap (binaryVectorOfMask 8 6)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_6_1_2 :
    rowAction (orbitRows_code_6 1) (sectionMap (binaryVectorOfMask 8 6)) -
      rowAction (orbitRows_code_6 2) (sectionMap (binaryVectorOfMask 8 6)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_6 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_6 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_6 i) (sectionMap (binaryVectorOfMask 8 6)) -
      rowAction (orbitRows_code_6 j) (sectionMap (binaryVectorOfMask 8 6)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_6_0_1
  · exact sep_6_0_2
  · exact reverse_sep_6 _ _ sep_6_0_1
  · exact False.elim (hij rfl)
  · exact sep_6_1_2
  · exact reverse_sep_6 _ _ sep_6_0_2
  · exact reverse_sep_6 _ _ sep_6_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_6 (i : Fin 3) :
    topPermutation (orbitRows_code_6 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_6 (i : Fin 3) :
    destinationOffset (orbitRows_code_6 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_7 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_7_0_1 :
    rowAction (orbitRows_code_7 0) (sectionMap (binaryVectorOfMask 8 7)) -
      rowAction (orbitRows_code_7 1) (sectionMap (binaryVectorOfMask 8 7)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_7_0_2 :
    rowAction (orbitRows_code_7 0) (sectionMap (binaryVectorOfMask 8 7)) -
      rowAction (orbitRows_code_7 2) (sectionMap (binaryVectorOfMask 8 7)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_7_1_2 :
    rowAction (orbitRows_code_7 1) (sectionMap (binaryVectorOfMask 8 7)) -
      rowAction (orbitRows_code_7 2) (sectionMap (binaryVectorOfMask 8 7)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_7 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_7 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_7 i) (sectionMap (binaryVectorOfMask 8 7)) -
      rowAction (orbitRows_code_7 j) (sectionMap (binaryVectorOfMask 8 7)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_7_0_1
  · exact sep_7_0_2
  · exact reverse_sep_7 _ _ sep_7_0_1
  · exact False.elim (hij rfl)
  · exact sep_7_1_2
  · exact reverse_sep_7 _ _ sep_7_0_2
  · exact reverse_sep_7 _ _ sep_7_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_7 (i : Fin 3) :
    topPermutation (orbitRows_code_7 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_7 (i : Fin 3) :
    destinationOffset (orbitRows_code_7 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_8 : Fin 3 → Fin 128 := ![0,1,16]

private theorem sep_8_0_1 :
    rowAction (orbitRows_code_8 0) (sectionMap (binaryVectorOfMask 8 8)) -
      rowAction (orbitRows_code_8 1) (sectionMap (binaryVectorOfMask 8 8)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_8_0_2 :
    rowAction (orbitRows_code_8 0) (sectionMap (binaryVectorOfMask 8 8)) -
      rowAction (orbitRows_code_8 2) (sectionMap (binaryVectorOfMask 8 8)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_8_1_2 :
    rowAction (orbitRows_code_8 1) (sectionMap (binaryVectorOfMask 8 8)) -
      rowAction (orbitRows_code_8 2) (sectionMap (binaryVectorOfMask 8 8)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_8 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_8 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_8 i) (sectionMap (binaryVectorOfMask 8 8)) -
      rowAction (orbitRows_code_8 j) (sectionMap (binaryVectorOfMask 8 8)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_8_0_1
  · exact sep_8_0_2
  · exact reverse_sep_8 _ _ sep_8_0_1
  · exact False.elim (hij rfl)
  · exact sep_8_1_2
  · exact reverse_sep_8 _ _ sep_8_0_2
  · exact reverse_sep_8 _ _ sep_8_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_8 (i : Fin 3) :
    topPermutation (orbitRows_code_8 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_8 (i : Fin 3) :
    destinationOffset (orbitRows_code_8 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_9 : Fin 3 → Fin 128 := ![0,1,16]

private theorem sep_9_0_1 :
    rowAction (orbitRows_code_9 0) (sectionMap (binaryVectorOfMask 8 9)) -
      rowAction (orbitRows_code_9 1) (sectionMap (binaryVectorOfMask 8 9)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_9_0_2 :
    rowAction (orbitRows_code_9 0) (sectionMap (binaryVectorOfMask 8 9)) -
      rowAction (orbitRows_code_9 2) (sectionMap (binaryVectorOfMask 8 9)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_9_1_2 :
    rowAction (orbitRows_code_9 1) (sectionMap (binaryVectorOfMask 8 9)) -
      rowAction (orbitRows_code_9 2) (sectionMap (binaryVectorOfMask 8 9)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_9 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_9 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_9 i) (sectionMap (binaryVectorOfMask 8 9)) -
      rowAction (orbitRows_code_9 j) (sectionMap (binaryVectorOfMask 8 9)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_9_0_1
  · exact sep_9_0_2
  · exact reverse_sep_9 _ _ sep_9_0_1
  · exact False.elim (hij rfl)
  · exact sep_9_1_2
  · exact reverse_sep_9 _ _ sep_9_0_2
  · exact reverse_sep_9 _ _ sep_9_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_9 (i : Fin 3) :
    topPermutation (orbitRows_code_9 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_9 (i : Fin 3) :
    destinationOffset (orbitRows_code_9 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_10 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_10_0_1 :
    rowAction (orbitRows_code_10 0) (sectionMap (binaryVectorOfMask 8 10)) -
      rowAction (orbitRows_code_10 1) (sectionMap (binaryVectorOfMask 8 10)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_10_0_2 :
    rowAction (orbitRows_code_10 0) (sectionMap (binaryVectorOfMask 8 10)) -
      rowAction (orbitRows_code_10 2) (sectionMap (binaryVectorOfMask 8 10)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_10_1_2 :
    rowAction (orbitRows_code_10 1) (sectionMap (binaryVectorOfMask 8 10)) -
      rowAction (orbitRows_code_10 2) (sectionMap (binaryVectorOfMask 8 10)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_10 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_10 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_10 i) (sectionMap (binaryVectorOfMask 8 10)) -
      rowAction (orbitRows_code_10 j) (sectionMap (binaryVectorOfMask 8 10)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_10_0_1
  · exact sep_10_0_2
  · exact reverse_sep_10 _ _ sep_10_0_1
  · exact False.elim (hij rfl)
  · exact sep_10_1_2
  · exact reverse_sep_10 _ _ sep_10_0_2
  · exact reverse_sep_10 _ _ sep_10_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_10 (i : Fin 3) :
    topPermutation (orbitRows_code_10 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_10 (i : Fin 3) :
    destinationOffset (orbitRows_code_10 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_11 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_11_0_1 :
    rowAction (orbitRows_code_11 0) (sectionMap (binaryVectorOfMask 8 11)) -
      rowAction (orbitRows_code_11 1) (sectionMap (binaryVectorOfMask 8 11)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_11_0_2 :
    rowAction (orbitRows_code_11 0) (sectionMap (binaryVectorOfMask 8 11)) -
      rowAction (orbitRows_code_11 2) (sectionMap (binaryVectorOfMask 8 11)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_11_1_2 :
    rowAction (orbitRows_code_11 1) (sectionMap (binaryVectorOfMask 8 11)) -
      rowAction (orbitRows_code_11 2) (sectionMap (binaryVectorOfMask 8 11)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_11 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_11 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_11 i) (sectionMap (binaryVectorOfMask 8 11)) -
      rowAction (orbitRows_code_11 j) (sectionMap (binaryVectorOfMask 8 11)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_11_0_1
  · exact sep_11_0_2
  · exact reverse_sep_11 _ _ sep_11_0_1
  · exact False.elim (hij rfl)
  · exact sep_11_1_2
  · exact reverse_sep_11 _ _ sep_11_0_2
  · exact reverse_sep_11 _ _ sep_11_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_11 (i : Fin 3) :
    topPermutation (orbitRows_code_11 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_11 (i : Fin 3) :
    destinationOffset (orbitRows_code_11 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_12 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_12_0_1 :
    rowAction (orbitRows_code_12 0) (sectionMap (binaryVectorOfMask 8 12)) -
      rowAction (orbitRows_code_12 1) (sectionMap (binaryVectorOfMask 8 12)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_12_0_2 :
    rowAction (orbitRows_code_12 0) (sectionMap (binaryVectorOfMask 8 12)) -
      rowAction (orbitRows_code_12 2) (sectionMap (binaryVectorOfMask 8 12)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_12_1_2 :
    rowAction (orbitRows_code_12 1) (sectionMap (binaryVectorOfMask 8 12)) -
      rowAction (orbitRows_code_12 2) (sectionMap (binaryVectorOfMask 8 12)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_12 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_12 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_12 i) (sectionMap (binaryVectorOfMask 8 12)) -
      rowAction (orbitRows_code_12 j) (sectionMap (binaryVectorOfMask 8 12)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_12_0_1
  · exact sep_12_0_2
  · exact reverse_sep_12 _ _ sep_12_0_1
  · exact False.elim (hij rfl)
  · exact sep_12_1_2
  · exact reverse_sep_12 _ _ sep_12_0_2
  · exact reverse_sep_12 _ _ sep_12_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_12 (i : Fin 3) :
    topPermutation (orbitRows_code_12 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_12 (i : Fin 3) :
    destinationOffset (orbitRows_code_12 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_13 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_13_0_1 :
    rowAction (orbitRows_code_13 0) (sectionMap (binaryVectorOfMask 8 13)) -
      rowAction (orbitRows_code_13 1) (sectionMap (binaryVectorOfMask 8 13)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_13_0_2 :
    rowAction (orbitRows_code_13 0) (sectionMap (binaryVectorOfMask 8 13)) -
      rowAction (orbitRows_code_13 2) (sectionMap (binaryVectorOfMask 8 13)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_13_1_2 :
    rowAction (orbitRows_code_13 1) (sectionMap (binaryVectorOfMask 8 13)) -
      rowAction (orbitRows_code_13 2) (sectionMap (binaryVectorOfMask 8 13)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_13 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_13 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_13 i) (sectionMap (binaryVectorOfMask 8 13)) -
      rowAction (orbitRows_code_13 j) (sectionMap (binaryVectorOfMask 8 13)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_13_0_1
  · exact sep_13_0_2
  · exact reverse_sep_13 _ _ sep_13_0_1
  · exact False.elim (hij rfl)
  · exact sep_13_1_2
  · exact reverse_sep_13 _ _ sep_13_0_2
  · exact reverse_sep_13 _ _ sep_13_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_13 (i : Fin 3) :
    topPermutation (orbitRows_code_13 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_13 (i : Fin 3) :
    destinationOffset (orbitRows_code_13 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_14 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_14_0_1 :
    rowAction (orbitRows_code_14 0) (sectionMap (binaryVectorOfMask 8 14)) -
      rowAction (orbitRows_code_14 1) (sectionMap (binaryVectorOfMask 8 14)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_14_0_2 :
    rowAction (orbitRows_code_14 0) (sectionMap (binaryVectorOfMask 8 14)) -
      rowAction (orbitRows_code_14 2) (sectionMap (binaryVectorOfMask 8 14)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_14_1_2 :
    rowAction (orbitRows_code_14 1) (sectionMap (binaryVectorOfMask 8 14)) -
      rowAction (orbitRows_code_14 2) (sectionMap (binaryVectorOfMask 8 14)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_14 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_14 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_14 i) (sectionMap (binaryVectorOfMask 8 14)) -
      rowAction (orbitRows_code_14 j) (sectionMap (binaryVectorOfMask 8 14)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_14_0_1
  · exact sep_14_0_2
  · exact reverse_sep_14 _ _ sep_14_0_1
  · exact False.elim (hij rfl)
  · exact sep_14_1_2
  · exact reverse_sep_14 _ _ sep_14_0_2
  · exact reverse_sep_14 _ _ sep_14_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_14 (i : Fin 3) :
    topPermutation (orbitRows_code_14 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_14 (i : Fin 3) :
    destinationOffset (orbitRows_code_14 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_15 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_15_0_1 :
    rowAction (orbitRows_code_15 0) (sectionMap (binaryVectorOfMask 8 15)) -
      rowAction (orbitRows_code_15 1) (sectionMap (binaryVectorOfMask 8 15)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_15_0_2 :
    rowAction (orbitRows_code_15 0) (sectionMap (binaryVectorOfMask 8 15)) -
      rowAction (orbitRows_code_15 2) (sectionMap (binaryVectorOfMask 8 15)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_15_1_2 :
    rowAction (orbitRows_code_15 1) (sectionMap (binaryVectorOfMask 8 15)) -
      rowAction (orbitRows_code_15 2) (sectionMap (binaryVectorOfMask 8 15)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_15 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_15 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_15 i) (sectionMap (binaryVectorOfMask 8 15)) -
      rowAction (orbitRows_code_15 j) (sectionMap (binaryVectorOfMask 8 15)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_15_0_1
  · exact sep_15_0_2
  · exact reverse_sep_15 _ _ sep_15_0_1
  · exact False.elim (hij rfl)
  · exact sep_15_1_2
  · exact reverse_sep_15 _ _ sep_15_0_2
  · exact reverse_sep_15 _ _ sep_15_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_15 (i : Fin 3) :
    topPermutation (orbitRows_code_15 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_15 (i : Fin 3) :
    destinationOffset (orbitRows_code_15 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_16 : Fin 3 → Fin 128 := ![0,2,16]

private theorem sep_16_0_1 :
    rowAction (orbitRows_code_16 0) (sectionMap (binaryVectorOfMask 8 16)) -
      rowAction (orbitRows_code_16 1) (sectionMap (binaryVectorOfMask 8 16)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_16_0_2 :
    rowAction (orbitRows_code_16 0) (sectionMap (binaryVectorOfMask 8 16)) -
      rowAction (orbitRows_code_16 2) (sectionMap (binaryVectorOfMask 8 16)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_16_1_2 :
    rowAction (orbitRows_code_16 1) (sectionMap (binaryVectorOfMask 8 16)) -
      rowAction (orbitRows_code_16 2) (sectionMap (binaryVectorOfMask 8 16)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_16 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_16 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_16 i) (sectionMap (binaryVectorOfMask 8 16)) -
      rowAction (orbitRows_code_16 j) (sectionMap (binaryVectorOfMask 8 16)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_16_0_1
  · exact sep_16_0_2
  · exact reverse_sep_16 _ _ sep_16_0_1
  · exact False.elim (hij rfl)
  · exact sep_16_1_2
  · exact reverse_sep_16 _ _ sep_16_0_2
  · exact reverse_sep_16 _ _ sep_16_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_16 (i : Fin 3) :
    topPermutation (orbitRows_code_16 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_16 (i : Fin 3) :
    destinationOffset (orbitRows_code_16 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_17 : Fin 3 → Fin 128 := ![0,2,16]

private theorem sep_17_0_1 :
    rowAction (orbitRows_code_17 0) (sectionMap (binaryVectorOfMask 8 17)) -
      rowAction (orbitRows_code_17 1) (sectionMap (binaryVectorOfMask 8 17)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_17_0_2 :
    rowAction (orbitRows_code_17 0) (sectionMap (binaryVectorOfMask 8 17)) -
      rowAction (orbitRows_code_17 2) (sectionMap (binaryVectorOfMask 8 17)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_17_1_2 :
    rowAction (orbitRows_code_17 1) (sectionMap (binaryVectorOfMask 8 17)) -
      rowAction (orbitRows_code_17 2) (sectionMap (binaryVectorOfMask 8 17)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_17 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_17 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_17 i) (sectionMap (binaryVectorOfMask 8 17)) -
      rowAction (orbitRows_code_17 j) (sectionMap (binaryVectorOfMask 8 17)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_17_0_1
  · exact sep_17_0_2
  · exact reverse_sep_17 _ _ sep_17_0_1
  · exact False.elim (hij rfl)
  · exact sep_17_1_2
  · exact reverse_sep_17 _ _ sep_17_0_2
  · exact reverse_sep_17 _ _ sep_17_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_17 (i : Fin 3) :
    topPermutation (orbitRows_code_17 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_17 (i : Fin 3) :
    destinationOffset (orbitRows_code_17 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_18 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_18_0_1 :
    rowAction (orbitRows_code_18 0) (sectionMap (binaryVectorOfMask 8 18)) -
      rowAction (orbitRows_code_18 1) (sectionMap (binaryVectorOfMask 8 18)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_18_0_2 :
    rowAction (orbitRows_code_18 0) (sectionMap (binaryVectorOfMask 8 18)) -
      rowAction (orbitRows_code_18 2) (sectionMap (binaryVectorOfMask 8 18)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_18_1_2 :
    rowAction (orbitRows_code_18 1) (sectionMap (binaryVectorOfMask 8 18)) -
      rowAction (orbitRows_code_18 2) (sectionMap (binaryVectorOfMask 8 18)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_18 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_18 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_18 i) (sectionMap (binaryVectorOfMask 8 18)) -
      rowAction (orbitRows_code_18 j) (sectionMap (binaryVectorOfMask 8 18)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_18_0_1
  · exact sep_18_0_2
  · exact reverse_sep_18 _ _ sep_18_0_1
  · exact False.elim (hij rfl)
  · exact sep_18_1_2
  · exact reverse_sep_18 _ _ sep_18_0_2
  · exact reverse_sep_18 _ _ sep_18_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_18 (i : Fin 3) :
    topPermutation (orbitRows_code_18 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_18 (i : Fin 3) :
    destinationOffset (orbitRows_code_18 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_19 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_19_0_1 :
    rowAction (orbitRows_code_19 0) (sectionMap (binaryVectorOfMask 8 19)) -
      rowAction (orbitRows_code_19 1) (sectionMap (binaryVectorOfMask 8 19)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_19_0_2 :
    rowAction (orbitRows_code_19 0) (sectionMap (binaryVectorOfMask 8 19)) -
      rowAction (orbitRows_code_19 2) (sectionMap (binaryVectorOfMask 8 19)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_19_1_2 :
    rowAction (orbitRows_code_19 1) (sectionMap (binaryVectorOfMask 8 19)) -
      rowAction (orbitRows_code_19 2) (sectionMap (binaryVectorOfMask 8 19)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_19 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_19 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_19 i) (sectionMap (binaryVectorOfMask 8 19)) -
      rowAction (orbitRows_code_19 j) (sectionMap (binaryVectorOfMask 8 19)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_19_0_1
  · exact sep_19_0_2
  · exact reverse_sep_19 _ _ sep_19_0_1
  · exact False.elim (hij rfl)
  · exact sep_19_1_2
  · exact reverse_sep_19 _ _ sep_19_0_2
  · exact reverse_sep_19 _ _ sep_19_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_19 (i : Fin 3) :
    topPermutation (orbitRows_code_19 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_19 (i : Fin 3) :
    destinationOffset (orbitRows_code_19 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_20 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_20_0_1 :
    rowAction (orbitRows_code_20 0) (sectionMap (binaryVectorOfMask 8 20)) -
      rowAction (orbitRows_code_20 1) (sectionMap (binaryVectorOfMask 8 20)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_20_0_2 :
    rowAction (orbitRows_code_20 0) (sectionMap (binaryVectorOfMask 8 20)) -
      rowAction (orbitRows_code_20 2) (sectionMap (binaryVectorOfMask 8 20)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_20_1_2 :
    rowAction (orbitRows_code_20 1) (sectionMap (binaryVectorOfMask 8 20)) -
      rowAction (orbitRows_code_20 2) (sectionMap (binaryVectorOfMask 8 20)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_20 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_20 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_20 i) (sectionMap (binaryVectorOfMask 8 20)) -
      rowAction (orbitRows_code_20 j) (sectionMap (binaryVectorOfMask 8 20)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_20_0_1
  · exact sep_20_0_2
  · exact reverse_sep_20 _ _ sep_20_0_1
  · exact False.elim (hij rfl)
  · exact sep_20_1_2
  · exact reverse_sep_20 _ _ sep_20_0_2
  · exact reverse_sep_20 _ _ sep_20_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_20 (i : Fin 3) :
    topPermutation (orbitRows_code_20 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_20 (i : Fin 3) :
    destinationOffset (orbitRows_code_20 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_21 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_21_0_1 :
    rowAction (orbitRows_code_21 0) (sectionMap (binaryVectorOfMask 8 21)) -
      rowAction (orbitRows_code_21 1) (sectionMap (binaryVectorOfMask 8 21)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_21_0_2 :
    rowAction (orbitRows_code_21 0) (sectionMap (binaryVectorOfMask 8 21)) -
      rowAction (orbitRows_code_21 2) (sectionMap (binaryVectorOfMask 8 21)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_21_1_2 :
    rowAction (orbitRows_code_21 1) (sectionMap (binaryVectorOfMask 8 21)) -
      rowAction (orbitRows_code_21 2) (sectionMap (binaryVectorOfMask 8 21)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_21 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_21 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_21 i) (sectionMap (binaryVectorOfMask 8 21)) -
      rowAction (orbitRows_code_21 j) (sectionMap (binaryVectorOfMask 8 21)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_21_0_1
  · exact sep_21_0_2
  · exact reverse_sep_21 _ _ sep_21_0_1
  · exact False.elim (hij rfl)
  · exact sep_21_1_2
  · exact reverse_sep_21 _ _ sep_21_0_2
  · exact reverse_sep_21 _ _ sep_21_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_21 (i : Fin 3) :
    topPermutation (orbitRows_code_21 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_21 (i : Fin 3) :
    destinationOffset (orbitRows_code_21 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_22 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_22_0_1 :
    rowAction (orbitRows_code_22 0) (sectionMap (binaryVectorOfMask 8 22)) -
      rowAction (orbitRows_code_22 1) (sectionMap (binaryVectorOfMask 8 22)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_22_0_2 :
    rowAction (orbitRows_code_22 0) (sectionMap (binaryVectorOfMask 8 22)) -
      rowAction (orbitRows_code_22 2) (sectionMap (binaryVectorOfMask 8 22)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_22_1_2 :
    rowAction (orbitRows_code_22 1) (sectionMap (binaryVectorOfMask 8 22)) -
      rowAction (orbitRows_code_22 2) (sectionMap (binaryVectorOfMask 8 22)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_22 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_22 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_22 i) (sectionMap (binaryVectorOfMask 8 22)) -
      rowAction (orbitRows_code_22 j) (sectionMap (binaryVectorOfMask 8 22)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_22_0_1
  · exact sep_22_0_2
  · exact reverse_sep_22 _ _ sep_22_0_1
  · exact False.elim (hij rfl)
  · exact sep_22_1_2
  · exact reverse_sep_22 _ _ sep_22_0_2
  · exact reverse_sep_22 _ _ sep_22_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_22 (i : Fin 3) :
    topPermutation (orbitRows_code_22 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_22 (i : Fin 3) :
    destinationOffset (orbitRows_code_22 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_23 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_23_0_1 :
    rowAction (orbitRows_code_23 0) (sectionMap (binaryVectorOfMask 8 23)) -
      rowAction (orbitRows_code_23 1) (sectionMap (binaryVectorOfMask 8 23)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_23_0_2 :
    rowAction (orbitRows_code_23 0) (sectionMap (binaryVectorOfMask 8 23)) -
      rowAction (orbitRows_code_23 2) (sectionMap (binaryVectorOfMask 8 23)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_23_1_2 :
    rowAction (orbitRows_code_23 1) (sectionMap (binaryVectorOfMask 8 23)) -
      rowAction (orbitRows_code_23 2) (sectionMap (binaryVectorOfMask 8 23)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_23 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_23 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_23 i) (sectionMap (binaryVectorOfMask 8 23)) -
      rowAction (orbitRows_code_23 j) (sectionMap (binaryVectorOfMask 8 23)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_23_0_1
  · exact sep_23_0_2
  · exact reverse_sep_23 _ _ sep_23_0_1
  · exact False.elim (hij rfl)
  · exact sep_23_1_2
  · exact reverse_sep_23 _ _ sep_23_0_2
  · exact reverse_sep_23 _ _ sep_23_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_23 (i : Fin 3) :
    topPermutation (orbitRows_code_23 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_23 (i : Fin 3) :
    destinationOffset (orbitRows_code_23 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_24 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_24_0_1 :
    rowAction (orbitRows_code_24 0) (sectionMap (binaryVectorOfMask 8 24)) -
      rowAction (orbitRows_code_24 1) (sectionMap (binaryVectorOfMask 8 24)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_24_0_2 :
    rowAction (orbitRows_code_24 0) (sectionMap (binaryVectorOfMask 8 24)) -
      rowAction (orbitRows_code_24 2) (sectionMap (binaryVectorOfMask 8 24)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_24_1_2 :
    rowAction (orbitRows_code_24 1) (sectionMap (binaryVectorOfMask 8 24)) -
      rowAction (orbitRows_code_24 2) (sectionMap (binaryVectorOfMask 8 24)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_24 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_24 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_24 i) (sectionMap (binaryVectorOfMask 8 24)) -
      rowAction (orbitRows_code_24 j) (sectionMap (binaryVectorOfMask 8 24)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_24_0_1
  · exact sep_24_0_2
  · exact reverse_sep_24 _ _ sep_24_0_1
  · exact False.elim (hij rfl)
  · exact sep_24_1_2
  · exact reverse_sep_24 _ _ sep_24_0_2
  · exact reverse_sep_24 _ _ sep_24_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_24 (i : Fin 3) :
    topPermutation (orbitRows_code_24 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_24 (i : Fin 3) :
    destinationOffset (orbitRows_code_24 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_25 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_25_0_1 :
    rowAction (orbitRows_code_25 0) (sectionMap (binaryVectorOfMask 8 25)) -
      rowAction (orbitRows_code_25 1) (sectionMap (binaryVectorOfMask 8 25)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_25_0_2 :
    rowAction (orbitRows_code_25 0) (sectionMap (binaryVectorOfMask 8 25)) -
      rowAction (orbitRows_code_25 2) (sectionMap (binaryVectorOfMask 8 25)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_25_1_2 :
    rowAction (orbitRows_code_25 1) (sectionMap (binaryVectorOfMask 8 25)) -
      rowAction (orbitRows_code_25 2) (sectionMap (binaryVectorOfMask 8 25)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_25 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_25 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_25 i) (sectionMap (binaryVectorOfMask 8 25)) -
      rowAction (orbitRows_code_25 j) (sectionMap (binaryVectorOfMask 8 25)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_25_0_1
  · exact sep_25_0_2
  · exact reverse_sep_25 _ _ sep_25_0_1
  · exact False.elim (hij rfl)
  · exact sep_25_1_2
  · exact reverse_sep_25 _ _ sep_25_0_2
  · exact reverse_sep_25 _ _ sep_25_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_25 (i : Fin 3) :
    topPermutation (orbitRows_code_25 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_25 (i : Fin 3) :
    destinationOffset (orbitRows_code_25 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_26 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_26_0_1 :
    rowAction (orbitRows_code_26 0) (sectionMap (binaryVectorOfMask 8 26)) -
      rowAction (orbitRows_code_26 1) (sectionMap (binaryVectorOfMask 8 26)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_26_0_2 :
    rowAction (orbitRows_code_26 0) (sectionMap (binaryVectorOfMask 8 26)) -
      rowAction (orbitRows_code_26 2) (sectionMap (binaryVectorOfMask 8 26)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_26_1_2 :
    rowAction (orbitRows_code_26 1) (sectionMap (binaryVectorOfMask 8 26)) -
      rowAction (orbitRows_code_26 2) (sectionMap (binaryVectorOfMask 8 26)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_26 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_26 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_26 i) (sectionMap (binaryVectorOfMask 8 26)) -
      rowAction (orbitRows_code_26 j) (sectionMap (binaryVectorOfMask 8 26)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_26_0_1
  · exact sep_26_0_2
  · exact reverse_sep_26 _ _ sep_26_0_1
  · exact False.elim (hij rfl)
  · exact sep_26_1_2
  · exact reverse_sep_26 _ _ sep_26_0_2
  · exact reverse_sep_26 _ _ sep_26_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_26 (i : Fin 3) :
    topPermutation (orbitRows_code_26 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_26 (i : Fin 3) :
    destinationOffset (orbitRows_code_26 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_27 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_27_0_1 :
    rowAction (orbitRows_code_27 0) (sectionMap (binaryVectorOfMask 8 27)) -
      rowAction (orbitRows_code_27 1) (sectionMap (binaryVectorOfMask 8 27)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_27_0_2 :
    rowAction (orbitRows_code_27 0) (sectionMap (binaryVectorOfMask 8 27)) -
      rowAction (orbitRows_code_27 2) (sectionMap (binaryVectorOfMask 8 27)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_27_1_2 :
    rowAction (orbitRows_code_27 1) (sectionMap (binaryVectorOfMask 8 27)) -
      rowAction (orbitRows_code_27 2) (sectionMap (binaryVectorOfMask 8 27)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_27 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_27 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_27 i) (sectionMap (binaryVectorOfMask 8 27)) -
      rowAction (orbitRows_code_27 j) (sectionMap (binaryVectorOfMask 8 27)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_27_0_1
  · exact sep_27_0_2
  · exact reverse_sep_27 _ _ sep_27_0_1
  · exact False.elim (hij rfl)
  · exact sep_27_1_2
  · exact reverse_sep_27 _ _ sep_27_0_2
  · exact reverse_sep_27 _ _ sep_27_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_27 (i : Fin 3) :
    topPermutation (orbitRows_code_27 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_27 (i : Fin 3) :
    destinationOffset (orbitRows_code_27 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_28 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_28_0_1 :
    rowAction (orbitRows_code_28 0) (sectionMap (binaryVectorOfMask 8 28)) -
      rowAction (orbitRows_code_28 1) (sectionMap (binaryVectorOfMask 8 28)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_28_0_2 :
    rowAction (orbitRows_code_28 0) (sectionMap (binaryVectorOfMask 8 28)) -
      rowAction (orbitRows_code_28 2) (sectionMap (binaryVectorOfMask 8 28)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_28_1_2 :
    rowAction (orbitRows_code_28 1) (sectionMap (binaryVectorOfMask 8 28)) -
      rowAction (orbitRows_code_28 2) (sectionMap (binaryVectorOfMask 8 28)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_28 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_28 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_28 i) (sectionMap (binaryVectorOfMask 8 28)) -
      rowAction (orbitRows_code_28 j) (sectionMap (binaryVectorOfMask 8 28)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_28_0_1
  · exact sep_28_0_2
  · exact reverse_sep_28 _ _ sep_28_0_1
  · exact False.elim (hij rfl)
  · exact sep_28_1_2
  · exact reverse_sep_28 _ _ sep_28_0_2
  · exact reverse_sep_28 _ _ sep_28_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_28 (i : Fin 3) :
    topPermutation (orbitRows_code_28 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_28 (i : Fin 3) :
    destinationOffset (orbitRows_code_28 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_29 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_29_0_1 :
    rowAction (orbitRows_code_29 0) (sectionMap (binaryVectorOfMask 8 29)) -
      rowAction (orbitRows_code_29 1) (sectionMap (binaryVectorOfMask 8 29)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_29_0_2 :
    rowAction (orbitRows_code_29 0) (sectionMap (binaryVectorOfMask 8 29)) -
      rowAction (orbitRows_code_29 2) (sectionMap (binaryVectorOfMask 8 29)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_29_1_2 :
    rowAction (orbitRows_code_29 1) (sectionMap (binaryVectorOfMask 8 29)) -
      rowAction (orbitRows_code_29 2) (sectionMap (binaryVectorOfMask 8 29)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_29 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_29 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_29 i) (sectionMap (binaryVectorOfMask 8 29)) -
      rowAction (orbitRows_code_29 j) (sectionMap (binaryVectorOfMask 8 29)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_29_0_1
  · exact sep_29_0_2
  · exact reverse_sep_29 _ _ sep_29_0_1
  · exact False.elim (hij rfl)
  · exact sep_29_1_2
  · exact reverse_sep_29 _ _ sep_29_0_2
  · exact reverse_sep_29 _ _ sep_29_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_29 (i : Fin 3) :
    topPermutation (orbitRows_code_29 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_29 (i : Fin 3) :
    destinationOffset (orbitRows_code_29 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_30 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_30_0_1 :
    rowAction (orbitRows_code_30 0) (sectionMap (binaryVectorOfMask 8 30)) -
      rowAction (orbitRows_code_30 1) (sectionMap (binaryVectorOfMask 8 30)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_30_0_2 :
    rowAction (orbitRows_code_30 0) (sectionMap (binaryVectorOfMask 8 30)) -
      rowAction (orbitRows_code_30 2) (sectionMap (binaryVectorOfMask 8 30)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_30_1_2 :
    rowAction (orbitRows_code_30 1) (sectionMap (binaryVectorOfMask 8 30)) -
      rowAction (orbitRows_code_30 2) (sectionMap (binaryVectorOfMask 8 30)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_30 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_30 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_30 i) (sectionMap (binaryVectorOfMask 8 30)) -
      rowAction (orbitRows_code_30 j) (sectionMap (binaryVectorOfMask 8 30)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_30_0_1
  · exact sep_30_0_2
  · exact reverse_sep_30 _ _ sep_30_0_1
  · exact False.elim (hij rfl)
  · exact sep_30_1_2
  · exact reverse_sep_30 _ _ sep_30_0_2
  · exact reverse_sep_30 _ _ sep_30_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_30 (i : Fin 3) :
    topPermutation (orbitRows_code_30 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_30 (i : Fin 3) :
    destinationOffset (orbitRows_code_30 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_31 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_31_0_1 :
    rowAction (orbitRows_code_31 0) (sectionMap (binaryVectorOfMask 8 31)) -
      rowAction (orbitRows_code_31 1) (sectionMap (binaryVectorOfMask 8 31)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_31_0_2 :
    rowAction (orbitRows_code_31 0) (sectionMap (binaryVectorOfMask 8 31)) -
      rowAction (orbitRows_code_31 2) (sectionMap (binaryVectorOfMask 8 31)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_31_1_2 :
    rowAction (orbitRows_code_31 1) (sectionMap (binaryVectorOfMask 8 31)) -
      rowAction (orbitRows_code_31 2) (sectionMap (binaryVectorOfMask 8 31)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_31 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_31 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_31 i) (sectionMap (binaryVectorOfMask 8 31)) -
      rowAction (orbitRows_code_31 j) (sectionMap (binaryVectorOfMask 8 31)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_31_0_1
  · exact sep_31_0_2
  · exact reverse_sep_31 _ _ sep_31_0_1
  · exact False.elim (hij rfl)
  · exact sep_31_1_2
  · exact reverse_sep_31 _ _ sep_31_0_2
  · exact reverse_sep_31 _ _ sep_31_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_31 (i : Fin 3) :
    topPermutation (orbitRows_code_31 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_31 (i : Fin 3) :
    destinationOffset (orbitRows_code_31 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_32 : Fin 3 → Fin 128 := ![0,8,16]

private theorem sep_32_0_1 :
    rowAction (orbitRows_code_32 0) (sectionMap (binaryVectorOfMask 8 32)) -
      rowAction (orbitRows_code_32 1) (sectionMap (binaryVectorOfMask 8 32)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_32_0_2 :
    rowAction (orbitRows_code_32 0) (sectionMap (binaryVectorOfMask 8 32)) -
      rowAction (orbitRows_code_32 2) (sectionMap (binaryVectorOfMask 8 32)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_32_1_2 :
    rowAction (orbitRows_code_32 1) (sectionMap (binaryVectorOfMask 8 32)) -
      rowAction (orbitRows_code_32 2) (sectionMap (binaryVectorOfMask 8 32)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_32 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_32 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_32 i) (sectionMap (binaryVectorOfMask 8 32)) -
      rowAction (orbitRows_code_32 j) (sectionMap (binaryVectorOfMask 8 32)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_32_0_1
  · exact sep_32_0_2
  · exact reverse_sep_32 _ _ sep_32_0_1
  · exact False.elim (hij rfl)
  · exact sep_32_1_2
  · exact reverse_sep_32 _ _ sep_32_0_2
  · exact reverse_sep_32 _ _ sep_32_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_32 (i : Fin 3) :
    topPermutation (orbitRows_code_32 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_32 (i : Fin 3) :
    destinationOffset (orbitRows_code_32 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_33 : Fin 3 → Fin 128 := ![0,8,16]

private theorem sep_33_0_1 :
    rowAction (orbitRows_code_33 0) (sectionMap (binaryVectorOfMask 8 33)) -
      rowAction (orbitRows_code_33 1) (sectionMap (binaryVectorOfMask 8 33)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_33_0_2 :
    rowAction (orbitRows_code_33 0) (sectionMap (binaryVectorOfMask 8 33)) -
      rowAction (orbitRows_code_33 2) (sectionMap (binaryVectorOfMask 8 33)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_33_1_2 :
    rowAction (orbitRows_code_33 1) (sectionMap (binaryVectorOfMask 8 33)) -
      rowAction (orbitRows_code_33 2) (sectionMap (binaryVectorOfMask 8 33)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_33 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_33 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_33 i) (sectionMap (binaryVectorOfMask 8 33)) -
      rowAction (orbitRows_code_33 j) (sectionMap (binaryVectorOfMask 8 33)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_33_0_1
  · exact sep_33_0_2
  · exact reverse_sep_33 _ _ sep_33_0_1
  · exact False.elim (hij rfl)
  · exact sep_33_1_2
  · exact reverse_sep_33 _ _ sep_33_0_2
  · exact reverse_sep_33 _ _ sep_33_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_33 (i : Fin 3) :
    topPermutation (orbitRows_code_33 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_33 (i : Fin 3) :
    destinationOffset (orbitRows_code_33 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_34 : Fin 3 → Fin 128 := ![0,1,8]

private theorem sep_34_0_1 :
    rowAction (orbitRows_code_34 0) (sectionMap (binaryVectorOfMask 8 34)) -
      rowAction (orbitRows_code_34 1) (sectionMap (binaryVectorOfMask 8 34)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_34_0_2 :
    rowAction (orbitRows_code_34 0) (sectionMap (binaryVectorOfMask 8 34)) -
      rowAction (orbitRows_code_34 2) (sectionMap (binaryVectorOfMask 8 34)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_34_1_2 :
    rowAction (orbitRows_code_34 1) (sectionMap (binaryVectorOfMask 8 34)) -
      rowAction (orbitRows_code_34 2) (sectionMap (binaryVectorOfMask 8 34)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_34 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_34 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_34 i) (sectionMap (binaryVectorOfMask 8 34)) -
      rowAction (orbitRows_code_34 j) (sectionMap (binaryVectorOfMask 8 34)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_34_0_1
  · exact sep_34_0_2
  · exact reverse_sep_34 _ _ sep_34_0_1
  · exact False.elim (hij rfl)
  · exact sep_34_1_2
  · exact reverse_sep_34 _ _ sep_34_0_2
  · exact reverse_sep_34 _ _ sep_34_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_34 (i : Fin 3) :
    topPermutation (orbitRows_code_34 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_34 (i : Fin 3) :
    destinationOffset (orbitRows_code_34 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_35 : Fin 3 → Fin 128 := ![0,1,8]

private theorem sep_35_0_1 :
    rowAction (orbitRows_code_35 0) (sectionMap (binaryVectorOfMask 8 35)) -
      rowAction (orbitRows_code_35 1) (sectionMap (binaryVectorOfMask 8 35)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_35_0_2 :
    rowAction (orbitRows_code_35 0) (sectionMap (binaryVectorOfMask 8 35)) -
      rowAction (orbitRows_code_35 2) (sectionMap (binaryVectorOfMask 8 35)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_35_1_2 :
    rowAction (orbitRows_code_35 1) (sectionMap (binaryVectorOfMask 8 35)) -
      rowAction (orbitRows_code_35 2) (sectionMap (binaryVectorOfMask 8 35)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_35 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_35 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_35 i) (sectionMap (binaryVectorOfMask 8 35)) -
      rowAction (orbitRows_code_35 j) (sectionMap (binaryVectorOfMask 8 35)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_35_0_1
  · exact sep_35_0_2
  · exact reverse_sep_35 _ _ sep_35_0_1
  · exact False.elim (hij rfl)
  · exact sep_35_1_2
  · exact reverse_sep_35 _ _ sep_35_0_2
  · exact reverse_sep_35 _ _ sep_35_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_35 (i : Fin 3) :
    topPermutation (orbitRows_code_35 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_35 (i : Fin 3) :
    destinationOffset (orbitRows_code_35 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_36 : Fin 3 → Fin 128 := ![0,1,8]

private theorem sep_36_0_1 :
    rowAction (orbitRows_code_36 0) (sectionMap (binaryVectorOfMask 8 36)) -
      rowAction (orbitRows_code_36 1) (sectionMap (binaryVectorOfMask 8 36)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_36_0_2 :
    rowAction (orbitRows_code_36 0) (sectionMap (binaryVectorOfMask 8 36)) -
      rowAction (orbitRows_code_36 2) (sectionMap (binaryVectorOfMask 8 36)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_36_1_2 :
    rowAction (orbitRows_code_36 1) (sectionMap (binaryVectorOfMask 8 36)) -
      rowAction (orbitRows_code_36 2) (sectionMap (binaryVectorOfMask 8 36)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_36 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_36 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_36 i) (sectionMap (binaryVectorOfMask 8 36)) -
      rowAction (orbitRows_code_36 j) (sectionMap (binaryVectorOfMask 8 36)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_36_0_1
  · exact sep_36_0_2
  · exact reverse_sep_36 _ _ sep_36_0_1
  · exact False.elim (hij rfl)
  · exact sep_36_1_2
  · exact reverse_sep_36 _ _ sep_36_0_2
  · exact reverse_sep_36 _ _ sep_36_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_36 (i : Fin 3) :
    topPermutation (orbitRows_code_36 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_36 (i : Fin 3) :
    destinationOffset (orbitRows_code_36 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_37 : Fin 3 → Fin 128 := ![0,1,8]

private theorem sep_37_0_1 :
    rowAction (orbitRows_code_37 0) (sectionMap (binaryVectorOfMask 8 37)) -
      rowAction (orbitRows_code_37 1) (sectionMap (binaryVectorOfMask 8 37)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_37_0_2 :
    rowAction (orbitRows_code_37 0) (sectionMap (binaryVectorOfMask 8 37)) -
      rowAction (orbitRows_code_37 2) (sectionMap (binaryVectorOfMask 8 37)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_37_1_2 :
    rowAction (orbitRows_code_37 1) (sectionMap (binaryVectorOfMask 8 37)) -
      rowAction (orbitRows_code_37 2) (sectionMap (binaryVectorOfMask 8 37)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_37 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_37 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_37 i) (sectionMap (binaryVectorOfMask 8 37)) -
      rowAction (orbitRows_code_37 j) (sectionMap (binaryVectorOfMask 8 37)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_37_0_1
  · exact sep_37_0_2
  · exact reverse_sep_37 _ _ sep_37_0_1
  · exact False.elim (hij rfl)
  · exact sep_37_1_2
  · exact reverse_sep_37 _ _ sep_37_0_2
  · exact reverse_sep_37 _ _ sep_37_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_37 (i : Fin 3) :
    topPermutation (orbitRows_code_37 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_37 (i : Fin 3) :
    destinationOffset (orbitRows_code_37 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_38 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_38_0_1 :
    rowAction (orbitRows_code_38 0) (sectionMap (binaryVectorOfMask 8 38)) -
      rowAction (orbitRows_code_38 1) (sectionMap (binaryVectorOfMask 8 38)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_38_0_2 :
    rowAction (orbitRows_code_38 0) (sectionMap (binaryVectorOfMask 8 38)) -
      rowAction (orbitRows_code_38 2) (sectionMap (binaryVectorOfMask 8 38)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_38_1_2 :
    rowAction (orbitRows_code_38 1) (sectionMap (binaryVectorOfMask 8 38)) -
      rowAction (orbitRows_code_38 2) (sectionMap (binaryVectorOfMask 8 38)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_38 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_38 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_38 i) (sectionMap (binaryVectorOfMask 8 38)) -
      rowAction (orbitRows_code_38 j) (sectionMap (binaryVectorOfMask 8 38)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_38_0_1
  · exact sep_38_0_2
  · exact reverse_sep_38 _ _ sep_38_0_1
  · exact False.elim (hij rfl)
  · exact sep_38_1_2
  · exact reverse_sep_38 _ _ sep_38_0_2
  · exact reverse_sep_38 _ _ sep_38_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_38 (i : Fin 3) :
    topPermutation (orbitRows_code_38 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_38 (i : Fin 3) :
    destinationOffset (orbitRows_code_38 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_39 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_39_0_1 :
    rowAction (orbitRows_code_39 0) (sectionMap (binaryVectorOfMask 8 39)) -
      rowAction (orbitRows_code_39 1) (sectionMap (binaryVectorOfMask 8 39)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_39_0_2 :
    rowAction (orbitRows_code_39 0) (sectionMap (binaryVectorOfMask 8 39)) -
      rowAction (orbitRows_code_39 2) (sectionMap (binaryVectorOfMask 8 39)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_39_1_2 :
    rowAction (orbitRows_code_39 1) (sectionMap (binaryVectorOfMask 8 39)) -
      rowAction (orbitRows_code_39 2) (sectionMap (binaryVectorOfMask 8 39)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_39 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_39 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_39 i) (sectionMap (binaryVectorOfMask 8 39)) -
      rowAction (orbitRows_code_39 j) (sectionMap (binaryVectorOfMask 8 39)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_39_0_1
  · exact sep_39_0_2
  · exact reverse_sep_39 _ _ sep_39_0_1
  · exact False.elim (hij rfl)
  · exact sep_39_1_2
  · exact reverse_sep_39 _ _ sep_39_0_2
  · exact reverse_sep_39 _ _ sep_39_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_39 (i : Fin 3) :
    topPermutation (orbitRows_code_39 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_39 (i : Fin 3) :
    destinationOffset (orbitRows_code_39 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_40 : Fin 3 → Fin 128 := ![0,1,8]

private theorem sep_40_0_1 :
    rowAction (orbitRows_code_40 0) (sectionMap (binaryVectorOfMask 8 40)) -
      rowAction (orbitRows_code_40 1) (sectionMap (binaryVectorOfMask 8 40)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_40_0_2 :
    rowAction (orbitRows_code_40 0) (sectionMap (binaryVectorOfMask 8 40)) -
      rowAction (orbitRows_code_40 2) (sectionMap (binaryVectorOfMask 8 40)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_40_1_2 :
    rowAction (orbitRows_code_40 1) (sectionMap (binaryVectorOfMask 8 40)) -
      rowAction (orbitRows_code_40 2) (sectionMap (binaryVectorOfMask 8 40)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_40 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_40 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_40 i) (sectionMap (binaryVectorOfMask 8 40)) -
      rowAction (orbitRows_code_40 j) (sectionMap (binaryVectorOfMask 8 40)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_40_0_1
  · exact sep_40_0_2
  · exact reverse_sep_40 _ _ sep_40_0_1
  · exact False.elim (hij rfl)
  · exact sep_40_1_2
  · exact reverse_sep_40 _ _ sep_40_0_2
  · exact reverse_sep_40 _ _ sep_40_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_40 (i : Fin 3) :
    topPermutation (orbitRows_code_40 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_40 (i : Fin 3) :
    destinationOffset (orbitRows_code_40 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_41 : Fin 3 → Fin 128 := ![0,1,8]

private theorem sep_41_0_1 :
    rowAction (orbitRows_code_41 0) (sectionMap (binaryVectorOfMask 8 41)) -
      rowAction (orbitRows_code_41 1) (sectionMap (binaryVectorOfMask 8 41)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_41_0_2 :
    rowAction (orbitRows_code_41 0) (sectionMap (binaryVectorOfMask 8 41)) -
      rowAction (orbitRows_code_41 2) (sectionMap (binaryVectorOfMask 8 41)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_41_1_2 :
    rowAction (orbitRows_code_41 1) (sectionMap (binaryVectorOfMask 8 41)) -
      rowAction (orbitRows_code_41 2) (sectionMap (binaryVectorOfMask 8 41)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_41 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_41 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_41 i) (sectionMap (binaryVectorOfMask 8 41)) -
      rowAction (orbitRows_code_41 j) (sectionMap (binaryVectorOfMask 8 41)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_41_0_1
  · exact sep_41_0_2
  · exact reverse_sep_41 _ _ sep_41_0_1
  · exact False.elim (hij rfl)
  · exact sep_41_1_2
  · exact reverse_sep_41 _ _ sep_41_0_2
  · exact reverse_sep_41 _ _ sep_41_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_41 (i : Fin 3) :
    topPermutation (orbitRows_code_41 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_41 (i : Fin 3) :
    destinationOffset (orbitRows_code_41 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_42 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_42_0_1 :
    rowAction (orbitRows_code_42 0) (sectionMap (binaryVectorOfMask 8 42)) -
      rowAction (orbitRows_code_42 1) (sectionMap (binaryVectorOfMask 8 42)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_42_0_2 :
    rowAction (orbitRows_code_42 0) (sectionMap (binaryVectorOfMask 8 42)) -
      rowAction (orbitRows_code_42 2) (sectionMap (binaryVectorOfMask 8 42)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_42_1_2 :
    rowAction (orbitRows_code_42 1) (sectionMap (binaryVectorOfMask 8 42)) -
      rowAction (orbitRows_code_42 2) (sectionMap (binaryVectorOfMask 8 42)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_42 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_42 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_42 i) (sectionMap (binaryVectorOfMask 8 42)) -
      rowAction (orbitRows_code_42 j) (sectionMap (binaryVectorOfMask 8 42)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_42_0_1
  · exact sep_42_0_2
  · exact reverse_sep_42 _ _ sep_42_0_1
  · exact False.elim (hij rfl)
  · exact sep_42_1_2
  · exact reverse_sep_42 _ _ sep_42_0_2
  · exact reverse_sep_42 _ _ sep_42_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_42 (i : Fin 3) :
    topPermutation (orbitRows_code_42 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_42 (i : Fin 3) :
    destinationOffset (orbitRows_code_42 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_43 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_43_0_1 :
    rowAction (orbitRows_code_43 0) (sectionMap (binaryVectorOfMask 8 43)) -
      rowAction (orbitRows_code_43 1) (sectionMap (binaryVectorOfMask 8 43)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_43_0_2 :
    rowAction (orbitRows_code_43 0) (sectionMap (binaryVectorOfMask 8 43)) -
      rowAction (orbitRows_code_43 2) (sectionMap (binaryVectorOfMask 8 43)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_43_1_2 :
    rowAction (orbitRows_code_43 1) (sectionMap (binaryVectorOfMask 8 43)) -
      rowAction (orbitRows_code_43 2) (sectionMap (binaryVectorOfMask 8 43)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_43 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_43 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_43 i) (sectionMap (binaryVectorOfMask 8 43)) -
      rowAction (orbitRows_code_43 j) (sectionMap (binaryVectorOfMask 8 43)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_43_0_1
  · exact sep_43_0_2
  · exact reverse_sep_43 _ _ sep_43_0_1
  · exact False.elim (hij rfl)
  · exact sep_43_1_2
  · exact reverse_sep_43 _ _ sep_43_0_2
  · exact reverse_sep_43 _ _ sep_43_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_43 (i : Fin 3) :
    topPermutation (orbitRows_code_43 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_43 (i : Fin 3) :
    destinationOffset (orbitRows_code_43 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_44 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_44_0_1 :
    rowAction (orbitRows_code_44 0) (sectionMap (binaryVectorOfMask 8 44)) -
      rowAction (orbitRows_code_44 1) (sectionMap (binaryVectorOfMask 8 44)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_44_0_2 :
    rowAction (orbitRows_code_44 0) (sectionMap (binaryVectorOfMask 8 44)) -
      rowAction (orbitRows_code_44 2) (sectionMap (binaryVectorOfMask 8 44)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_44_1_2 :
    rowAction (orbitRows_code_44 1) (sectionMap (binaryVectorOfMask 8 44)) -
      rowAction (orbitRows_code_44 2) (sectionMap (binaryVectorOfMask 8 44)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_44 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_44 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_44 i) (sectionMap (binaryVectorOfMask 8 44)) -
      rowAction (orbitRows_code_44 j) (sectionMap (binaryVectorOfMask 8 44)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_44_0_1
  · exact sep_44_0_2
  · exact reverse_sep_44 _ _ sep_44_0_1
  · exact False.elim (hij rfl)
  · exact sep_44_1_2
  · exact reverse_sep_44 _ _ sep_44_0_2
  · exact reverse_sep_44 _ _ sep_44_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_44 (i : Fin 3) :
    topPermutation (orbitRows_code_44 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_44 (i : Fin 3) :
    destinationOffset (orbitRows_code_44 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_45 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_45_0_1 :
    rowAction (orbitRows_code_45 0) (sectionMap (binaryVectorOfMask 8 45)) -
      rowAction (orbitRows_code_45 1) (sectionMap (binaryVectorOfMask 8 45)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_45_0_2 :
    rowAction (orbitRows_code_45 0) (sectionMap (binaryVectorOfMask 8 45)) -
      rowAction (orbitRows_code_45 2) (sectionMap (binaryVectorOfMask 8 45)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_45_1_2 :
    rowAction (orbitRows_code_45 1) (sectionMap (binaryVectorOfMask 8 45)) -
      rowAction (orbitRows_code_45 2) (sectionMap (binaryVectorOfMask 8 45)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_45 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_45 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_45 i) (sectionMap (binaryVectorOfMask 8 45)) -
      rowAction (orbitRows_code_45 j) (sectionMap (binaryVectorOfMask 8 45)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_45_0_1
  · exact sep_45_0_2
  · exact reverse_sep_45 _ _ sep_45_0_1
  · exact False.elim (hij rfl)
  · exact sep_45_1_2
  · exact reverse_sep_45 _ _ sep_45_0_2
  · exact reverse_sep_45 _ _ sep_45_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_45 (i : Fin 3) :
    topPermutation (orbitRows_code_45 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_45 (i : Fin 3) :
    destinationOffset (orbitRows_code_45 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_46 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_46_0_1 :
    rowAction (orbitRows_code_46 0) (sectionMap (binaryVectorOfMask 8 46)) -
      rowAction (orbitRows_code_46 1) (sectionMap (binaryVectorOfMask 8 46)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_46_0_2 :
    rowAction (orbitRows_code_46 0) (sectionMap (binaryVectorOfMask 8 46)) -
      rowAction (orbitRows_code_46 2) (sectionMap (binaryVectorOfMask 8 46)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_46_1_2 :
    rowAction (orbitRows_code_46 1) (sectionMap (binaryVectorOfMask 8 46)) -
      rowAction (orbitRows_code_46 2) (sectionMap (binaryVectorOfMask 8 46)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_46 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_46 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_46 i) (sectionMap (binaryVectorOfMask 8 46)) -
      rowAction (orbitRows_code_46 j) (sectionMap (binaryVectorOfMask 8 46)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_46_0_1
  · exact sep_46_0_2
  · exact reverse_sep_46 _ _ sep_46_0_1
  · exact False.elim (hij rfl)
  · exact sep_46_1_2
  · exact reverse_sep_46 _ _ sep_46_0_2
  · exact reverse_sep_46 _ _ sep_46_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_46 (i : Fin 3) :
    topPermutation (orbitRows_code_46 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_46 (i : Fin 3) :
    destinationOffset (orbitRows_code_46 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_47 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_47_0_1 :
    rowAction (orbitRows_code_47 0) (sectionMap (binaryVectorOfMask 8 47)) -
      rowAction (orbitRows_code_47 1) (sectionMap (binaryVectorOfMask 8 47)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_47_0_2 :
    rowAction (orbitRows_code_47 0) (sectionMap (binaryVectorOfMask 8 47)) -
      rowAction (orbitRows_code_47 2) (sectionMap (binaryVectorOfMask 8 47)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_47_1_2 :
    rowAction (orbitRows_code_47 1) (sectionMap (binaryVectorOfMask 8 47)) -
      rowAction (orbitRows_code_47 2) (sectionMap (binaryVectorOfMask 8 47)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_47 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_47 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_47 i) (sectionMap (binaryVectorOfMask 8 47)) -
      rowAction (orbitRows_code_47 j) (sectionMap (binaryVectorOfMask 8 47)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_47_0_1
  · exact sep_47_0_2
  · exact reverse_sep_47 _ _ sep_47_0_1
  · exact False.elim (hij rfl)
  · exact sep_47_1_2
  · exact reverse_sep_47 _ _ sep_47_0_2
  · exact reverse_sep_47 _ _ sep_47_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_47 (i : Fin 3) :
    topPermutation (orbitRows_code_47 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_47 (i : Fin 3) :
    destinationOffset (orbitRows_code_47 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_48 : Fin 3 → Fin 128 := ![0,2,8]

private theorem sep_48_0_1 :
    rowAction (orbitRows_code_48 0) (sectionMap (binaryVectorOfMask 8 48)) -
      rowAction (orbitRows_code_48 1) (sectionMap (binaryVectorOfMask 8 48)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_48_0_2 :
    rowAction (orbitRows_code_48 0) (sectionMap (binaryVectorOfMask 8 48)) -
      rowAction (orbitRows_code_48 2) (sectionMap (binaryVectorOfMask 8 48)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_48_1_2 :
    rowAction (orbitRows_code_48 1) (sectionMap (binaryVectorOfMask 8 48)) -
      rowAction (orbitRows_code_48 2) (sectionMap (binaryVectorOfMask 8 48)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_48 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_48 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_48 i) (sectionMap (binaryVectorOfMask 8 48)) -
      rowAction (orbitRows_code_48 j) (sectionMap (binaryVectorOfMask 8 48)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_48_0_1
  · exact sep_48_0_2
  · exact reverse_sep_48 _ _ sep_48_0_1
  · exact False.elim (hij rfl)
  · exact sep_48_1_2
  · exact reverse_sep_48 _ _ sep_48_0_2
  · exact reverse_sep_48 _ _ sep_48_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_48 (i : Fin 3) :
    topPermutation (orbitRows_code_48 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_48 (i : Fin 3) :
    destinationOffset (orbitRows_code_48 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_49 : Fin 3 → Fin 128 := ![0,2,8]

private theorem sep_49_0_1 :
    rowAction (orbitRows_code_49 0) (sectionMap (binaryVectorOfMask 8 49)) -
      rowAction (orbitRows_code_49 1) (sectionMap (binaryVectorOfMask 8 49)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_49_0_2 :
    rowAction (orbitRows_code_49 0) (sectionMap (binaryVectorOfMask 8 49)) -
      rowAction (orbitRows_code_49 2) (sectionMap (binaryVectorOfMask 8 49)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_49_1_2 :
    rowAction (orbitRows_code_49 1) (sectionMap (binaryVectorOfMask 8 49)) -
      rowAction (orbitRows_code_49 2) (sectionMap (binaryVectorOfMask 8 49)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_49 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_49 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_49 i) (sectionMap (binaryVectorOfMask 8 49)) -
      rowAction (orbitRows_code_49 j) (sectionMap (binaryVectorOfMask 8 49)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_49_0_1
  · exact sep_49_0_2
  · exact reverse_sep_49 _ _ sep_49_0_1
  · exact False.elim (hij rfl)
  · exact sep_49_1_2
  · exact reverse_sep_49 _ _ sep_49_0_2
  · exact reverse_sep_49 _ _ sep_49_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_49 (i : Fin 3) :
    topPermutation (orbitRows_code_49 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_49 (i : Fin 3) :
    destinationOffset (orbitRows_code_49 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_50 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_50_0_1 :
    rowAction (orbitRows_code_50 0) (sectionMap (binaryVectorOfMask 8 50)) -
      rowAction (orbitRows_code_50 1) (sectionMap (binaryVectorOfMask 8 50)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_50_0_2 :
    rowAction (orbitRows_code_50 0) (sectionMap (binaryVectorOfMask 8 50)) -
      rowAction (orbitRows_code_50 2) (sectionMap (binaryVectorOfMask 8 50)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_50_1_2 :
    rowAction (orbitRows_code_50 1) (sectionMap (binaryVectorOfMask 8 50)) -
      rowAction (orbitRows_code_50 2) (sectionMap (binaryVectorOfMask 8 50)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_50 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_50 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_50 i) (sectionMap (binaryVectorOfMask 8 50)) -
      rowAction (orbitRows_code_50 j) (sectionMap (binaryVectorOfMask 8 50)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_50_0_1
  · exact sep_50_0_2
  · exact reverse_sep_50 _ _ sep_50_0_1
  · exact False.elim (hij rfl)
  · exact sep_50_1_2
  · exact reverse_sep_50 _ _ sep_50_0_2
  · exact reverse_sep_50 _ _ sep_50_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_50 (i : Fin 3) :
    topPermutation (orbitRows_code_50 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_50 (i : Fin 3) :
    destinationOffset (orbitRows_code_50 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_51 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_51_0_1 :
    rowAction (orbitRows_code_51 0) (sectionMap (binaryVectorOfMask 8 51)) -
      rowAction (orbitRows_code_51 1) (sectionMap (binaryVectorOfMask 8 51)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_51_0_2 :
    rowAction (orbitRows_code_51 0) (sectionMap (binaryVectorOfMask 8 51)) -
      rowAction (orbitRows_code_51 2) (sectionMap (binaryVectorOfMask 8 51)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_51_1_2 :
    rowAction (orbitRows_code_51 1) (sectionMap (binaryVectorOfMask 8 51)) -
      rowAction (orbitRows_code_51 2) (sectionMap (binaryVectorOfMask 8 51)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_51 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_51 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_51 i) (sectionMap (binaryVectorOfMask 8 51)) -
      rowAction (orbitRows_code_51 j) (sectionMap (binaryVectorOfMask 8 51)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_51_0_1
  · exact sep_51_0_2
  · exact reverse_sep_51 _ _ sep_51_0_1
  · exact False.elim (hij rfl)
  · exact sep_51_1_2
  · exact reverse_sep_51 _ _ sep_51_0_2
  · exact reverse_sep_51 _ _ sep_51_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_51 (i : Fin 3) :
    topPermutation (orbitRows_code_51 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_51 (i : Fin 3) :
    destinationOffset (orbitRows_code_51 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_52 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_52_0_1 :
    rowAction (orbitRows_code_52 0) (sectionMap (binaryVectorOfMask 8 52)) -
      rowAction (orbitRows_code_52 1) (sectionMap (binaryVectorOfMask 8 52)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_52_0_2 :
    rowAction (orbitRows_code_52 0) (sectionMap (binaryVectorOfMask 8 52)) -
      rowAction (orbitRows_code_52 2) (sectionMap (binaryVectorOfMask 8 52)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_52_1_2 :
    rowAction (orbitRows_code_52 1) (sectionMap (binaryVectorOfMask 8 52)) -
      rowAction (orbitRows_code_52 2) (sectionMap (binaryVectorOfMask 8 52)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_52 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_52 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_52 i) (sectionMap (binaryVectorOfMask 8 52)) -
      rowAction (orbitRows_code_52 j) (sectionMap (binaryVectorOfMask 8 52)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_52_0_1
  · exact sep_52_0_2
  · exact reverse_sep_52 _ _ sep_52_0_1
  · exact False.elim (hij rfl)
  · exact sep_52_1_2
  · exact reverse_sep_52 _ _ sep_52_0_2
  · exact reverse_sep_52 _ _ sep_52_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_52 (i : Fin 3) :
    topPermutation (orbitRows_code_52 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_52 (i : Fin 3) :
    destinationOffset (orbitRows_code_52 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_53 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_53_0_1 :
    rowAction (orbitRows_code_53 0) (sectionMap (binaryVectorOfMask 8 53)) -
      rowAction (orbitRows_code_53 1) (sectionMap (binaryVectorOfMask 8 53)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_53_0_2 :
    rowAction (orbitRows_code_53 0) (sectionMap (binaryVectorOfMask 8 53)) -
      rowAction (orbitRows_code_53 2) (sectionMap (binaryVectorOfMask 8 53)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_53_1_2 :
    rowAction (orbitRows_code_53 1) (sectionMap (binaryVectorOfMask 8 53)) -
      rowAction (orbitRows_code_53 2) (sectionMap (binaryVectorOfMask 8 53)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_53 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_53 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_53 i) (sectionMap (binaryVectorOfMask 8 53)) -
      rowAction (orbitRows_code_53 j) (sectionMap (binaryVectorOfMask 8 53)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_53_0_1
  · exact sep_53_0_2
  · exact reverse_sep_53 _ _ sep_53_0_1
  · exact False.elim (hij rfl)
  · exact sep_53_1_2
  · exact reverse_sep_53 _ _ sep_53_0_2
  · exact reverse_sep_53 _ _ sep_53_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_53 (i : Fin 3) :
    topPermutation (orbitRows_code_53 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_53 (i : Fin 3) :
    destinationOffset (orbitRows_code_53 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_54 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_54_0_1 :
    rowAction (orbitRows_code_54 0) (sectionMap (binaryVectorOfMask 8 54)) -
      rowAction (orbitRows_code_54 1) (sectionMap (binaryVectorOfMask 8 54)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_54_0_2 :
    rowAction (orbitRows_code_54 0) (sectionMap (binaryVectorOfMask 8 54)) -
      rowAction (orbitRows_code_54 2) (sectionMap (binaryVectorOfMask 8 54)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_54_1_2 :
    rowAction (orbitRows_code_54 1) (sectionMap (binaryVectorOfMask 8 54)) -
      rowAction (orbitRows_code_54 2) (sectionMap (binaryVectorOfMask 8 54)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_54 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_54 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_54 i) (sectionMap (binaryVectorOfMask 8 54)) -
      rowAction (orbitRows_code_54 j) (sectionMap (binaryVectorOfMask 8 54)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_54_0_1
  · exact sep_54_0_2
  · exact reverse_sep_54 _ _ sep_54_0_1
  · exact False.elim (hij rfl)
  · exact sep_54_1_2
  · exact reverse_sep_54 _ _ sep_54_0_2
  · exact reverse_sep_54 _ _ sep_54_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_54 (i : Fin 3) :
    topPermutation (orbitRows_code_54 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_54 (i : Fin 3) :
    destinationOffset (orbitRows_code_54 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_55 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_55_0_1 :
    rowAction (orbitRows_code_55 0) (sectionMap (binaryVectorOfMask 8 55)) -
      rowAction (orbitRows_code_55 1) (sectionMap (binaryVectorOfMask 8 55)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_55_0_2 :
    rowAction (orbitRows_code_55 0) (sectionMap (binaryVectorOfMask 8 55)) -
      rowAction (orbitRows_code_55 2) (sectionMap (binaryVectorOfMask 8 55)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_55_1_2 :
    rowAction (orbitRows_code_55 1) (sectionMap (binaryVectorOfMask 8 55)) -
      rowAction (orbitRows_code_55 2) (sectionMap (binaryVectorOfMask 8 55)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_55 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_55 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_55 i) (sectionMap (binaryVectorOfMask 8 55)) -
      rowAction (orbitRows_code_55 j) (sectionMap (binaryVectorOfMask 8 55)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_55_0_1
  · exact sep_55_0_2
  · exact reverse_sep_55 _ _ sep_55_0_1
  · exact False.elim (hij rfl)
  · exact sep_55_1_2
  · exact reverse_sep_55 _ _ sep_55_0_2
  · exact reverse_sep_55 _ _ sep_55_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_55 (i : Fin 3) :
    topPermutation (orbitRows_code_55 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_55 (i : Fin 3) :
    destinationOffset (orbitRows_code_55 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_56 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_56_0_1 :
    rowAction (orbitRows_code_56 0) (sectionMap (binaryVectorOfMask 8 56)) -
      rowAction (orbitRows_code_56 1) (sectionMap (binaryVectorOfMask 8 56)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_56_0_2 :
    rowAction (orbitRows_code_56 0) (sectionMap (binaryVectorOfMask 8 56)) -
      rowAction (orbitRows_code_56 2) (sectionMap (binaryVectorOfMask 8 56)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_56_1_2 :
    rowAction (orbitRows_code_56 1) (sectionMap (binaryVectorOfMask 8 56)) -
      rowAction (orbitRows_code_56 2) (sectionMap (binaryVectorOfMask 8 56)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_56 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_56 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_56 i) (sectionMap (binaryVectorOfMask 8 56)) -
      rowAction (orbitRows_code_56 j) (sectionMap (binaryVectorOfMask 8 56)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_56_0_1
  · exact sep_56_0_2
  · exact reverse_sep_56 _ _ sep_56_0_1
  · exact False.elim (hij rfl)
  · exact sep_56_1_2
  · exact reverse_sep_56 _ _ sep_56_0_2
  · exact reverse_sep_56 _ _ sep_56_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_56 (i : Fin 3) :
    topPermutation (orbitRows_code_56 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_56 (i : Fin 3) :
    destinationOffset (orbitRows_code_56 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_57 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_57_0_1 :
    rowAction (orbitRows_code_57 0) (sectionMap (binaryVectorOfMask 8 57)) -
      rowAction (orbitRows_code_57 1) (sectionMap (binaryVectorOfMask 8 57)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_57_0_2 :
    rowAction (orbitRows_code_57 0) (sectionMap (binaryVectorOfMask 8 57)) -
      rowAction (orbitRows_code_57 2) (sectionMap (binaryVectorOfMask 8 57)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_57_1_2 :
    rowAction (orbitRows_code_57 1) (sectionMap (binaryVectorOfMask 8 57)) -
      rowAction (orbitRows_code_57 2) (sectionMap (binaryVectorOfMask 8 57)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_57 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_57 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_57 i) (sectionMap (binaryVectorOfMask 8 57)) -
      rowAction (orbitRows_code_57 j) (sectionMap (binaryVectorOfMask 8 57)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_57_0_1
  · exact sep_57_0_2
  · exact reverse_sep_57 _ _ sep_57_0_1
  · exact False.elim (hij rfl)
  · exact sep_57_1_2
  · exact reverse_sep_57 _ _ sep_57_0_2
  · exact reverse_sep_57 _ _ sep_57_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_57 (i : Fin 3) :
    topPermutation (orbitRows_code_57 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_57 (i : Fin 3) :
    destinationOffset (orbitRows_code_57 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_58 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_58_0_1 :
    rowAction (orbitRows_code_58 0) (sectionMap (binaryVectorOfMask 8 58)) -
      rowAction (orbitRows_code_58 1) (sectionMap (binaryVectorOfMask 8 58)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_58_0_2 :
    rowAction (orbitRows_code_58 0) (sectionMap (binaryVectorOfMask 8 58)) -
      rowAction (orbitRows_code_58 2) (sectionMap (binaryVectorOfMask 8 58)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_58_1_2 :
    rowAction (orbitRows_code_58 1) (sectionMap (binaryVectorOfMask 8 58)) -
      rowAction (orbitRows_code_58 2) (sectionMap (binaryVectorOfMask 8 58)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_58 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_58 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_58 i) (sectionMap (binaryVectorOfMask 8 58)) -
      rowAction (orbitRows_code_58 j) (sectionMap (binaryVectorOfMask 8 58)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_58_0_1
  · exact sep_58_0_2
  · exact reverse_sep_58 _ _ sep_58_0_1
  · exact False.elim (hij rfl)
  · exact sep_58_1_2
  · exact reverse_sep_58 _ _ sep_58_0_2
  · exact reverse_sep_58 _ _ sep_58_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_58 (i : Fin 3) :
    topPermutation (orbitRows_code_58 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_58 (i : Fin 3) :
    destinationOffset (orbitRows_code_58 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_59 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_59_0_1 :
    rowAction (orbitRows_code_59 0) (sectionMap (binaryVectorOfMask 8 59)) -
      rowAction (orbitRows_code_59 1) (sectionMap (binaryVectorOfMask 8 59)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_59_0_2 :
    rowAction (orbitRows_code_59 0) (sectionMap (binaryVectorOfMask 8 59)) -
      rowAction (orbitRows_code_59 2) (sectionMap (binaryVectorOfMask 8 59)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_59_1_2 :
    rowAction (orbitRows_code_59 1) (sectionMap (binaryVectorOfMask 8 59)) -
      rowAction (orbitRows_code_59 2) (sectionMap (binaryVectorOfMask 8 59)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_59 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_59 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_59 i) (sectionMap (binaryVectorOfMask 8 59)) -
      rowAction (orbitRows_code_59 j) (sectionMap (binaryVectorOfMask 8 59)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_59_0_1
  · exact sep_59_0_2
  · exact reverse_sep_59 _ _ sep_59_0_1
  · exact False.elim (hij rfl)
  · exact sep_59_1_2
  · exact reverse_sep_59 _ _ sep_59_0_2
  · exact reverse_sep_59 _ _ sep_59_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_59 (i : Fin 3) :
    topPermutation (orbitRows_code_59 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_59 (i : Fin 3) :
    destinationOffset (orbitRows_code_59 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_60 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_60_0_1 :
    rowAction (orbitRows_code_60 0) (sectionMap (binaryVectorOfMask 8 60)) -
      rowAction (orbitRows_code_60 1) (sectionMap (binaryVectorOfMask 8 60)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_60_0_2 :
    rowAction (orbitRows_code_60 0) (sectionMap (binaryVectorOfMask 8 60)) -
      rowAction (orbitRows_code_60 2) (sectionMap (binaryVectorOfMask 8 60)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_60_1_2 :
    rowAction (orbitRows_code_60 1) (sectionMap (binaryVectorOfMask 8 60)) -
      rowAction (orbitRows_code_60 2) (sectionMap (binaryVectorOfMask 8 60)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_60 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_60 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_60 i) (sectionMap (binaryVectorOfMask 8 60)) -
      rowAction (orbitRows_code_60 j) (sectionMap (binaryVectorOfMask 8 60)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_60_0_1
  · exact sep_60_0_2
  · exact reverse_sep_60 _ _ sep_60_0_1
  · exact False.elim (hij rfl)
  · exact sep_60_1_2
  · exact reverse_sep_60 _ _ sep_60_0_2
  · exact reverse_sep_60 _ _ sep_60_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_60 (i : Fin 3) :
    topPermutation (orbitRows_code_60 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_60 (i : Fin 3) :
    destinationOffset (orbitRows_code_60 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_61 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_61_0_1 :
    rowAction (orbitRows_code_61 0) (sectionMap (binaryVectorOfMask 8 61)) -
      rowAction (orbitRows_code_61 1) (sectionMap (binaryVectorOfMask 8 61)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_61_0_2 :
    rowAction (orbitRows_code_61 0) (sectionMap (binaryVectorOfMask 8 61)) -
      rowAction (orbitRows_code_61 2) (sectionMap (binaryVectorOfMask 8 61)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_61_1_2 :
    rowAction (orbitRows_code_61 1) (sectionMap (binaryVectorOfMask 8 61)) -
      rowAction (orbitRows_code_61 2) (sectionMap (binaryVectorOfMask 8 61)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_61 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_61 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_61 i) (sectionMap (binaryVectorOfMask 8 61)) -
      rowAction (orbitRows_code_61 j) (sectionMap (binaryVectorOfMask 8 61)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_61_0_1
  · exact sep_61_0_2
  · exact reverse_sep_61 _ _ sep_61_0_1
  · exact False.elim (hij rfl)
  · exact sep_61_1_2
  · exact reverse_sep_61 _ _ sep_61_0_2
  · exact reverse_sep_61 _ _ sep_61_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_61 (i : Fin 3) :
    topPermutation (orbitRows_code_61 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_61 (i : Fin 3) :
    destinationOffset (orbitRows_code_61 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_62 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_62_0_1 :
    rowAction (orbitRows_code_62 0) (sectionMap (binaryVectorOfMask 8 62)) -
      rowAction (orbitRows_code_62 1) (sectionMap (binaryVectorOfMask 8 62)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_62_0_2 :
    rowAction (orbitRows_code_62 0) (sectionMap (binaryVectorOfMask 8 62)) -
      rowAction (orbitRows_code_62 2) (sectionMap (binaryVectorOfMask 8 62)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_62_1_2 :
    rowAction (orbitRows_code_62 1) (sectionMap (binaryVectorOfMask 8 62)) -
      rowAction (orbitRows_code_62 2) (sectionMap (binaryVectorOfMask 8 62)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_62 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_62 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_62 i) (sectionMap (binaryVectorOfMask 8 62)) -
      rowAction (orbitRows_code_62 j) (sectionMap (binaryVectorOfMask 8 62)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_62_0_1
  · exact sep_62_0_2
  · exact reverse_sep_62 _ _ sep_62_0_1
  · exact False.elim (hij rfl)
  · exact sep_62_1_2
  · exact reverse_sep_62 _ _ sep_62_0_2
  · exact reverse_sep_62 _ _ sep_62_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_62 (i : Fin 3) :
    topPermutation (orbitRows_code_62 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_62 (i : Fin 3) :
    destinationOffset (orbitRows_code_62 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_63 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_63_0_1 :
    rowAction (orbitRows_code_63 0) (sectionMap (binaryVectorOfMask 8 63)) -
      rowAction (orbitRows_code_63 1) (sectionMap (binaryVectorOfMask 8 63)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_63_0_2 :
    rowAction (orbitRows_code_63 0) (sectionMap (binaryVectorOfMask 8 63)) -
      rowAction (orbitRows_code_63 2) (sectionMap (binaryVectorOfMask 8 63)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_63_1_2 :
    rowAction (orbitRows_code_63 1) (sectionMap (binaryVectorOfMask 8 63)) -
      rowAction (orbitRows_code_63 2) (sectionMap (binaryVectorOfMask 8 63)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_63 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_63 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_63 i) (sectionMap (binaryVectorOfMask 8 63)) -
      rowAction (orbitRows_code_63 j) (sectionMap (binaryVectorOfMask 8 63)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_63_0_1
  · exact sep_63_0_2
  · exact reverse_sep_63 _ _ sep_63_0_1
  · exact False.elim (hij rfl)
  · exact sep_63_1_2
  · exact reverse_sep_63 _ _ sep_63_0_2
  · exact reverse_sep_63 _ _ sep_63_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_63 (i : Fin 3) :
    topPermutation (orbitRows_code_63 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_63 (i : Fin 3) :
    destinationOffset (orbitRows_code_63 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_64 : Fin 3 → Fin 128 := ![0,4,16]

private theorem sep_64_0_1 :
    rowAction (orbitRows_code_64 0) (sectionMap (binaryVectorOfMask 8 64)) -
      rowAction (orbitRows_code_64 1) (sectionMap (binaryVectorOfMask 8 64)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_64_0_2 :
    rowAction (orbitRows_code_64 0) (sectionMap (binaryVectorOfMask 8 64)) -
      rowAction (orbitRows_code_64 2) (sectionMap (binaryVectorOfMask 8 64)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_64_1_2 :
    rowAction (orbitRows_code_64 1) (sectionMap (binaryVectorOfMask 8 64)) -
      rowAction (orbitRows_code_64 2) (sectionMap (binaryVectorOfMask 8 64)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_64 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_64 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_64 i) (sectionMap (binaryVectorOfMask 8 64)) -
      rowAction (orbitRows_code_64 j) (sectionMap (binaryVectorOfMask 8 64)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_64_0_1
  · exact sep_64_0_2
  · exact reverse_sep_64 _ _ sep_64_0_1
  · exact False.elim (hij rfl)
  · exact sep_64_1_2
  · exact reverse_sep_64 _ _ sep_64_0_2
  · exact reverse_sep_64 _ _ sep_64_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_64 (i : Fin 3) :
    topPermutation (orbitRows_code_64 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_64 (i : Fin 3) :
    destinationOffset (orbitRows_code_64 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_65 : Fin 3 → Fin 128 := ![0,4,16]

private theorem sep_65_0_1 :
    rowAction (orbitRows_code_65 0) (sectionMap (binaryVectorOfMask 8 65)) -
      rowAction (orbitRows_code_65 1) (sectionMap (binaryVectorOfMask 8 65)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_65_0_2 :
    rowAction (orbitRows_code_65 0) (sectionMap (binaryVectorOfMask 8 65)) -
      rowAction (orbitRows_code_65 2) (sectionMap (binaryVectorOfMask 8 65)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_65_1_2 :
    rowAction (orbitRows_code_65 1) (sectionMap (binaryVectorOfMask 8 65)) -
      rowAction (orbitRows_code_65 2) (sectionMap (binaryVectorOfMask 8 65)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_65 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_65 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_65 i) (sectionMap (binaryVectorOfMask 8 65)) -
      rowAction (orbitRows_code_65 j) (sectionMap (binaryVectorOfMask 8 65)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_65_0_1
  · exact sep_65_0_2
  · exact reverse_sep_65 _ _ sep_65_0_1
  · exact False.elim (hij rfl)
  · exact sep_65_1_2
  · exact reverse_sep_65 _ _ sep_65_0_2
  · exact reverse_sep_65 _ _ sep_65_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_65 (i : Fin 3) :
    topPermutation (orbitRows_code_65 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_65 (i : Fin 3) :
    destinationOffset (orbitRows_code_65 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_66 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_66_0_1 :
    rowAction (orbitRows_code_66 0) (sectionMap (binaryVectorOfMask 8 66)) -
      rowAction (orbitRows_code_66 1) (sectionMap (binaryVectorOfMask 8 66)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_66_0_2 :
    rowAction (orbitRows_code_66 0) (sectionMap (binaryVectorOfMask 8 66)) -
      rowAction (orbitRows_code_66 2) (sectionMap (binaryVectorOfMask 8 66)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_66_1_2 :
    rowAction (orbitRows_code_66 1) (sectionMap (binaryVectorOfMask 8 66)) -
      rowAction (orbitRows_code_66 2) (sectionMap (binaryVectorOfMask 8 66)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_66 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_66 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_66 i) (sectionMap (binaryVectorOfMask 8 66)) -
      rowAction (orbitRows_code_66 j) (sectionMap (binaryVectorOfMask 8 66)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_66_0_1
  · exact sep_66_0_2
  · exact reverse_sep_66 _ _ sep_66_0_1
  · exact False.elim (hij rfl)
  · exact sep_66_1_2
  · exact reverse_sep_66 _ _ sep_66_0_2
  · exact reverse_sep_66 _ _ sep_66_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_66 (i : Fin 3) :
    topPermutation (orbitRows_code_66 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_66 (i : Fin 3) :
    destinationOffset (orbitRows_code_66 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_67 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_67_0_1 :
    rowAction (orbitRows_code_67 0) (sectionMap (binaryVectorOfMask 8 67)) -
      rowAction (orbitRows_code_67 1) (sectionMap (binaryVectorOfMask 8 67)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_67_0_2 :
    rowAction (orbitRows_code_67 0) (sectionMap (binaryVectorOfMask 8 67)) -
      rowAction (orbitRows_code_67 2) (sectionMap (binaryVectorOfMask 8 67)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_67_1_2 :
    rowAction (orbitRows_code_67 1) (sectionMap (binaryVectorOfMask 8 67)) -
      rowAction (orbitRows_code_67 2) (sectionMap (binaryVectorOfMask 8 67)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_67 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_67 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_67 i) (sectionMap (binaryVectorOfMask 8 67)) -
      rowAction (orbitRows_code_67 j) (sectionMap (binaryVectorOfMask 8 67)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_67_0_1
  · exact sep_67_0_2
  · exact reverse_sep_67 _ _ sep_67_0_1
  · exact False.elim (hij rfl)
  · exact sep_67_1_2
  · exact reverse_sep_67 _ _ sep_67_0_2
  · exact reverse_sep_67 _ _ sep_67_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_67 (i : Fin 3) :
    topPermutation (orbitRows_code_67 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_67 (i : Fin 3) :
    destinationOffset (orbitRows_code_67 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_68 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_68_0_1 :
    rowAction (orbitRows_code_68 0) (sectionMap (binaryVectorOfMask 8 68)) -
      rowAction (orbitRows_code_68 1) (sectionMap (binaryVectorOfMask 8 68)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_68_0_2 :
    rowAction (orbitRows_code_68 0) (sectionMap (binaryVectorOfMask 8 68)) -
      rowAction (orbitRows_code_68 2) (sectionMap (binaryVectorOfMask 8 68)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_68_1_2 :
    rowAction (orbitRows_code_68 1) (sectionMap (binaryVectorOfMask 8 68)) -
      rowAction (orbitRows_code_68 2) (sectionMap (binaryVectorOfMask 8 68)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_68 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_68 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_68 i) (sectionMap (binaryVectorOfMask 8 68)) -
      rowAction (orbitRows_code_68 j) (sectionMap (binaryVectorOfMask 8 68)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_68_0_1
  · exact sep_68_0_2
  · exact reverse_sep_68 _ _ sep_68_0_1
  · exact False.elim (hij rfl)
  · exact sep_68_1_2
  · exact reverse_sep_68 _ _ sep_68_0_2
  · exact reverse_sep_68 _ _ sep_68_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_68 (i : Fin 3) :
    topPermutation (orbitRows_code_68 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_68 (i : Fin 3) :
    destinationOffset (orbitRows_code_68 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_69 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_69_0_1 :
    rowAction (orbitRows_code_69 0) (sectionMap (binaryVectorOfMask 8 69)) -
      rowAction (orbitRows_code_69 1) (sectionMap (binaryVectorOfMask 8 69)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_69_0_2 :
    rowAction (orbitRows_code_69 0) (sectionMap (binaryVectorOfMask 8 69)) -
      rowAction (orbitRows_code_69 2) (sectionMap (binaryVectorOfMask 8 69)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_69_1_2 :
    rowAction (orbitRows_code_69 1) (sectionMap (binaryVectorOfMask 8 69)) -
      rowAction (orbitRows_code_69 2) (sectionMap (binaryVectorOfMask 8 69)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_69 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_69 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_69 i) (sectionMap (binaryVectorOfMask 8 69)) -
      rowAction (orbitRows_code_69 j) (sectionMap (binaryVectorOfMask 8 69)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_69_0_1
  · exact sep_69_0_2
  · exact reverse_sep_69 _ _ sep_69_0_1
  · exact False.elim (hij rfl)
  · exact sep_69_1_2
  · exact reverse_sep_69 _ _ sep_69_0_2
  · exact reverse_sep_69 _ _ sep_69_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_69 (i : Fin 3) :
    topPermutation (orbitRows_code_69 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_69 (i : Fin 3) :
    destinationOffset (orbitRows_code_69 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_70 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_70_0_1 :
    rowAction (orbitRows_code_70 0) (sectionMap (binaryVectorOfMask 8 70)) -
      rowAction (orbitRows_code_70 1) (sectionMap (binaryVectorOfMask 8 70)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_70_0_2 :
    rowAction (orbitRows_code_70 0) (sectionMap (binaryVectorOfMask 8 70)) -
      rowAction (orbitRows_code_70 2) (sectionMap (binaryVectorOfMask 8 70)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_70_1_2 :
    rowAction (orbitRows_code_70 1) (sectionMap (binaryVectorOfMask 8 70)) -
      rowAction (orbitRows_code_70 2) (sectionMap (binaryVectorOfMask 8 70)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_70 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_70 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_70 i) (sectionMap (binaryVectorOfMask 8 70)) -
      rowAction (orbitRows_code_70 j) (sectionMap (binaryVectorOfMask 8 70)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_70_0_1
  · exact sep_70_0_2
  · exact reverse_sep_70 _ _ sep_70_0_1
  · exact False.elim (hij rfl)
  · exact sep_70_1_2
  · exact reverse_sep_70 _ _ sep_70_0_2
  · exact reverse_sep_70 _ _ sep_70_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_70 (i : Fin 3) :
    topPermutation (orbitRows_code_70 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_70 (i : Fin 3) :
    destinationOffset (orbitRows_code_70 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_71 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_71_0_1 :
    rowAction (orbitRows_code_71 0) (sectionMap (binaryVectorOfMask 8 71)) -
      rowAction (orbitRows_code_71 1) (sectionMap (binaryVectorOfMask 8 71)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_71_0_2 :
    rowAction (orbitRows_code_71 0) (sectionMap (binaryVectorOfMask 8 71)) -
      rowAction (orbitRows_code_71 2) (sectionMap (binaryVectorOfMask 8 71)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_71_1_2 :
    rowAction (orbitRows_code_71 1) (sectionMap (binaryVectorOfMask 8 71)) -
      rowAction (orbitRows_code_71 2) (sectionMap (binaryVectorOfMask 8 71)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_71 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_71 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_71 i) (sectionMap (binaryVectorOfMask 8 71)) -
      rowAction (orbitRows_code_71 j) (sectionMap (binaryVectorOfMask 8 71)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_71_0_1
  · exact sep_71_0_2
  · exact reverse_sep_71 _ _ sep_71_0_1
  · exact False.elim (hij rfl)
  · exact sep_71_1_2
  · exact reverse_sep_71 _ _ sep_71_0_2
  · exact reverse_sep_71 _ _ sep_71_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_71 (i : Fin 3) :
    topPermutation (orbitRows_code_71 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_71 (i : Fin 3) :
    destinationOffset (orbitRows_code_71 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_72 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_72_0_1 :
    rowAction (orbitRows_code_72 0) (sectionMap (binaryVectorOfMask 8 72)) -
      rowAction (orbitRows_code_72 1) (sectionMap (binaryVectorOfMask 8 72)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_72_0_2 :
    rowAction (orbitRows_code_72 0) (sectionMap (binaryVectorOfMask 8 72)) -
      rowAction (orbitRows_code_72 2) (sectionMap (binaryVectorOfMask 8 72)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_72_1_2 :
    rowAction (orbitRows_code_72 1) (sectionMap (binaryVectorOfMask 8 72)) -
      rowAction (orbitRows_code_72 2) (sectionMap (binaryVectorOfMask 8 72)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_72 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_72 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_72 i) (sectionMap (binaryVectorOfMask 8 72)) -
      rowAction (orbitRows_code_72 j) (sectionMap (binaryVectorOfMask 8 72)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_72_0_1
  · exact sep_72_0_2
  · exact reverse_sep_72 _ _ sep_72_0_1
  · exact False.elim (hij rfl)
  · exact sep_72_1_2
  · exact reverse_sep_72 _ _ sep_72_0_2
  · exact reverse_sep_72 _ _ sep_72_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_72 (i : Fin 3) :
    topPermutation (orbitRows_code_72 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_72 (i : Fin 3) :
    destinationOffset (orbitRows_code_72 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_73 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_73_0_1 :
    rowAction (orbitRows_code_73 0) (sectionMap (binaryVectorOfMask 8 73)) -
      rowAction (orbitRows_code_73 1) (sectionMap (binaryVectorOfMask 8 73)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_73_0_2 :
    rowAction (orbitRows_code_73 0) (sectionMap (binaryVectorOfMask 8 73)) -
      rowAction (orbitRows_code_73 2) (sectionMap (binaryVectorOfMask 8 73)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_73_1_2 :
    rowAction (orbitRows_code_73 1) (sectionMap (binaryVectorOfMask 8 73)) -
      rowAction (orbitRows_code_73 2) (sectionMap (binaryVectorOfMask 8 73)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_73 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_73 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_73 i) (sectionMap (binaryVectorOfMask 8 73)) -
      rowAction (orbitRows_code_73 j) (sectionMap (binaryVectorOfMask 8 73)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_73_0_1
  · exact sep_73_0_2
  · exact reverse_sep_73 _ _ sep_73_0_1
  · exact False.elim (hij rfl)
  · exact sep_73_1_2
  · exact reverse_sep_73 _ _ sep_73_0_2
  · exact reverse_sep_73 _ _ sep_73_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_73 (i : Fin 3) :
    topPermutation (orbitRows_code_73 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_73 (i : Fin 3) :
    destinationOffset (orbitRows_code_73 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_74 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_74_0_1 :
    rowAction (orbitRows_code_74 0) (sectionMap (binaryVectorOfMask 8 74)) -
      rowAction (orbitRows_code_74 1) (sectionMap (binaryVectorOfMask 8 74)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_74_0_2 :
    rowAction (orbitRows_code_74 0) (sectionMap (binaryVectorOfMask 8 74)) -
      rowAction (orbitRows_code_74 2) (sectionMap (binaryVectorOfMask 8 74)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_74_1_2 :
    rowAction (orbitRows_code_74 1) (sectionMap (binaryVectorOfMask 8 74)) -
      rowAction (orbitRows_code_74 2) (sectionMap (binaryVectorOfMask 8 74)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_74 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_74 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_74 i) (sectionMap (binaryVectorOfMask 8 74)) -
      rowAction (orbitRows_code_74 j) (sectionMap (binaryVectorOfMask 8 74)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_74_0_1
  · exact sep_74_0_2
  · exact reverse_sep_74 _ _ sep_74_0_1
  · exact False.elim (hij rfl)
  · exact sep_74_1_2
  · exact reverse_sep_74 _ _ sep_74_0_2
  · exact reverse_sep_74 _ _ sep_74_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_74 (i : Fin 3) :
    topPermutation (orbitRows_code_74 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_74 (i : Fin 3) :
    destinationOffset (orbitRows_code_74 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_75 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_75_0_1 :
    rowAction (orbitRows_code_75 0) (sectionMap (binaryVectorOfMask 8 75)) -
      rowAction (orbitRows_code_75 1) (sectionMap (binaryVectorOfMask 8 75)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_75_0_2 :
    rowAction (orbitRows_code_75 0) (sectionMap (binaryVectorOfMask 8 75)) -
      rowAction (orbitRows_code_75 2) (sectionMap (binaryVectorOfMask 8 75)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_75_1_2 :
    rowAction (orbitRows_code_75 1) (sectionMap (binaryVectorOfMask 8 75)) -
      rowAction (orbitRows_code_75 2) (sectionMap (binaryVectorOfMask 8 75)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_75 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_75 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_75 i) (sectionMap (binaryVectorOfMask 8 75)) -
      rowAction (orbitRows_code_75 j) (sectionMap (binaryVectorOfMask 8 75)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_75_0_1
  · exact sep_75_0_2
  · exact reverse_sep_75 _ _ sep_75_0_1
  · exact False.elim (hij rfl)
  · exact sep_75_1_2
  · exact reverse_sep_75 _ _ sep_75_0_2
  · exact reverse_sep_75 _ _ sep_75_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_75 (i : Fin 3) :
    topPermutation (orbitRows_code_75 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_75 (i : Fin 3) :
    destinationOffset (orbitRows_code_75 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_76 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_76_0_1 :
    rowAction (orbitRows_code_76 0) (sectionMap (binaryVectorOfMask 8 76)) -
      rowAction (orbitRows_code_76 1) (sectionMap (binaryVectorOfMask 8 76)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_76_0_2 :
    rowAction (orbitRows_code_76 0) (sectionMap (binaryVectorOfMask 8 76)) -
      rowAction (orbitRows_code_76 2) (sectionMap (binaryVectorOfMask 8 76)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_76_1_2 :
    rowAction (orbitRows_code_76 1) (sectionMap (binaryVectorOfMask 8 76)) -
      rowAction (orbitRows_code_76 2) (sectionMap (binaryVectorOfMask 8 76)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_76 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_76 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_76 i) (sectionMap (binaryVectorOfMask 8 76)) -
      rowAction (orbitRows_code_76 j) (sectionMap (binaryVectorOfMask 8 76)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_76_0_1
  · exact sep_76_0_2
  · exact reverse_sep_76 _ _ sep_76_0_1
  · exact False.elim (hij rfl)
  · exact sep_76_1_2
  · exact reverse_sep_76 _ _ sep_76_0_2
  · exact reverse_sep_76 _ _ sep_76_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_76 (i : Fin 3) :
    topPermutation (orbitRows_code_76 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_76 (i : Fin 3) :
    destinationOffset (orbitRows_code_76 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_77 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_77_0_1 :
    rowAction (orbitRows_code_77 0) (sectionMap (binaryVectorOfMask 8 77)) -
      rowAction (orbitRows_code_77 1) (sectionMap (binaryVectorOfMask 8 77)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_77_0_2 :
    rowAction (orbitRows_code_77 0) (sectionMap (binaryVectorOfMask 8 77)) -
      rowAction (orbitRows_code_77 2) (sectionMap (binaryVectorOfMask 8 77)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_77_1_2 :
    rowAction (orbitRows_code_77 1) (sectionMap (binaryVectorOfMask 8 77)) -
      rowAction (orbitRows_code_77 2) (sectionMap (binaryVectorOfMask 8 77)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_77 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_77 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_77 i) (sectionMap (binaryVectorOfMask 8 77)) -
      rowAction (orbitRows_code_77 j) (sectionMap (binaryVectorOfMask 8 77)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_77_0_1
  · exact sep_77_0_2
  · exact reverse_sep_77 _ _ sep_77_0_1
  · exact False.elim (hij rfl)
  · exact sep_77_1_2
  · exact reverse_sep_77 _ _ sep_77_0_2
  · exact reverse_sep_77 _ _ sep_77_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_77 (i : Fin 3) :
    topPermutation (orbitRows_code_77 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_77 (i : Fin 3) :
    destinationOffset (orbitRows_code_77 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_78 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_78_0_1 :
    rowAction (orbitRows_code_78 0) (sectionMap (binaryVectorOfMask 8 78)) -
      rowAction (orbitRows_code_78 1) (sectionMap (binaryVectorOfMask 8 78)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_78_0_2 :
    rowAction (orbitRows_code_78 0) (sectionMap (binaryVectorOfMask 8 78)) -
      rowAction (orbitRows_code_78 2) (sectionMap (binaryVectorOfMask 8 78)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_78_1_2 :
    rowAction (orbitRows_code_78 1) (sectionMap (binaryVectorOfMask 8 78)) -
      rowAction (orbitRows_code_78 2) (sectionMap (binaryVectorOfMask 8 78)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_78 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_78 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_78 i) (sectionMap (binaryVectorOfMask 8 78)) -
      rowAction (orbitRows_code_78 j) (sectionMap (binaryVectorOfMask 8 78)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_78_0_1
  · exact sep_78_0_2
  · exact reverse_sep_78 _ _ sep_78_0_1
  · exact False.elim (hij rfl)
  · exact sep_78_1_2
  · exact reverse_sep_78 _ _ sep_78_0_2
  · exact reverse_sep_78 _ _ sep_78_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_78 (i : Fin 3) :
    topPermutation (orbitRows_code_78 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_78 (i : Fin 3) :
    destinationOffset (orbitRows_code_78 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_79 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_79_0_1 :
    rowAction (orbitRows_code_79 0) (sectionMap (binaryVectorOfMask 8 79)) -
      rowAction (orbitRows_code_79 1) (sectionMap (binaryVectorOfMask 8 79)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_79_0_2 :
    rowAction (orbitRows_code_79 0) (sectionMap (binaryVectorOfMask 8 79)) -
      rowAction (orbitRows_code_79 2) (sectionMap (binaryVectorOfMask 8 79)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_79_1_2 :
    rowAction (orbitRows_code_79 1) (sectionMap (binaryVectorOfMask 8 79)) -
      rowAction (orbitRows_code_79 2) (sectionMap (binaryVectorOfMask 8 79)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_79 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_79 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_79 i) (sectionMap (binaryVectorOfMask 8 79)) -
      rowAction (orbitRows_code_79 j) (sectionMap (binaryVectorOfMask 8 79)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_79_0_1
  · exact sep_79_0_2
  · exact reverse_sep_79 _ _ sep_79_0_1
  · exact False.elim (hij rfl)
  · exact sep_79_1_2
  · exact reverse_sep_79 _ _ sep_79_0_2
  · exact reverse_sep_79 _ _ sep_79_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_79 (i : Fin 3) :
    topPermutation (orbitRows_code_79 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_79 (i : Fin 3) :
    destinationOffset (orbitRows_code_79 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_80 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_80_0_1 :
    rowAction (orbitRows_code_80 0) (sectionMap (binaryVectorOfMask 8 80)) -
      rowAction (orbitRows_code_80 1) (sectionMap (binaryVectorOfMask 8 80)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_80_0_2 :
    rowAction (orbitRows_code_80 0) (sectionMap (binaryVectorOfMask 8 80)) -
      rowAction (orbitRows_code_80 2) (sectionMap (binaryVectorOfMask 8 80)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_80_1_2 :
    rowAction (orbitRows_code_80 1) (sectionMap (binaryVectorOfMask 8 80)) -
      rowAction (orbitRows_code_80 2) (sectionMap (binaryVectorOfMask 8 80)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_80 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_80 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_80 i) (sectionMap (binaryVectorOfMask 8 80)) -
      rowAction (orbitRows_code_80 j) (sectionMap (binaryVectorOfMask 8 80)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_80_0_1
  · exact sep_80_0_2
  · exact reverse_sep_80 _ _ sep_80_0_1
  · exact False.elim (hij rfl)
  · exact sep_80_1_2
  · exact reverse_sep_80 _ _ sep_80_0_2
  · exact reverse_sep_80 _ _ sep_80_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_80 (i : Fin 3) :
    topPermutation (orbitRows_code_80 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_80 (i : Fin 3) :
    destinationOffset (orbitRows_code_80 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_81 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_81_0_1 :
    rowAction (orbitRows_code_81 0) (sectionMap (binaryVectorOfMask 8 81)) -
      rowAction (orbitRows_code_81 1) (sectionMap (binaryVectorOfMask 8 81)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_81_0_2 :
    rowAction (orbitRows_code_81 0) (sectionMap (binaryVectorOfMask 8 81)) -
      rowAction (orbitRows_code_81 2) (sectionMap (binaryVectorOfMask 8 81)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_81_1_2 :
    rowAction (orbitRows_code_81 1) (sectionMap (binaryVectorOfMask 8 81)) -
      rowAction (orbitRows_code_81 2) (sectionMap (binaryVectorOfMask 8 81)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_81 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_81 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_81 i) (sectionMap (binaryVectorOfMask 8 81)) -
      rowAction (orbitRows_code_81 j) (sectionMap (binaryVectorOfMask 8 81)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_81_0_1
  · exact sep_81_0_2
  · exact reverse_sep_81 _ _ sep_81_0_1
  · exact False.elim (hij rfl)
  · exact sep_81_1_2
  · exact reverse_sep_81 _ _ sep_81_0_2
  · exact reverse_sep_81 _ _ sep_81_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_81 (i : Fin 3) :
    topPermutation (orbitRows_code_81 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_81 (i : Fin 3) :
    destinationOffset (orbitRows_code_81 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_82 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_82_0_1 :
    rowAction (orbitRows_code_82 0) (sectionMap (binaryVectorOfMask 8 82)) -
      rowAction (orbitRows_code_82 1) (sectionMap (binaryVectorOfMask 8 82)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_82_0_2 :
    rowAction (orbitRows_code_82 0) (sectionMap (binaryVectorOfMask 8 82)) -
      rowAction (orbitRows_code_82 2) (sectionMap (binaryVectorOfMask 8 82)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_82_1_2 :
    rowAction (orbitRows_code_82 1) (sectionMap (binaryVectorOfMask 8 82)) -
      rowAction (orbitRows_code_82 2) (sectionMap (binaryVectorOfMask 8 82)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_82 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_82 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_82 i) (sectionMap (binaryVectorOfMask 8 82)) -
      rowAction (orbitRows_code_82 j) (sectionMap (binaryVectorOfMask 8 82)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_82_0_1
  · exact sep_82_0_2
  · exact reverse_sep_82 _ _ sep_82_0_1
  · exact False.elim (hij rfl)
  · exact sep_82_1_2
  · exact reverse_sep_82 _ _ sep_82_0_2
  · exact reverse_sep_82 _ _ sep_82_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_82 (i : Fin 3) :
    topPermutation (orbitRows_code_82 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_82 (i : Fin 3) :
    destinationOffset (orbitRows_code_82 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_83 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_83_0_1 :
    rowAction (orbitRows_code_83 0) (sectionMap (binaryVectorOfMask 8 83)) -
      rowAction (orbitRows_code_83 1) (sectionMap (binaryVectorOfMask 8 83)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_83_0_2 :
    rowAction (orbitRows_code_83 0) (sectionMap (binaryVectorOfMask 8 83)) -
      rowAction (orbitRows_code_83 2) (sectionMap (binaryVectorOfMask 8 83)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_83_1_2 :
    rowAction (orbitRows_code_83 1) (sectionMap (binaryVectorOfMask 8 83)) -
      rowAction (orbitRows_code_83 2) (sectionMap (binaryVectorOfMask 8 83)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_83 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_83 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_83 i) (sectionMap (binaryVectorOfMask 8 83)) -
      rowAction (orbitRows_code_83 j) (sectionMap (binaryVectorOfMask 8 83)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_83_0_1
  · exact sep_83_0_2
  · exact reverse_sep_83 _ _ sep_83_0_1
  · exact False.elim (hij rfl)
  · exact sep_83_1_2
  · exact reverse_sep_83 _ _ sep_83_0_2
  · exact reverse_sep_83 _ _ sep_83_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_83 (i : Fin 3) :
    topPermutation (orbitRows_code_83 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_83 (i : Fin 3) :
    destinationOffset (orbitRows_code_83 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_84 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_84_0_1 :
    rowAction (orbitRows_code_84 0) (sectionMap (binaryVectorOfMask 8 84)) -
      rowAction (orbitRows_code_84 1) (sectionMap (binaryVectorOfMask 8 84)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_84_0_2 :
    rowAction (orbitRows_code_84 0) (sectionMap (binaryVectorOfMask 8 84)) -
      rowAction (orbitRows_code_84 2) (sectionMap (binaryVectorOfMask 8 84)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_84_1_2 :
    rowAction (orbitRows_code_84 1) (sectionMap (binaryVectorOfMask 8 84)) -
      rowAction (orbitRows_code_84 2) (sectionMap (binaryVectorOfMask 8 84)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_84 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_84 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_84 i) (sectionMap (binaryVectorOfMask 8 84)) -
      rowAction (orbitRows_code_84 j) (sectionMap (binaryVectorOfMask 8 84)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_84_0_1
  · exact sep_84_0_2
  · exact reverse_sep_84 _ _ sep_84_0_1
  · exact False.elim (hij rfl)
  · exact sep_84_1_2
  · exact reverse_sep_84 _ _ sep_84_0_2
  · exact reverse_sep_84 _ _ sep_84_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_84 (i : Fin 3) :
    topPermutation (orbitRows_code_84 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_84 (i : Fin 3) :
    destinationOffset (orbitRows_code_84 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_85 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_85_0_1 :
    rowAction (orbitRows_code_85 0) (sectionMap (binaryVectorOfMask 8 85)) -
      rowAction (orbitRows_code_85 1) (sectionMap (binaryVectorOfMask 8 85)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_85_0_2 :
    rowAction (orbitRows_code_85 0) (sectionMap (binaryVectorOfMask 8 85)) -
      rowAction (orbitRows_code_85 2) (sectionMap (binaryVectorOfMask 8 85)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_85_1_2 :
    rowAction (orbitRows_code_85 1) (sectionMap (binaryVectorOfMask 8 85)) -
      rowAction (orbitRows_code_85 2) (sectionMap (binaryVectorOfMask 8 85)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_85 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_85 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_85 i) (sectionMap (binaryVectorOfMask 8 85)) -
      rowAction (orbitRows_code_85 j) (sectionMap (binaryVectorOfMask 8 85)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_85_0_1
  · exact sep_85_0_2
  · exact reverse_sep_85 _ _ sep_85_0_1
  · exact False.elim (hij rfl)
  · exact sep_85_1_2
  · exact reverse_sep_85 _ _ sep_85_0_2
  · exact reverse_sep_85 _ _ sep_85_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_85 (i : Fin 3) :
    topPermutation (orbitRows_code_85 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_85 (i : Fin 3) :
    destinationOffset (orbitRows_code_85 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_86 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_86_0_1 :
    rowAction (orbitRows_code_86 0) (sectionMap (binaryVectorOfMask 8 86)) -
      rowAction (orbitRows_code_86 1) (sectionMap (binaryVectorOfMask 8 86)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_86_0_2 :
    rowAction (orbitRows_code_86 0) (sectionMap (binaryVectorOfMask 8 86)) -
      rowAction (orbitRows_code_86 2) (sectionMap (binaryVectorOfMask 8 86)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_86_1_2 :
    rowAction (orbitRows_code_86 1) (sectionMap (binaryVectorOfMask 8 86)) -
      rowAction (orbitRows_code_86 2) (sectionMap (binaryVectorOfMask 8 86)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_86 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_86 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_86 i) (sectionMap (binaryVectorOfMask 8 86)) -
      rowAction (orbitRows_code_86 j) (sectionMap (binaryVectorOfMask 8 86)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_86_0_1
  · exact sep_86_0_2
  · exact reverse_sep_86 _ _ sep_86_0_1
  · exact False.elim (hij rfl)
  · exact sep_86_1_2
  · exact reverse_sep_86 _ _ sep_86_0_2
  · exact reverse_sep_86 _ _ sep_86_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_86 (i : Fin 3) :
    topPermutation (orbitRows_code_86 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_86 (i : Fin 3) :
    destinationOffset (orbitRows_code_86 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_87 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_87_0_1 :
    rowAction (orbitRows_code_87 0) (sectionMap (binaryVectorOfMask 8 87)) -
      rowAction (orbitRows_code_87 1) (sectionMap (binaryVectorOfMask 8 87)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_87_0_2 :
    rowAction (orbitRows_code_87 0) (sectionMap (binaryVectorOfMask 8 87)) -
      rowAction (orbitRows_code_87 2) (sectionMap (binaryVectorOfMask 8 87)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_87_1_2 :
    rowAction (orbitRows_code_87 1) (sectionMap (binaryVectorOfMask 8 87)) -
      rowAction (orbitRows_code_87 2) (sectionMap (binaryVectorOfMask 8 87)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_87 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_87 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_87 i) (sectionMap (binaryVectorOfMask 8 87)) -
      rowAction (orbitRows_code_87 j) (sectionMap (binaryVectorOfMask 8 87)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_87_0_1
  · exact sep_87_0_2
  · exact reverse_sep_87 _ _ sep_87_0_1
  · exact False.elim (hij rfl)
  · exact sep_87_1_2
  · exact reverse_sep_87 _ _ sep_87_0_2
  · exact reverse_sep_87 _ _ sep_87_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_87 (i : Fin 3) :
    topPermutation (orbitRows_code_87 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_87 (i : Fin 3) :
    destinationOffset (orbitRows_code_87 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_88 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_88_0_1 :
    rowAction (orbitRows_code_88 0) (sectionMap (binaryVectorOfMask 8 88)) -
      rowAction (orbitRows_code_88 1) (sectionMap (binaryVectorOfMask 8 88)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_88_0_2 :
    rowAction (orbitRows_code_88 0) (sectionMap (binaryVectorOfMask 8 88)) -
      rowAction (orbitRows_code_88 2) (sectionMap (binaryVectorOfMask 8 88)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_88_1_2 :
    rowAction (orbitRows_code_88 1) (sectionMap (binaryVectorOfMask 8 88)) -
      rowAction (orbitRows_code_88 2) (sectionMap (binaryVectorOfMask 8 88)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_88 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_88 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_88 i) (sectionMap (binaryVectorOfMask 8 88)) -
      rowAction (orbitRows_code_88 j) (sectionMap (binaryVectorOfMask 8 88)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_88_0_1
  · exact sep_88_0_2
  · exact reverse_sep_88 _ _ sep_88_0_1
  · exact False.elim (hij rfl)
  · exact sep_88_1_2
  · exact reverse_sep_88 _ _ sep_88_0_2
  · exact reverse_sep_88 _ _ sep_88_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_88 (i : Fin 3) :
    topPermutation (orbitRows_code_88 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_88 (i : Fin 3) :
    destinationOffset (orbitRows_code_88 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_89 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_89_0_1 :
    rowAction (orbitRows_code_89 0) (sectionMap (binaryVectorOfMask 8 89)) -
      rowAction (orbitRows_code_89 1) (sectionMap (binaryVectorOfMask 8 89)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_89_0_2 :
    rowAction (orbitRows_code_89 0) (sectionMap (binaryVectorOfMask 8 89)) -
      rowAction (orbitRows_code_89 2) (sectionMap (binaryVectorOfMask 8 89)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_89_1_2 :
    rowAction (orbitRows_code_89 1) (sectionMap (binaryVectorOfMask 8 89)) -
      rowAction (orbitRows_code_89 2) (sectionMap (binaryVectorOfMask 8 89)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_89 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_89 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_89 i) (sectionMap (binaryVectorOfMask 8 89)) -
      rowAction (orbitRows_code_89 j) (sectionMap (binaryVectorOfMask 8 89)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_89_0_1
  · exact sep_89_0_2
  · exact reverse_sep_89 _ _ sep_89_0_1
  · exact False.elim (hij rfl)
  · exact sep_89_1_2
  · exact reverse_sep_89 _ _ sep_89_0_2
  · exact reverse_sep_89 _ _ sep_89_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_89 (i : Fin 3) :
    topPermutation (orbitRows_code_89 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_89 (i : Fin 3) :
    destinationOffset (orbitRows_code_89 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_90 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_90_0_1 :
    rowAction (orbitRows_code_90 0) (sectionMap (binaryVectorOfMask 8 90)) -
      rowAction (orbitRows_code_90 1) (sectionMap (binaryVectorOfMask 8 90)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_90_0_2 :
    rowAction (orbitRows_code_90 0) (sectionMap (binaryVectorOfMask 8 90)) -
      rowAction (orbitRows_code_90 2) (sectionMap (binaryVectorOfMask 8 90)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_90_1_2 :
    rowAction (orbitRows_code_90 1) (sectionMap (binaryVectorOfMask 8 90)) -
      rowAction (orbitRows_code_90 2) (sectionMap (binaryVectorOfMask 8 90)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_90 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_90 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_90 i) (sectionMap (binaryVectorOfMask 8 90)) -
      rowAction (orbitRows_code_90 j) (sectionMap (binaryVectorOfMask 8 90)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_90_0_1
  · exact sep_90_0_2
  · exact reverse_sep_90 _ _ sep_90_0_1
  · exact False.elim (hij rfl)
  · exact sep_90_1_2
  · exact reverse_sep_90 _ _ sep_90_0_2
  · exact reverse_sep_90 _ _ sep_90_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_90 (i : Fin 3) :
    topPermutation (orbitRows_code_90 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_90 (i : Fin 3) :
    destinationOffset (orbitRows_code_90 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_91 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_91_0_1 :
    rowAction (orbitRows_code_91 0) (sectionMap (binaryVectorOfMask 8 91)) -
      rowAction (orbitRows_code_91 1) (sectionMap (binaryVectorOfMask 8 91)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_91_0_2 :
    rowAction (orbitRows_code_91 0) (sectionMap (binaryVectorOfMask 8 91)) -
      rowAction (orbitRows_code_91 2) (sectionMap (binaryVectorOfMask 8 91)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_91_1_2 :
    rowAction (orbitRows_code_91 1) (sectionMap (binaryVectorOfMask 8 91)) -
      rowAction (orbitRows_code_91 2) (sectionMap (binaryVectorOfMask 8 91)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_91 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_91 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_91 i) (sectionMap (binaryVectorOfMask 8 91)) -
      rowAction (orbitRows_code_91 j) (sectionMap (binaryVectorOfMask 8 91)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_91_0_1
  · exact sep_91_0_2
  · exact reverse_sep_91 _ _ sep_91_0_1
  · exact False.elim (hij rfl)
  · exact sep_91_1_2
  · exact reverse_sep_91 _ _ sep_91_0_2
  · exact reverse_sep_91 _ _ sep_91_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_91 (i : Fin 3) :
    topPermutation (orbitRows_code_91 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_91 (i : Fin 3) :
    destinationOffset (orbitRows_code_91 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_92 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_92_0_1 :
    rowAction (orbitRows_code_92 0) (sectionMap (binaryVectorOfMask 8 92)) -
      rowAction (orbitRows_code_92 1) (sectionMap (binaryVectorOfMask 8 92)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_92_0_2 :
    rowAction (orbitRows_code_92 0) (sectionMap (binaryVectorOfMask 8 92)) -
      rowAction (orbitRows_code_92 2) (sectionMap (binaryVectorOfMask 8 92)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_92_1_2 :
    rowAction (orbitRows_code_92 1) (sectionMap (binaryVectorOfMask 8 92)) -
      rowAction (orbitRows_code_92 2) (sectionMap (binaryVectorOfMask 8 92)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_92 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_92 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_92 i) (sectionMap (binaryVectorOfMask 8 92)) -
      rowAction (orbitRows_code_92 j) (sectionMap (binaryVectorOfMask 8 92)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_92_0_1
  · exact sep_92_0_2
  · exact reverse_sep_92 _ _ sep_92_0_1
  · exact False.elim (hij rfl)
  · exact sep_92_1_2
  · exact reverse_sep_92 _ _ sep_92_0_2
  · exact reverse_sep_92 _ _ sep_92_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_92 (i : Fin 3) :
    topPermutation (orbitRows_code_92 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_92 (i : Fin 3) :
    destinationOffset (orbitRows_code_92 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_93 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_93_0_1 :
    rowAction (orbitRows_code_93 0) (sectionMap (binaryVectorOfMask 8 93)) -
      rowAction (orbitRows_code_93 1) (sectionMap (binaryVectorOfMask 8 93)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_93_0_2 :
    rowAction (orbitRows_code_93 0) (sectionMap (binaryVectorOfMask 8 93)) -
      rowAction (orbitRows_code_93 2) (sectionMap (binaryVectorOfMask 8 93)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_93_1_2 :
    rowAction (orbitRows_code_93 1) (sectionMap (binaryVectorOfMask 8 93)) -
      rowAction (orbitRows_code_93 2) (sectionMap (binaryVectorOfMask 8 93)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_93 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_93 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_93 i) (sectionMap (binaryVectorOfMask 8 93)) -
      rowAction (orbitRows_code_93 j) (sectionMap (binaryVectorOfMask 8 93)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_93_0_1
  · exact sep_93_0_2
  · exact reverse_sep_93 _ _ sep_93_0_1
  · exact False.elim (hij rfl)
  · exact sep_93_1_2
  · exact reverse_sep_93 _ _ sep_93_0_2
  · exact reverse_sep_93 _ _ sep_93_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_93 (i : Fin 3) :
    topPermutation (orbitRows_code_93 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_93 (i : Fin 3) :
    destinationOffset (orbitRows_code_93 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_94 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_94_0_1 :
    rowAction (orbitRows_code_94 0) (sectionMap (binaryVectorOfMask 8 94)) -
      rowAction (orbitRows_code_94 1) (sectionMap (binaryVectorOfMask 8 94)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_94_0_2 :
    rowAction (orbitRows_code_94 0) (sectionMap (binaryVectorOfMask 8 94)) -
      rowAction (orbitRows_code_94 2) (sectionMap (binaryVectorOfMask 8 94)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_94_1_2 :
    rowAction (orbitRows_code_94 1) (sectionMap (binaryVectorOfMask 8 94)) -
      rowAction (orbitRows_code_94 2) (sectionMap (binaryVectorOfMask 8 94)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_94 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_94 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_94 i) (sectionMap (binaryVectorOfMask 8 94)) -
      rowAction (orbitRows_code_94 j) (sectionMap (binaryVectorOfMask 8 94)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_94_0_1
  · exact sep_94_0_2
  · exact reverse_sep_94 _ _ sep_94_0_1
  · exact False.elim (hij rfl)
  · exact sep_94_1_2
  · exact reverse_sep_94 _ _ sep_94_0_2
  · exact reverse_sep_94 _ _ sep_94_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_94 (i : Fin 3) :
    topPermutation (orbitRows_code_94 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_94 (i : Fin 3) :
    destinationOffset (orbitRows_code_94 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_95 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_95_0_1 :
    rowAction (orbitRows_code_95 0) (sectionMap (binaryVectorOfMask 8 95)) -
      rowAction (orbitRows_code_95 1) (sectionMap (binaryVectorOfMask 8 95)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_95_0_2 :
    rowAction (orbitRows_code_95 0) (sectionMap (binaryVectorOfMask 8 95)) -
      rowAction (orbitRows_code_95 2) (sectionMap (binaryVectorOfMask 8 95)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_95_1_2 :
    rowAction (orbitRows_code_95 1) (sectionMap (binaryVectorOfMask 8 95)) -
      rowAction (orbitRows_code_95 2) (sectionMap (binaryVectorOfMask 8 95)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_95 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_95 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_95 i) (sectionMap (binaryVectorOfMask 8 95)) -
      rowAction (orbitRows_code_95 j) (sectionMap (binaryVectorOfMask 8 95)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_95_0_1
  · exact sep_95_0_2
  · exact reverse_sep_95 _ _ sep_95_0_1
  · exact False.elim (hij rfl)
  · exact sep_95_1_2
  · exact reverse_sep_95 _ _ sep_95_0_2
  · exact reverse_sep_95 _ _ sep_95_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_95 (i : Fin 3) :
    topPermutation (orbitRows_code_95 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_95 (i : Fin 3) :
    destinationOffset (orbitRows_code_95 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_96 : Fin 3 → Fin 128 := ![0,4,8]

private theorem sep_96_0_1 :
    rowAction (orbitRows_code_96 0) (sectionMap (binaryVectorOfMask 8 96)) -
      rowAction (orbitRows_code_96 1) (sectionMap (binaryVectorOfMask 8 96)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_96_0_2 :
    rowAction (orbitRows_code_96 0) (sectionMap (binaryVectorOfMask 8 96)) -
      rowAction (orbitRows_code_96 2) (sectionMap (binaryVectorOfMask 8 96)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_96_1_2 :
    rowAction (orbitRows_code_96 1) (sectionMap (binaryVectorOfMask 8 96)) -
      rowAction (orbitRows_code_96 2) (sectionMap (binaryVectorOfMask 8 96)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_96 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_96 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_96 i) (sectionMap (binaryVectorOfMask 8 96)) -
      rowAction (orbitRows_code_96 j) (sectionMap (binaryVectorOfMask 8 96)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_96_0_1
  · exact sep_96_0_2
  · exact reverse_sep_96 _ _ sep_96_0_1
  · exact False.elim (hij rfl)
  · exact sep_96_1_2
  · exact reverse_sep_96 _ _ sep_96_0_2
  · exact reverse_sep_96 _ _ sep_96_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_96 (i : Fin 3) :
    topPermutation (orbitRows_code_96 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_96 (i : Fin 3) :
    destinationOffset (orbitRows_code_96 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_97 : Fin 3 → Fin 128 := ![0,4,8]

private theorem sep_97_0_1 :
    rowAction (orbitRows_code_97 0) (sectionMap (binaryVectorOfMask 8 97)) -
      rowAction (orbitRows_code_97 1) (sectionMap (binaryVectorOfMask 8 97)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_97_0_2 :
    rowAction (orbitRows_code_97 0) (sectionMap (binaryVectorOfMask 8 97)) -
      rowAction (orbitRows_code_97 2) (sectionMap (binaryVectorOfMask 8 97)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_97_1_2 :
    rowAction (orbitRows_code_97 1) (sectionMap (binaryVectorOfMask 8 97)) -
      rowAction (orbitRows_code_97 2) (sectionMap (binaryVectorOfMask 8 97)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_97 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_97 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_97 i) (sectionMap (binaryVectorOfMask 8 97)) -
      rowAction (orbitRows_code_97 j) (sectionMap (binaryVectorOfMask 8 97)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_97_0_1
  · exact sep_97_0_2
  · exact reverse_sep_97 _ _ sep_97_0_1
  · exact False.elim (hij rfl)
  · exact sep_97_1_2
  · exact reverse_sep_97 _ _ sep_97_0_2
  · exact reverse_sep_97 _ _ sep_97_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_97 (i : Fin 3) :
    topPermutation (orbitRows_code_97 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_97 (i : Fin 3) :
    destinationOffset (orbitRows_code_97 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_98 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_98_0_1 :
    rowAction (orbitRows_code_98 0) (sectionMap (binaryVectorOfMask 8 98)) -
      rowAction (orbitRows_code_98 1) (sectionMap (binaryVectorOfMask 8 98)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_98_0_2 :
    rowAction (orbitRows_code_98 0) (sectionMap (binaryVectorOfMask 8 98)) -
      rowAction (orbitRows_code_98 2) (sectionMap (binaryVectorOfMask 8 98)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_98_1_2 :
    rowAction (orbitRows_code_98 1) (sectionMap (binaryVectorOfMask 8 98)) -
      rowAction (orbitRows_code_98 2) (sectionMap (binaryVectorOfMask 8 98)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_98 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_98 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_98 i) (sectionMap (binaryVectorOfMask 8 98)) -
      rowAction (orbitRows_code_98 j) (sectionMap (binaryVectorOfMask 8 98)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_98_0_1
  · exact sep_98_0_2
  · exact reverse_sep_98 _ _ sep_98_0_1
  · exact False.elim (hij rfl)
  · exact sep_98_1_2
  · exact reverse_sep_98 _ _ sep_98_0_2
  · exact reverse_sep_98 _ _ sep_98_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_98 (i : Fin 3) :
    topPermutation (orbitRows_code_98 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_98 (i : Fin 3) :
    destinationOffset (orbitRows_code_98 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_99 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_99_0_1 :
    rowAction (orbitRows_code_99 0) (sectionMap (binaryVectorOfMask 8 99)) -
      rowAction (orbitRows_code_99 1) (sectionMap (binaryVectorOfMask 8 99)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_99_0_2 :
    rowAction (orbitRows_code_99 0) (sectionMap (binaryVectorOfMask 8 99)) -
      rowAction (orbitRows_code_99 2) (sectionMap (binaryVectorOfMask 8 99)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_99_1_2 :
    rowAction (orbitRows_code_99 1) (sectionMap (binaryVectorOfMask 8 99)) -
      rowAction (orbitRows_code_99 2) (sectionMap (binaryVectorOfMask 8 99)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_99 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_99 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_99 i) (sectionMap (binaryVectorOfMask 8 99)) -
      rowAction (orbitRows_code_99 j) (sectionMap (binaryVectorOfMask 8 99)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_99_0_1
  · exact sep_99_0_2
  · exact reverse_sep_99 _ _ sep_99_0_1
  · exact False.elim (hij rfl)
  · exact sep_99_1_2
  · exact reverse_sep_99 _ _ sep_99_0_2
  · exact reverse_sep_99 _ _ sep_99_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_99 (i : Fin 3) :
    topPermutation (orbitRows_code_99 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_99 (i : Fin 3) :
    destinationOffset (orbitRows_code_99 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_100 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_100_0_1 :
    rowAction (orbitRows_code_100 0) (sectionMap (binaryVectorOfMask 8 100)) -
      rowAction (orbitRows_code_100 1) (sectionMap (binaryVectorOfMask 8 100)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_100_0_2 :
    rowAction (orbitRows_code_100 0) (sectionMap (binaryVectorOfMask 8 100)) -
      rowAction (orbitRows_code_100 2) (sectionMap (binaryVectorOfMask 8 100)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_100_1_2 :
    rowAction (orbitRows_code_100 1) (sectionMap (binaryVectorOfMask 8 100)) -
      rowAction (orbitRows_code_100 2) (sectionMap (binaryVectorOfMask 8 100)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_100 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_100 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_100 i) (sectionMap (binaryVectorOfMask 8 100)) -
      rowAction (orbitRows_code_100 j) (sectionMap (binaryVectorOfMask 8 100)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_100_0_1
  · exact sep_100_0_2
  · exact reverse_sep_100 _ _ sep_100_0_1
  · exact False.elim (hij rfl)
  · exact sep_100_1_2
  · exact reverse_sep_100 _ _ sep_100_0_2
  · exact reverse_sep_100 _ _ sep_100_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_100 (i : Fin 3) :
    topPermutation (orbitRows_code_100 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_100 (i : Fin 3) :
    destinationOffset (orbitRows_code_100 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_101 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_101_0_1 :
    rowAction (orbitRows_code_101 0) (sectionMap (binaryVectorOfMask 8 101)) -
      rowAction (orbitRows_code_101 1) (sectionMap (binaryVectorOfMask 8 101)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_101_0_2 :
    rowAction (orbitRows_code_101 0) (sectionMap (binaryVectorOfMask 8 101)) -
      rowAction (orbitRows_code_101 2) (sectionMap (binaryVectorOfMask 8 101)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_101_1_2 :
    rowAction (orbitRows_code_101 1) (sectionMap (binaryVectorOfMask 8 101)) -
      rowAction (orbitRows_code_101 2) (sectionMap (binaryVectorOfMask 8 101)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_101 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_101 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_101 i) (sectionMap (binaryVectorOfMask 8 101)) -
      rowAction (orbitRows_code_101 j) (sectionMap (binaryVectorOfMask 8 101)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_101_0_1
  · exact sep_101_0_2
  · exact reverse_sep_101 _ _ sep_101_0_1
  · exact False.elim (hij rfl)
  · exact sep_101_1_2
  · exact reverse_sep_101 _ _ sep_101_0_2
  · exact reverse_sep_101 _ _ sep_101_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_101 (i : Fin 3) :
    topPermutation (orbitRows_code_101 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_101 (i : Fin 3) :
    destinationOffset (orbitRows_code_101 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_102 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_102_0_1 :
    rowAction (orbitRows_code_102 0) (sectionMap (binaryVectorOfMask 8 102)) -
      rowAction (orbitRows_code_102 1) (sectionMap (binaryVectorOfMask 8 102)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_102_0_2 :
    rowAction (orbitRows_code_102 0) (sectionMap (binaryVectorOfMask 8 102)) -
      rowAction (orbitRows_code_102 2) (sectionMap (binaryVectorOfMask 8 102)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_102_1_2 :
    rowAction (orbitRows_code_102 1) (sectionMap (binaryVectorOfMask 8 102)) -
      rowAction (orbitRows_code_102 2) (sectionMap (binaryVectorOfMask 8 102)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_102 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_102 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_102 i) (sectionMap (binaryVectorOfMask 8 102)) -
      rowAction (orbitRows_code_102 j) (sectionMap (binaryVectorOfMask 8 102)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_102_0_1
  · exact sep_102_0_2
  · exact reverse_sep_102 _ _ sep_102_0_1
  · exact False.elim (hij rfl)
  · exact sep_102_1_2
  · exact reverse_sep_102 _ _ sep_102_0_2
  · exact reverse_sep_102 _ _ sep_102_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_102 (i : Fin 3) :
    topPermutation (orbitRows_code_102 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_102 (i : Fin 3) :
    destinationOffset (orbitRows_code_102 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_103 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_103_0_1 :
    rowAction (orbitRows_code_103 0) (sectionMap (binaryVectorOfMask 8 103)) -
      rowAction (orbitRows_code_103 1) (sectionMap (binaryVectorOfMask 8 103)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_103_0_2 :
    rowAction (orbitRows_code_103 0) (sectionMap (binaryVectorOfMask 8 103)) -
      rowAction (orbitRows_code_103 2) (sectionMap (binaryVectorOfMask 8 103)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_103_1_2 :
    rowAction (orbitRows_code_103 1) (sectionMap (binaryVectorOfMask 8 103)) -
      rowAction (orbitRows_code_103 2) (sectionMap (binaryVectorOfMask 8 103)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_103 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_103 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_103 i) (sectionMap (binaryVectorOfMask 8 103)) -
      rowAction (orbitRows_code_103 j) (sectionMap (binaryVectorOfMask 8 103)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_103_0_1
  · exact sep_103_0_2
  · exact reverse_sep_103 _ _ sep_103_0_1
  · exact False.elim (hij rfl)
  · exact sep_103_1_2
  · exact reverse_sep_103 _ _ sep_103_0_2
  · exact reverse_sep_103 _ _ sep_103_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_103 (i : Fin 3) :
    topPermutation (orbitRows_code_103 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_103 (i : Fin 3) :
    destinationOffset (orbitRows_code_103 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_104 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_104_0_1 :
    rowAction (orbitRows_code_104 0) (sectionMap (binaryVectorOfMask 8 104)) -
      rowAction (orbitRows_code_104 1) (sectionMap (binaryVectorOfMask 8 104)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_104_0_2 :
    rowAction (orbitRows_code_104 0) (sectionMap (binaryVectorOfMask 8 104)) -
      rowAction (orbitRows_code_104 2) (sectionMap (binaryVectorOfMask 8 104)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_104_1_2 :
    rowAction (orbitRows_code_104 1) (sectionMap (binaryVectorOfMask 8 104)) -
      rowAction (orbitRows_code_104 2) (sectionMap (binaryVectorOfMask 8 104)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_104 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_104 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_104 i) (sectionMap (binaryVectorOfMask 8 104)) -
      rowAction (orbitRows_code_104 j) (sectionMap (binaryVectorOfMask 8 104)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_104_0_1
  · exact sep_104_0_2
  · exact reverse_sep_104 _ _ sep_104_0_1
  · exact False.elim (hij rfl)
  · exact sep_104_1_2
  · exact reverse_sep_104 _ _ sep_104_0_2
  · exact reverse_sep_104 _ _ sep_104_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_104 (i : Fin 3) :
    topPermutation (orbitRows_code_104 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_104 (i : Fin 3) :
    destinationOffset (orbitRows_code_104 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_105 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_105_0_1 :
    rowAction (orbitRows_code_105 0) (sectionMap (binaryVectorOfMask 8 105)) -
      rowAction (orbitRows_code_105 1) (sectionMap (binaryVectorOfMask 8 105)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_105_0_2 :
    rowAction (orbitRows_code_105 0) (sectionMap (binaryVectorOfMask 8 105)) -
      rowAction (orbitRows_code_105 2) (sectionMap (binaryVectorOfMask 8 105)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_105_1_2 :
    rowAction (orbitRows_code_105 1) (sectionMap (binaryVectorOfMask 8 105)) -
      rowAction (orbitRows_code_105 2) (sectionMap (binaryVectorOfMask 8 105)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_105 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_105 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_105 i) (sectionMap (binaryVectorOfMask 8 105)) -
      rowAction (orbitRows_code_105 j) (sectionMap (binaryVectorOfMask 8 105)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_105_0_1
  · exact sep_105_0_2
  · exact reverse_sep_105 _ _ sep_105_0_1
  · exact False.elim (hij rfl)
  · exact sep_105_1_2
  · exact reverse_sep_105 _ _ sep_105_0_2
  · exact reverse_sep_105 _ _ sep_105_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_105 (i : Fin 3) :
    topPermutation (orbitRows_code_105 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_105 (i : Fin 3) :
    destinationOffset (orbitRows_code_105 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_106 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_106_0_1 :
    rowAction (orbitRows_code_106 0) (sectionMap (binaryVectorOfMask 8 106)) -
      rowAction (orbitRows_code_106 1) (sectionMap (binaryVectorOfMask 8 106)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_106_0_2 :
    rowAction (orbitRows_code_106 0) (sectionMap (binaryVectorOfMask 8 106)) -
      rowAction (orbitRows_code_106 2) (sectionMap (binaryVectorOfMask 8 106)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_106_1_2 :
    rowAction (orbitRows_code_106 1) (sectionMap (binaryVectorOfMask 8 106)) -
      rowAction (orbitRows_code_106 2) (sectionMap (binaryVectorOfMask 8 106)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_106 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_106 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_106 i) (sectionMap (binaryVectorOfMask 8 106)) -
      rowAction (orbitRows_code_106 j) (sectionMap (binaryVectorOfMask 8 106)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_106_0_1
  · exact sep_106_0_2
  · exact reverse_sep_106 _ _ sep_106_0_1
  · exact False.elim (hij rfl)
  · exact sep_106_1_2
  · exact reverse_sep_106 _ _ sep_106_0_2
  · exact reverse_sep_106 _ _ sep_106_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_106 (i : Fin 3) :
    topPermutation (orbitRows_code_106 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_106 (i : Fin 3) :
    destinationOffset (orbitRows_code_106 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_107 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_107_0_1 :
    rowAction (orbitRows_code_107 0) (sectionMap (binaryVectorOfMask 8 107)) -
      rowAction (orbitRows_code_107 1) (sectionMap (binaryVectorOfMask 8 107)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_107_0_2 :
    rowAction (orbitRows_code_107 0) (sectionMap (binaryVectorOfMask 8 107)) -
      rowAction (orbitRows_code_107 2) (sectionMap (binaryVectorOfMask 8 107)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_107_1_2 :
    rowAction (orbitRows_code_107 1) (sectionMap (binaryVectorOfMask 8 107)) -
      rowAction (orbitRows_code_107 2) (sectionMap (binaryVectorOfMask 8 107)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_107 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_107 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_107 i) (sectionMap (binaryVectorOfMask 8 107)) -
      rowAction (orbitRows_code_107 j) (sectionMap (binaryVectorOfMask 8 107)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_107_0_1
  · exact sep_107_0_2
  · exact reverse_sep_107 _ _ sep_107_0_1
  · exact False.elim (hij rfl)
  · exact sep_107_1_2
  · exact reverse_sep_107 _ _ sep_107_0_2
  · exact reverse_sep_107 _ _ sep_107_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_107 (i : Fin 3) :
    topPermutation (orbitRows_code_107 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_107 (i : Fin 3) :
    destinationOffset (orbitRows_code_107 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_108 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_108_0_1 :
    rowAction (orbitRows_code_108 0) (sectionMap (binaryVectorOfMask 8 108)) -
      rowAction (orbitRows_code_108 1) (sectionMap (binaryVectorOfMask 8 108)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_108_0_2 :
    rowAction (orbitRows_code_108 0) (sectionMap (binaryVectorOfMask 8 108)) -
      rowAction (orbitRows_code_108 2) (sectionMap (binaryVectorOfMask 8 108)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_108_1_2 :
    rowAction (orbitRows_code_108 1) (sectionMap (binaryVectorOfMask 8 108)) -
      rowAction (orbitRows_code_108 2) (sectionMap (binaryVectorOfMask 8 108)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_108 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_108 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_108 i) (sectionMap (binaryVectorOfMask 8 108)) -
      rowAction (orbitRows_code_108 j) (sectionMap (binaryVectorOfMask 8 108)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_108_0_1
  · exact sep_108_0_2
  · exact reverse_sep_108 _ _ sep_108_0_1
  · exact False.elim (hij rfl)
  · exact sep_108_1_2
  · exact reverse_sep_108 _ _ sep_108_0_2
  · exact reverse_sep_108 _ _ sep_108_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_108 (i : Fin 3) :
    topPermutation (orbitRows_code_108 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_108 (i : Fin 3) :
    destinationOffset (orbitRows_code_108 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_109 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_109_0_1 :
    rowAction (orbitRows_code_109 0) (sectionMap (binaryVectorOfMask 8 109)) -
      rowAction (orbitRows_code_109 1) (sectionMap (binaryVectorOfMask 8 109)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_109_0_2 :
    rowAction (orbitRows_code_109 0) (sectionMap (binaryVectorOfMask 8 109)) -
      rowAction (orbitRows_code_109 2) (sectionMap (binaryVectorOfMask 8 109)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_109_1_2 :
    rowAction (orbitRows_code_109 1) (sectionMap (binaryVectorOfMask 8 109)) -
      rowAction (orbitRows_code_109 2) (sectionMap (binaryVectorOfMask 8 109)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_109 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_109 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_109 i) (sectionMap (binaryVectorOfMask 8 109)) -
      rowAction (orbitRows_code_109 j) (sectionMap (binaryVectorOfMask 8 109)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_109_0_1
  · exact sep_109_0_2
  · exact reverse_sep_109 _ _ sep_109_0_1
  · exact False.elim (hij rfl)
  · exact sep_109_1_2
  · exact reverse_sep_109 _ _ sep_109_0_2
  · exact reverse_sep_109 _ _ sep_109_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_109 (i : Fin 3) :
    topPermutation (orbitRows_code_109 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_109 (i : Fin 3) :
    destinationOffset (orbitRows_code_109 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_110 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_110_0_1 :
    rowAction (orbitRows_code_110 0) (sectionMap (binaryVectorOfMask 8 110)) -
      rowAction (orbitRows_code_110 1) (sectionMap (binaryVectorOfMask 8 110)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_110_0_2 :
    rowAction (orbitRows_code_110 0) (sectionMap (binaryVectorOfMask 8 110)) -
      rowAction (orbitRows_code_110 2) (sectionMap (binaryVectorOfMask 8 110)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_110_1_2 :
    rowAction (orbitRows_code_110 1) (sectionMap (binaryVectorOfMask 8 110)) -
      rowAction (orbitRows_code_110 2) (sectionMap (binaryVectorOfMask 8 110)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_110 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_110 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_110 i) (sectionMap (binaryVectorOfMask 8 110)) -
      rowAction (orbitRows_code_110 j) (sectionMap (binaryVectorOfMask 8 110)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_110_0_1
  · exact sep_110_0_2
  · exact reverse_sep_110 _ _ sep_110_0_1
  · exact False.elim (hij rfl)
  · exact sep_110_1_2
  · exact reverse_sep_110 _ _ sep_110_0_2
  · exact reverse_sep_110 _ _ sep_110_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_110 (i : Fin 3) :
    topPermutation (orbitRows_code_110 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_110 (i : Fin 3) :
    destinationOffset (orbitRows_code_110 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_111 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_111_0_1 :
    rowAction (orbitRows_code_111 0) (sectionMap (binaryVectorOfMask 8 111)) -
      rowAction (orbitRows_code_111 1) (sectionMap (binaryVectorOfMask 8 111)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_111_0_2 :
    rowAction (orbitRows_code_111 0) (sectionMap (binaryVectorOfMask 8 111)) -
      rowAction (orbitRows_code_111 2) (sectionMap (binaryVectorOfMask 8 111)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_111_1_2 :
    rowAction (orbitRows_code_111 1) (sectionMap (binaryVectorOfMask 8 111)) -
      rowAction (orbitRows_code_111 2) (sectionMap (binaryVectorOfMask 8 111)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_111 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_111 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_111 i) (sectionMap (binaryVectorOfMask 8 111)) -
      rowAction (orbitRows_code_111 j) (sectionMap (binaryVectorOfMask 8 111)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_111_0_1
  · exact sep_111_0_2
  · exact reverse_sep_111 _ _ sep_111_0_1
  · exact False.elim (hij rfl)
  · exact sep_111_1_2
  · exact reverse_sep_111 _ _ sep_111_0_2
  · exact reverse_sep_111 _ _ sep_111_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_111 (i : Fin 3) :
    topPermutation (orbitRows_code_111 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_111 (i : Fin 3) :
    destinationOffset (orbitRows_code_111 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_112 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_112_0_1 :
    rowAction (orbitRows_code_112 0) (sectionMap (binaryVectorOfMask 8 112)) -
      rowAction (orbitRows_code_112 1) (sectionMap (binaryVectorOfMask 8 112)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_112_0_2 :
    rowAction (orbitRows_code_112 0) (sectionMap (binaryVectorOfMask 8 112)) -
      rowAction (orbitRows_code_112 2) (sectionMap (binaryVectorOfMask 8 112)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_112_1_2 :
    rowAction (orbitRows_code_112 1) (sectionMap (binaryVectorOfMask 8 112)) -
      rowAction (orbitRows_code_112 2) (sectionMap (binaryVectorOfMask 8 112)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_112 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_112 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_112 i) (sectionMap (binaryVectorOfMask 8 112)) -
      rowAction (orbitRows_code_112 j) (sectionMap (binaryVectorOfMask 8 112)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_112_0_1
  · exact sep_112_0_2
  · exact reverse_sep_112 _ _ sep_112_0_1
  · exact False.elim (hij rfl)
  · exact sep_112_1_2
  · exact reverse_sep_112 _ _ sep_112_0_2
  · exact reverse_sep_112 _ _ sep_112_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_112 (i : Fin 3) :
    topPermutation (orbitRows_code_112 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_112 (i : Fin 3) :
    destinationOffset (orbitRows_code_112 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_113 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_113_0_1 :
    rowAction (orbitRows_code_113 0) (sectionMap (binaryVectorOfMask 8 113)) -
      rowAction (orbitRows_code_113 1) (sectionMap (binaryVectorOfMask 8 113)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_113_0_2 :
    rowAction (orbitRows_code_113 0) (sectionMap (binaryVectorOfMask 8 113)) -
      rowAction (orbitRows_code_113 2) (sectionMap (binaryVectorOfMask 8 113)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_113_1_2 :
    rowAction (orbitRows_code_113 1) (sectionMap (binaryVectorOfMask 8 113)) -
      rowAction (orbitRows_code_113 2) (sectionMap (binaryVectorOfMask 8 113)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_113 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_113 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_113 i) (sectionMap (binaryVectorOfMask 8 113)) -
      rowAction (orbitRows_code_113 j) (sectionMap (binaryVectorOfMask 8 113)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_113_0_1
  · exact sep_113_0_2
  · exact reverse_sep_113 _ _ sep_113_0_1
  · exact False.elim (hij rfl)
  · exact sep_113_1_2
  · exact reverse_sep_113 _ _ sep_113_0_2
  · exact reverse_sep_113 _ _ sep_113_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_113 (i : Fin 3) :
    topPermutation (orbitRows_code_113 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_113 (i : Fin 3) :
    destinationOffset (orbitRows_code_113 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_114 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_114_0_1 :
    rowAction (orbitRows_code_114 0) (sectionMap (binaryVectorOfMask 8 114)) -
      rowAction (orbitRows_code_114 1) (sectionMap (binaryVectorOfMask 8 114)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_114_0_2 :
    rowAction (orbitRows_code_114 0) (sectionMap (binaryVectorOfMask 8 114)) -
      rowAction (orbitRows_code_114 2) (sectionMap (binaryVectorOfMask 8 114)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_114_1_2 :
    rowAction (orbitRows_code_114 1) (sectionMap (binaryVectorOfMask 8 114)) -
      rowAction (orbitRows_code_114 2) (sectionMap (binaryVectorOfMask 8 114)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_114 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_114 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_114 i) (sectionMap (binaryVectorOfMask 8 114)) -
      rowAction (orbitRows_code_114 j) (sectionMap (binaryVectorOfMask 8 114)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_114_0_1
  · exact sep_114_0_2
  · exact reverse_sep_114 _ _ sep_114_0_1
  · exact False.elim (hij rfl)
  · exact sep_114_1_2
  · exact reverse_sep_114 _ _ sep_114_0_2
  · exact reverse_sep_114 _ _ sep_114_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_114 (i : Fin 3) :
    topPermutation (orbitRows_code_114 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_114 (i : Fin 3) :
    destinationOffset (orbitRows_code_114 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_115 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_115_0_1 :
    rowAction (orbitRows_code_115 0) (sectionMap (binaryVectorOfMask 8 115)) -
      rowAction (orbitRows_code_115 1) (sectionMap (binaryVectorOfMask 8 115)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_115_0_2 :
    rowAction (orbitRows_code_115 0) (sectionMap (binaryVectorOfMask 8 115)) -
      rowAction (orbitRows_code_115 2) (sectionMap (binaryVectorOfMask 8 115)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_115_1_2 :
    rowAction (orbitRows_code_115 1) (sectionMap (binaryVectorOfMask 8 115)) -
      rowAction (orbitRows_code_115 2) (sectionMap (binaryVectorOfMask 8 115)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_115 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_115 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_115 i) (sectionMap (binaryVectorOfMask 8 115)) -
      rowAction (orbitRows_code_115 j) (sectionMap (binaryVectorOfMask 8 115)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_115_0_1
  · exact sep_115_0_2
  · exact reverse_sep_115 _ _ sep_115_0_1
  · exact False.elim (hij rfl)
  · exact sep_115_1_2
  · exact reverse_sep_115 _ _ sep_115_0_2
  · exact reverse_sep_115 _ _ sep_115_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_115 (i : Fin 3) :
    topPermutation (orbitRows_code_115 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_115 (i : Fin 3) :
    destinationOffset (orbitRows_code_115 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_116 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_116_0_1 :
    rowAction (orbitRows_code_116 0) (sectionMap (binaryVectorOfMask 8 116)) -
      rowAction (orbitRows_code_116 1) (sectionMap (binaryVectorOfMask 8 116)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_116_0_2 :
    rowAction (orbitRows_code_116 0) (sectionMap (binaryVectorOfMask 8 116)) -
      rowAction (orbitRows_code_116 2) (sectionMap (binaryVectorOfMask 8 116)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_116_1_2 :
    rowAction (orbitRows_code_116 1) (sectionMap (binaryVectorOfMask 8 116)) -
      rowAction (orbitRows_code_116 2) (sectionMap (binaryVectorOfMask 8 116)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_116 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_116 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_116 i) (sectionMap (binaryVectorOfMask 8 116)) -
      rowAction (orbitRows_code_116 j) (sectionMap (binaryVectorOfMask 8 116)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_116_0_1
  · exact sep_116_0_2
  · exact reverse_sep_116 _ _ sep_116_0_1
  · exact False.elim (hij rfl)
  · exact sep_116_1_2
  · exact reverse_sep_116 _ _ sep_116_0_2
  · exact reverse_sep_116 _ _ sep_116_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_116 (i : Fin 3) :
    topPermutation (orbitRows_code_116 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_116 (i : Fin 3) :
    destinationOffset (orbitRows_code_116 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_117 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_117_0_1 :
    rowAction (orbitRows_code_117 0) (sectionMap (binaryVectorOfMask 8 117)) -
      rowAction (orbitRows_code_117 1) (sectionMap (binaryVectorOfMask 8 117)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_117_0_2 :
    rowAction (orbitRows_code_117 0) (sectionMap (binaryVectorOfMask 8 117)) -
      rowAction (orbitRows_code_117 2) (sectionMap (binaryVectorOfMask 8 117)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_117_1_2 :
    rowAction (orbitRows_code_117 1) (sectionMap (binaryVectorOfMask 8 117)) -
      rowAction (orbitRows_code_117 2) (sectionMap (binaryVectorOfMask 8 117)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_117 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_117 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_117 i) (sectionMap (binaryVectorOfMask 8 117)) -
      rowAction (orbitRows_code_117 j) (sectionMap (binaryVectorOfMask 8 117)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_117_0_1
  · exact sep_117_0_2
  · exact reverse_sep_117 _ _ sep_117_0_1
  · exact False.elim (hij rfl)
  · exact sep_117_1_2
  · exact reverse_sep_117 _ _ sep_117_0_2
  · exact reverse_sep_117 _ _ sep_117_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_117 (i : Fin 3) :
    topPermutation (orbitRows_code_117 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_117 (i : Fin 3) :
    destinationOffset (orbitRows_code_117 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_118 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_118_0_1 :
    rowAction (orbitRows_code_118 0) (sectionMap (binaryVectorOfMask 8 118)) -
      rowAction (orbitRows_code_118 1) (sectionMap (binaryVectorOfMask 8 118)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_118_0_2 :
    rowAction (orbitRows_code_118 0) (sectionMap (binaryVectorOfMask 8 118)) -
      rowAction (orbitRows_code_118 2) (sectionMap (binaryVectorOfMask 8 118)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_118_1_2 :
    rowAction (orbitRows_code_118 1) (sectionMap (binaryVectorOfMask 8 118)) -
      rowAction (orbitRows_code_118 2) (sectionMap (binaryVectorOfMask 8 118)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_118 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_118 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_118 i) (sectionMap (binaryVectorOfMask 8 118)) -
      rowAction (orbitRows_code_118 j) (sectionMap (binaryVectorOfMask 8 118)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_118_0_1
  · exact sep_118_0_2
  · exact reverse_sep_118 _ _ sep_118_0_1
  · exact False.elim (hij rfl)
  · exact sep_118_1_2
  · exact reverse_sep_118 _ _ sep_118_0_2
  · exact reverse_sep_118 _ _ sep_118_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_118 (i : Fin 3) :
    topPermutation (orbitRows_code_118 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_118 (i : Fin 3) :
    destinationOffset (orbitRows_code_118 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_119 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_119_0_1 :
    rowAction (orbitRows_code_119 0) (sectionMap (binaryVectorOfMask 8 119)) -
      rowAction (orbitRows_code_119 1) (sectionMap (binaryVectorOfMask 8 119)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_119_0_2 :
    rowAction (orbitRows_code_119 0) (sectionMap (binaryVectorOfMask 8 119)) -
      rowAction (orbitRows_code_119 2) (sectionMap (binaryVectorOfMask 8 119)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_119_1_2 :
    rowAction (orbitRows_code_119 1) (sectionMap (binaryVectorOfMask 8 119)) -
      rowAction (orbitRows_code_119 2) (sectionMap (binaryVectorOfMask 8 119)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_119 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_119 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_119 i) (sectionMap (binaryVectorOfMask 8 119)) -
      rowAction (orbitRows_code_119 j) (sectionMap (binaryVectorOfMask 8 119)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_119_0_1
  · exact sep_119_0_2
  · exact reverse_sep_119 _ _ sep_119_0_1
  · exact False.elim (hij rfl)
  · exact sep_119_1_2
  · exact reverse_sep_119 _ _ sep_119_0_2
  · exact reverse_sep_119 _ _ sep_119_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_119 (i : Fin 3) :
    topPermutation (orbitRows_code_119 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_119 (i : Fin 3) :
    destinationOffset (orbitRows_code_119 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_120 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_120_0_1 :
    rowAction (orbitRows_code_120 0) (sectionMap (binaryVectorOfMask 8 120)) -
      rowAction (orbitRows_code_120 1) (sectionMap (binaryVectorOfMask 8 120)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_120_0_2 :
    rowAction (orbitRows_code_120 0) (sectionMap (binaryVectorOfMask 8 120)) -
      rowAction (orbitRows_code_120 2) (sectionMap (binaryVectorOfMask 8 120)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_120_1_2 :
    rowAction (orbitRows_code_120 1) (sectionMap (binaryVectorOfMask 8 120)) -
      rowAction (orbitRows_code_120 2) (sectionMap (binaryVectorOfMask 8 120)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_120 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_120 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_120 i) (sectionMap (binaryVectorOfMask 8 120)) -
      rowAction (orbitRows_code_120 j) (sectionMap (binaryVectorOfMask 8 120)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_120_0_1
  · exact sep_120_0_2
  · exact reverse_sep_120 _ _ sep_120_0_1
  · exact False.elim (hij rfl)
  · exact sep_120_1_2
  · exact reverse_sep_120 _ _ sep_120_0_2
  · exact reverse_sep_120 _ _ sep_120_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_120 (i : Fin 3) :
    topPermutation (orbitRows_code_120 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_120 (i : Fin 3) :
    destinationOffset (orbitRows_code_120 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_121 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_121_0_1 :
    rowAction (orbitRows_code_121 0) (sectionMap (binaryVectorOfMask 8 121)) -
      rowAction (orbitRows_code_121 1) (sectionMap (binaryVectorOfMask 8 121)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_121_0_2 :
    rowAction (orbitRows_code_121 0) (sectionMap (binaryVectorOfMask 8 121)) -
      rowAction (orbitRows_code_121 2) (sectionMap (binaryVectorOfMask 8 121)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_121_1_2 :
    rowAction (orbitRows_code_121 1) (sectionMap (binaryVectorOfMask 8 121)) -
      rowAction (orbitRows_code_121 2) (sectionMap (binaryVectorOfMask 8 121)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_121 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_121 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_121 i) (sectionMap (binaryVectorOfMask 8 121)) -
      rowAction (orbitRows_code_121 j) (sectionMap (binaryVectorOfMask 8 121)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_121_0_1
  · exact sep_121_0_2
  · exact reverse_sep_121 _ _ sep_121_0_1
  · exact False.elim (hij rfl)
  · exact sep_121_1_2
  · exact reverse_sep_121 _ _ sep_121_0_2
  · exact reverse_sep_121 _ _ sep_121_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_121 (i : Fin 3) :
    topPermutation (orbitRows_code_121 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_121 (i : Fin 3) :
    destinationOffset (orbitRows_code_121 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_122 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_122_0_1 :
    rowAction (orbitRows_code_122 0) (sectionMap (binaryVectorOfMask 8 122)) -
      rowAction (orbitRows_code_122 1) (sectionMap (binaryVectorOfMask 8 122)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_122_0_2 :
    rowAction (orbitRows_code_122 0) (sectionMap (binaryVectorOfMask 8 122)) -
      rowAction (orbitRows_code_122 2) (sectionMap (binaryVectorOfMask 8 122)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_122_1_2 :
    rowAction (orbitRows_code_122 1) (sectionMap (binaryVectorOfMask 8 122)) -
      rowAction (orbitRows_code_122 2) (sectionMap (binaryVectorOfMask 8 122)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_122 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_122 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_122 i) (sectionMap (binaryVectorOfMask 8 122)) -
      rowAction (orbitRows_code_122 j) (sectionMap (binaryVectorOfMask 8 122)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_122_0_1
  · exact sep_122_0_2
  · exact reverse_sep_122 _ _ sep_122_0_1
  · exact False.elim (hij rfl)
  · exact sep_122_1_2
  · exact reverse_sep_122 _ _ sep_122_0_2
  · exact reverse_sep_122 _ _ sep_122_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_122 (i : Fin 3) :
    topPermutation (orbitRows_code_122 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_122 (i : Fin 3) :
    destinationOffset (orbitRows_code_122 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_123 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_123_0_1 :
    rowAction (orbitRows_code_123 0) (sectionMap (binaryVectorOfMask 8 123)) -
      rowAction (orbitRows_code_123 1) (sectionMap (binaryVectorOfMask 8 123)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_123_0_2 :
    rowAction (orbitRows_code_123 0) (sectionMap (binaryVectorOfMask 8 123)) -
      rowAction (orbitRows_code_123 2) (sectionMap (binaryVectorOfMask 8 123)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_123_1_2 :
    rowAction (orbitRows_code_123 1) (sectionMap (binaryVectorOfMask 8 123)) -
      rowAction (orbitRows_code_123 2) (sectionMap (binaryVectorOfMask 8 123)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_123 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_123 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_123 i) (sectionMap (binaryVectorOfMask 8 123)) -
      rowAction (orbitRows_code_123 j) (sectionMap (binaryVectorOfMask 8 123)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_123_0_1
  · exact sep_123_0_2
  · exact reverse_sep_123 _ _ sep_123_0_1
  · exact False.elim (hij rfl)
  · exact sep_123_1_2
  · exact reverse_sep_123 _ _ sep_123_0_2
  · exact reverse_sep_123 _ _ sep_123_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_123 (i : Fin 3) :
    topPermutation (orbitRows_code_123 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_123 (i : Fin 3) :
    destinationOffset (orbitRows_code_123 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_124 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_124_0_1 :
    rowAction (orbitRows_code_124 0) (sectionMap (binaryVectorOfMask 8 124)) -
      rowAction (orbitRows_code_124 1) (sectionMap (binaryVectorOfMask 8 124)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_124_0_2 :
    rowAction (orbitRows_code_124 0) (sectionMap (binaryVectorOfMask 8 124)) -
      rowAction (orbitRows_code_124 2) (sectionMap (binaryVectorOfMask 8 124)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_124_1_2 :
    rowAction (orbitRows_code_124 1) (sectionMap (binaryVectorOfMask 8 124)) -
      rowAction (orbitRows_code_124 2) (sectionMap (binaryVectorOfMask 8 124)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_124 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_124 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_124 i) (sectionMap (binaryVectorOfMask 8 124)) -
      rowAction (orbitRows_code_124 j) (sectionMap (binaryVectorOfMask 8 124)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_124_0_1
  · exact sep_124_0_2
  · exact reverse_sep_124 _ _ sep_124_0_1
  · exact False.elim (hij rfl)
  · exact sep_124_1_2
  · exact reverse_sep_124 _ _ sep_124_0_2
  · exact reverse_sep_124 _ _ sep_124_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_124 (i : Fin 3) :
    topPermutation (orbitRows_code_124 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_124 (i : Fin 3) :
    destinationOffset (orbitRows_code_124 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_125 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_125_0_1 :
    rowAction (orbitRows_code_125 0) (sectionMap (binaryVectorOfMask 8 125)) -
      rowAction (orbitRows_code_125 1) (sectionMap (binaryVectorOfMask 8 125)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_125_0_2 :
    rowAction (orbitRows_code_125 0) (sectionMap (binaryVectorOfMask 8 125)) -
      rowAction (orbitRows_code_125 2) (sectionMap (binaryVectorOfMask 8 125)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_125_1_2 :
    rowAction (orbitRows_code_125 1) (sectionMap (binaryVectorOfMask 8 125)) -
      rowAction (orbitRows_code_125 2) (sectionMap (binaryVectorOfMask 8 125)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_125 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_125 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_125 i) (sectionMap (binaryVectorOfMask 8 125)) -
      rowAction (orbitRows_code_125 j) (sectionMap (binaryVectorOfMask 8 125)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_125_0_1
  · exact sep_125_0_2
  · exact reverse_sep_125 _ _ sep_125_0_1
  · exact False.elim (hij rfl)
  · exact sep_125_1_2
  · exact reverse_sep_125 _ _ sep_125_0_2
  · exact reverse_sep_125 _ _ sep_125_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_125 (i : Fin 3) :
    topPermutation (orbitRows_code_125 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_125 (i : Fin 3) :
    destinationOffset (orbitRows_code_125 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_126 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_126_0_1 :
    rowAction (orbitRows_code_126 0) (sectionMap (binaryVectorOfMask 8 126)) -
      rowAction (orbitRows_code_126 1) (sectionMap (binaryVectorOfMask 8 126)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_126_0_2 :
    rowAction (orbitRows_code_126 0) (sectionMap (binaryVectorOfMask 8 126)) -
      rowAction (orbitRows_code_126 2) (sectionMap (binaryVectorOfMask 8 126)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_126_1_2 :
    rowAction (orbitRows_code_126 1) (sectionMap (binaryVectorOfMask 8 126)) -
      rowAction (orbitRows_code_126 2) (sectionMap (binaryVectorOfMask 8 126)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_126 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_126 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_126 i) (sectionMap (binaryVectorOfMask 8 126)) -
      rowAction (orbitRows_code_126 j) (sectionMap (binaryVectorOfMask 8 126)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_126_0_1
  · exact sep_126_0_2
  · exact reverse_sep_126 _ _ sep_126_0_1
  · exact False.elim (hij rfl)
  · exact sep_126_1_2
  · exact reverse_sep_126 _ _ sep_126_0_2
  · exact reverse_sep_126 _ _ sep_126_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_126 (i : Fin 3) :
    topPermutation (orbitRows_code_126 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_126 (i : Fin 3) :
    destinationOffset (orbitRows_code_126 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_127 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_127_0_1 :
    rowAction (orbitRows_code_127 0) (sectionMap (binaryVectorOfMask 8 127)) -
      rowAction (orbitRows_code_127 1) (sectionMap (binaryVectorOfMask 8 127)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_127_0_2 :
    rowAction (orbitRows_code_127 0) (sectionMap (binaryVectorOfMask 8 127)) -
      rowAction (orbitRows_code_127 2) (sectionMap (binaryVectorOfMask 8 127)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_127_1_2 :
    rowAction (orbitRows_code_127 1) (sectionMap (binaryVectorOfMask 8 127)) -
      rowAction (orbitRows_code_127 2) (sectionMap (binaryVectorOfMask 8 127)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_127 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_127 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_127 i) (sectionMap (binaryVectorOfMask 8 127)) -
      rowAction (orbitRows_code_127 j) (sectionMap (binaryVectorOfMask 8 127)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_127_0_1
  · exact sep_127_0_2
  · exact reverse_sep_127 _ _ sep_127_0_1
  · exact False.elim (hij rfl)
  · exact sep_127_1_2
  · exact reverse_sep_127 _ _ sep_127_0_2
  · exact reverse_sep_127 _ _ sep_127_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_127 (i : Fin 3) :
    topPermutation (orbitRows_code_127 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_127 (i : Fin 3) :
    destinationOffset (orbitRows_code_127 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_128 : Fin 3 → Fin 128 := ![0,2,16]

private theorem sep_128_0_1 :
    rowAction (orbitRows_code_128 0) (sectionMap (binaryVectorOfMask 8 128)) -
      rowAction (orbitRows_code_128 1) (sectionMap (binaryVectorOfMask 8 128)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_128_0_2 :
    rowAction (orbitRows_code_128 0) (sectionMap (binaryVectorOfMask 8 128)) -
      rowAction (orbitRows_code_128 2) (sectionMap (binaryVectorOfMask 8 128)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_128_1_2 :
    rowAction (orbitRows_code_128 1) (sectionMap (binaryVectorOfMask 8 128)) -
      rowAction (orbitRows_code_128 2) (sectionMap (binaryVectorOfMask 8 128)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_128 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_128 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_128 i) (sectionMap (binaryVectorOfMask 8 128)) -
      rowAction (orbitRows_code_128 j) (sectionMap (binaryVectorOfMask 8 128)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_128_0_1
  · exact sep_128_0_2
  · exact reverse_sep_128 _ _ sep_128_0_1
  · exact False.elim (hij rfl)
  · exact sep_128_1_2
  · exact reverse_sep_128 _ _ sep_128_0_2
  · exact reverse_sep_128 _ _ sep_128_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_128 (i : Fin 3) :
    topPermutation (orbitRows_code_128 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_128 (i : Fin 3) :
    destinationOffset (orbitRows_code_128 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_129 : Fin 3 → Fin 128 := ![0,2,16]

private theorem sep_129_0_1 :
    rowAction (orbitRows_code_129 0) (sectionMap (binaryVectorOfMask 8 129)) -
      rowAction (orbitRows_code_129 1) (sectionMap (binaryVectorOfMask 8 129)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_129_0_2 :
    rowAction (orbitRows_code_129 0) (sectionMap (binaryVectorOfMask 8 129)) -
      rowAction (orbitRows_code_129 2) (sectionMap (binaryVectorOfMask 8 129)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_129_1_2 :
    rowAction (orbitRows_code_129 1) (sectionMap (binaryVectorOfMask 8 129)) -
      rowAction (orbitRows_code_129 2) (sectionMap (binaryVectorOfMask 8 129)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_129 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_129 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_129 i) (sectionMap (binaryVectorOfMask 8 129)) -
      rowAction (orbitRows_code_129 j) (sectionMap (binaryVectorOfMask 8 129)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_129_0_1
  · exact sep_129_0_2
  · exact reverse_sep_129 _ _ sep_129_0_1
  · exact False.elim (hij rfl)
  · exact sep_129_1_2
  · exact reverse_sep_129 _ _ sep_129_0_2
  · exact reverse_sep_129 _ _ sep_129_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_129 (i : Fin 3) :
    topPermutation (orbitRows_code_129 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_129 (i : Fin 3) :
    destinationOffset (orbitRows_code_129 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_130 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_130_0_1 :
    rowAction (orbitRows_code_130 0) (sectionMap (binaryVectorOfMask 8 130)) -
      rowAction (orbitRows_code_130 1) (sectionMap (binaryVectorOfMask 8 130)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_130_0_2 :
    rowAction (orbitRows_code_130 0) (sectionMap (binaryVectorOfMask 8 130)) -
      rowAction (orbitRows_code_130 2) (sectionMap (binaryVectorOfMask 8 130)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_130_1_2 :
    rowAction (orbitRows_code_130 1) (sectionMap (binaryVectorOfMask 8 130)) -
      rowAction (orbitRows_code_130 2) (sectionMap (binaryVectorOfMask 8 130)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_130 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_130 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_130 i) (sectionMap (binaryVectorOfMask 8 130)) -
      rowAction (orbitRows_code_130 j) (sectionMap (binaryVectorOfMask 8 130)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_130_0_1
  · exact sep_130_0_2
  · exact reverse_sep_130 _ _ sep_130_0_1
  · exact False.elim (hij rfl)
  · exact sep_130_1_2
  · exact reverse_sep_130 _ _ sep_130_0_2
  · exact reverse_sep_130 _ _ sep_130_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_130 (i : Fin 3) :
    topPermutation (orbitRows_code_130 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_130 (i : Fin 3) :
    destinationOffset (orbitRows_code_130 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_131 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_131_0_1 :
    rowAction (orbitRows_code_131 0) (sectionMap (binaryVectorOfMask 8 131)) -
      rowAction (orbitRows_code_131 1) (sectionMap (binaryVectorOfMask 8 131)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_131_0_2 :
    rowAction (orbitRows_code_131 0) (sectionMap (binaryVectorOfMask 8 131)) -
      rowAction (orbitRows_code_131 2) (sectionMap (binaryVectorOfMask 8 131)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_131_1_2 :
    rowAction (orbitRows_code_131 1) (sectionMap (binaryVectorOfMask 8 131)) -
      rowAction (orbitRows_code_131 2) (sectionMap (binaryVectorOfMask 8 131)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_131 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_131 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_131 i) (sectionMap (binaryVectorOfMask 8 131)) -
      rowAction (orbitRows_code_131 j) (sectionMap (binaryVectorOfMask 8 131)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_131_0_1
  · exact sep_131_0_2
  · exact reverse_sep_131 _ _ sep_131_0_1
  · exact False.elim (hij rfl)
  · exact sep_131_1_2
  · exact reverse_sep_131 _ _ sep_131_0_2
  · exact reverse_sep_131 _ _ sep_131_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_131 (i : Fin 3) :
    topPermutation (orbitRows_code_131 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_131 (i : Fin 3) :
    destinationOffset (orbitRows_code_131 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_132 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_132_0_1 :
    rowAction (orbitRows_code_132 0) (sectionMap (binaryVectorOfMask 8 132)) -
      rowAction (orbitRows_code_132 1) (sectionMap (binaryVectorOfMask 8 132)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_132_0_2 :
    rowAction (orbitRows_code_132 0) (sectionMap (binaryVectorOfMask 8 132)) -
      rowAction (orbitRows_code_132 2) (sectionMap (binaryVectorOfMask 8 132)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_132_1_2 :
    rowAction (orbitRows_code_132 1) (sectionMap (binaryVectorOfMask 8 132)) -
      rowAction (orbitRows_code_132 2) (sectionMap (binaryVectorOfMask 8 132)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_132 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_132 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_132 i) (sectionMap (binaryVectorOfMask 8 132)) -
      rowAction (orbitRows_code_132 j) (sectionMap (binaryVectorOfMask 8 132)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_132_0_1
  · exact sep_132_0_2
  · exact reverse_sep_132 _ _ sep_132_0_1
  · exact False.elim (hij rfl)
  · exact sep_132_1_2
  · exact reverse_sep_132 _ _ sep_132_0_2
  · exact reverse_sep_132 _ _ sep_132_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_132 (i : Fin 3) :
    topPermutation (orbitRows_code_132 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_132 (i : Fin 3) :
    destinationOffset (orbitRows_code_132 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_133 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_133_0_1 :
    rowAction (orbitRows_code_133 0) (sectionMap (binaryVectorOfMask 8 133)) -
      rowAction (orbitRows_code_133 1) (sectionMap (binaryVectorOfMask 8 133)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_133_0_2 :
    rowAction (orbitRows_code_133 0) (sectionMap (binaryVectorOfMask 8 133)) -
      rowAction (orbitRows_code_133 2) (sectionMap (binaryVectorOfMask 8 133)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_133_1_2 :
    rowAction (orbitRows_code_133 1) (sectionMap (binaryVectorOfMask 8 133)) -
      rowAction (orbitRows_code_133 2) (sectionMap (binaryVectorOfMask 8 133)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_133 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_133 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_133 i) (sectionMap (binaryVectorOfMask 8 133)) -
      rowAction (orbitRows_code_133 j) (sectionMap (binaryVectorOfMask 8 133)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_133_0_1
  · exact sep_133_0_2
  · exact reverse_sep_133 _ _ sep_133_0_1
  · exact False.elim (hij rfl)
  · exact sep_133_1_2
  · exact reverse_sep_133 _ _ sep_133_0_2
  · exact reverse_sep_133 _ _ sep_133_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_133 (i : Fin 3) :
    topPermutation (orbitRows_code_133 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_133 (i : Fin 3) :
    destinationOffset (orbitRows_code_133 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_134 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_134_0_1 :
    rowAction (orbitRows_code_134 0) (sectionMap (binaryVectorOfMask 8 134)) -
      rowAction (orbitRows_code_134 1) (sectionMap (binaryVectorOfMask 8 134)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_134_0_2 :
    rowAction (orbitRows_code_134 0) (sectionMap (binaryVectorOfMask 8 134)) -
      rowAction (orbitRows_code_134 2) (sectionMap (binaryVectorOfMask 8 134)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_134_1_2 :
    rowAction (orbitRows_code_134 1) (sectionMap (binaryVectorOfMask 8 134)) -
      rowAction (orbitRows_code_134 2) (sectionMap (binaryVectorOfMask 8 134)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_134 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_134 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_134 i) (sectionMap (binaryVectorOfMask 8 134)) -
      rowAction (orbitRows_code_134 j) (sectionMap (binaryVectorOfMask 8 134)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_134_0_1
  · exact sep_134_0_2
  · exact reverse_sep_134 _ _ sep_134_0_1
  · exact False.elim (hij rfl)
  · exact sep_134_1_2
  · exact reverse_sep_134 _ _ sep_134_0_2
  · exact reverse_sep_134 _ _ sep_134_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_134 (i : Fin 3) :
    topPermutation (orbitRows_code_134 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_134 (i : Fin 3) :
    destinationOffset (orbitRows_code_134 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_135 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_135_0_1 :
    rowAction (orbitRows_code_135 0) (sectionMap (binaryVectorOfMask 8 135)) -
      rowAction (orbitRows_code_135 1) (sectionMap (binaryVectorOfMask 8 135)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_135_0_2 :
    rowAction (orbitRows_code_135 0) (sectionMap (binaryVectorOfMask 8 135)) -
      rowAction (orbitRows_code_135 2) (sectionMap (binaryVectorOfMask 8 135)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_135_1_2 :
    rowAction (orbitRows_code_135 1) (sectionMap (binaryVectorOfMask 8 135)) -
      rowAction (orbitRows_code_135 2) (sectionMap (binaryVectorOfMask 8 135)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_135 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_135 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_135 i) (sectionMap (binaryVectorOfMask 8 135)) -
      rowAction (orbitRows_code_135 j) (sectionMap (binaryVectorOfMask 8 135)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_135_0_1
  · exact sep_135_0_2
  · exact reverse_sep_135 _ _ sep_135_0_1
  · exact False.elim (hij rfl)
  · exact sep_135_1_2
  · exact reverse_sep_135 _ _ sep_135_0_2
  · exact reverse_sep_135 _ _ sep_135_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_135 (i : Fin 3) :
    topPermutation (orbitRows_code_135 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_135 (i : Fin 3) :
    destinationOffset (orbitRows_code_135 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_136 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_136_0_1 :
    rowAction (orbitRows_code_136 0) (sectionMap (binaryVectorOfMask 8 136)) -
      rowAction (orbitRows_code_136 1) (sectionMap (binaryVectorOfMask 8 136)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_136_0_2 :
    rowAction (orbitRows_code_136 0) (sectionMap (binaryVectorOfMask 8 136)) -
      rowAction (orbitRows_code_136 2) (sectionMap (binaryVectorOfMask 8 136)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_136_1_2 :
    rowAction (orbitRows_code_136 1) (sectionMap (binaryVectorOfMask 8 136)) -
      rowAction (orbitRows_code_136 2) (sectionMap (binaryVectorOfMask 8 136)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_136 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_136 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_136 i) (sectionMap (binaryVectorOfMask 8 136)) -
      rowAction (orbitRows_code_136 j) (sectionMap (binaryVectorOfMask 8 136)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_136_0_1
  · exact sep_136_0_2
  · exact reverse_sep_136 _ _ sep_136_0_1
  · exact False.elim (hij rfl)
  · exact sep_136_1_2
  · exact reverse_sep_136 _ _ sep_136_0_2
  · exact reverse_sep_136 _ _ sep_136_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_136 (i : Fin 3) :
    topPermutation (orbitRows_code_136 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_136 (i : Fin 3) :
    destinationOffset (orbitRows_code_136 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_137 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_137_0_1 :
    rowAction (orbitRows_code_137 0) (sectionMap (binaryVectorOfMask 8 137)) -
      rowAction (orbitRows_code_137 1) (sectionMap (binaryVectorOfMask 8 137)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_137_0_2 :
    rowAction (orbitRows_code_137 0) (sectionMap (binaryVectorOfMask 8 137)) -
      rowAction (orbitRows_code_137 2) (sectionMap (binaryVectorOfMask 8 137)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_137_1_2 :
    rowAction (orbitRows_code_137 1) (sectionMap (binaryVectorOfMask 8 137)) -
      rowAction (orbitRows_code_137 2) (sectionMap (binaryVectorOfMask 8 137)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_137 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_137 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_137 i) (sectionMap (binaryVectorOfMask 8 137)) -
      rowAction (orbitRows_code_137 j) (sectionMap (binaryVectorOfMask 8 137)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_137_0_1
  · exact sep_137_0_2
  · exact reverse_sep_137 _ _ sep_137_0_1
  · exact False.elim (hij rfl)
  · exact sep_137_1_2
  · exact reverse_sep_137 _ _ sep_137_0_2
  · exact reverse_sep_137 _ _ sep_137_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_137 (i : Fin 3) :
    topPermutation (orbitRows_code_137 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_137 (i : Fin 3) :
    destinationOffset (orbitRows_code_137 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_138 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_138_0_1 :
    rowAction (orbitRows_code_138 0) (sectionMap (binaryVectorOfMask 8 138)) -
      rowAction (orbitRows_code_138 1) (sectionMap (binaryVectorOfMask 8 138)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_138_0_2 :
    rowAction (orbitRows_code_138 0) (sectionMap (binaryVectorOfMask 8 138)) -
      rowAction (orbitRows_code_138 2) (sectionMap (binaryVectorOfMask 8 138)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_138_1_2 :
    rowAction (orbitRows_code_138 1) (sectionMap (binaryVectorOfMask 8 138)) -
      rowAction (orbitRows_code_138 2) (sectionMap (binaryVectorOfMask 8 138)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_138 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_138 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_138 i) (sectionMap (binaryVectorOfMask 8 138)) -
      rowAction (orbitRows_code_138 j) (sectionMap (binaryVectorOfMask 8 138)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_138_0_1
  · exact sep_138_0_2
  · exact reverse_sep_138 _ _ sep_138_0_1
  · exact False.elim (hij rfl)
  · exact sep_138_1_2
  · exact reverse_sep_138 _ _ sep_138_0_2
  · exact reverse_sep_138 _ _ sep_138_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_138 (i : Fin 3) :
    topPermutation (orbitRows_code_138 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_138 (i : Fin 3) :
    destinationOffset (orbitRows_code_138 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_139 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_139_0_1 :
    rowAction (orbitRows_code_139 0) (sectionMap (binaryVectorOfMask 8 139)) -
      rowAction (orbitRows_code_139 1) (sectionMap (binaryVectorOfMask 8 139)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_139_0_2 :
    rowAction (orbitRows_code_139 0) (sectionMap (binaryVectorOfMask 8 139)) -
      rowAction (orbitRows_code_139 2) (sectionMap (binaryVectorOfMask 8 139)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_139_1_2 :
    rowAction (orbitRows_code_139 1) (sectionMap (binaryVectorOfMask 8 139)) -
      rowAction (orbitRows_code_139 2) (sectionMap (binaryVectorOfMask 8 139)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_139 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_139 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_139 i) (sectionMap (binaryVectorOfMask 8 139)) -
      rowAction (orbitRows_code_139 j) (sectionMap (binaryVectorOfMask 8 139)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_139_0_1
  · exact sep_139_0_2
  · exact reverse_sep_139 _ _ sep_139_0_1
  · exact False.elim (hij rfl)
  · exact sep_139_1_2
  · exact reverse_sep_139 _ _ sep_139_0_2
  · exact reverse_sep_139 _ _ sep_139_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_139 (i : Fin 3) :
    topPermutation (orbitRows_code_139 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_139 (i : Fin 3) :
    destinationOffset (orbitRows_code_139 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_140 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_140_0_1 :
    rowAction (orbitRows_code_140 0) (sectionMap (binaryVectorOfMask 8 140)) -
      rowAction (orbitRows_code_140 1) (sectionMap (binaryVectorOfMask 8 140)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_140_0_2 :
    rowAction (orbitRows_code_140 0) (sectionMap (binaryVectorOfMask 8 140)) -
      rowAction (orbitRows_code_140 2) (sectionMap (binaryVectorOfMask 8 140)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_140_1_2 :
    rowAction (orbitRows_code_140 1) (sectionMap (binaryVectorOfMask 8 140)) -
      rowAction (orbitRows_code_140 2) (sectionMap (binaryVectorOfMask 8 140)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_140 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_140 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_140 i) (sectionMap (binaryVectorOfMask 8 140)) -
      rowAction (orbitRows_code_140 j) (sectionMap (binaryVectorOfMask 8 140)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_140_0_1
  · exact sep_140_0_2
  · exact reverse_sep_140 _ _ sep_140_0_1
  · exact False.elim (hij rfl)
  · exact sep_140_1_2
  · exact reverse_sep_140 _ _ sep_140_0_2
  · exact reverse_sep_140 _ _ sep_140_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_140 (i : Fin 3) :
    topPermutation (orbitRows_code_140 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_140 (i : Fin 3) :
    destinationOffset (orbitRows_code_140 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_141 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_141_0_1 :
    rowAction (orbitRows_code_141 0) (sectionMap (binaryVectorOfMask 8 141)) -
      rowAction (orbitRows_code_141 1) (sectionMap (binaryVectorOfMask 8 141)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_141_0_2 :
    rowAction (orbitRows_code_141 0) (sectionMap (binaryVectorOfMask 8 141)) -
      rowAction (orbitRows_code_141 2) (sectionMap (binaryVectorOfMask 8 141)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_141_1_2 :
    rowAction (orbitRows_code_141 1) (sectionMap (binaryVectorOfMask 8 141)) -
      rowAction (orbitRows_code_141 2) (sectionMap (binaryVectorOfMask 8 141)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_141 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_141 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_141 i) (sectionMap (binaryVectorOfMask 8 141)) -
      rowAction (orbitRows_code_141 j) (sectionMap (binaryVectorOfMask 8 141)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_141_0_1
  · exact sep_141_0_2
  · exact reverse_sep_141 _ _ sep_141_0_1
  · exact False.elim (hij rfl)
  · exact sep_141_1_2
  · exact reverse_sep_141 _ _ sep_141_0_2
  · exact reverse_sep_141 _ _ sep_141_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_141 (i : Fin 3) :
    topPermutation (orbitRows_code_141 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_141 (i : Fin 3) :
    destinationOffset (orbitRows_code_141 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_142 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_142_0_1 :
    rowAction (orbitRows_code_142 0) (sectionMap (binaryVectorOfMask 8 142)) -
      rowAction (orbitRows_code_142 1) (sectionMap (binaryVectorOfMask 8 142)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_142_0_2 :
    rowAction (orbitRows_code_142 0) (sectionMap (binaryVectorOfMask 8 142)) -
      rowAction (orbitRows_code_142 2) (sectionMap (binaryVectorOfMask 8 142)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_142_1_2 :
    rowAction (orbitRows_code_142 1) (sectionMap (binaryVectorOfMask 8 142)) -
      rowAction (orbitRows_code_142 2) (sectionMap (binaryVectorOfMask 8 142)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_142 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_142 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_142 i) (sectionMap (binaryVectorOfMask 8 142)) -
      rowAction (orbitRows_code_142 j) (sectionMap (binaryVectorOfMask 8 142)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_142_0_1
  · exact sep_142_0_2
  · exact reverse_sep_142 _ _ sep_142_0_1
  · exact False.elim (hij rfl)
  · exact sep_142_1_2
  · exact reverse_sep_142 _ _ sep_142_0_2
  · exact reverse_sep_142 _ _ sep_142_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_142 (i : Fin 3) :
    topPermutation (orbitRows_code_142 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_142 (i : Fin 3) :
    destinationOffset (orbitRows_code_142 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_143 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_143_0_1 :
    rowAction (orbitRows_code_143 0) (sectionMap (binaryVectorOfMask 8 143)) -
      rowAction (orbitRows_code_143 1) (sectionMap (binaryVectorOfMask 8 143)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_143_0_2 :
    rowAction (orbitRows_code_143 0) (sectionMap (binaryVectorOfMask 8 143)) -
      rowAction (orbitRows_code_143 2) (sectionMap (binaryVectorOfMask 8 143)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_143_1_2 :
    rowAction (orbitRows_code_143 1) (sectionMap (binaryVectorOfMask 8 143)) -
      rowAction (orbitRows_code_143 2) (sectionMap (binaryVectorOfMask 8 143)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_143 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_143 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_143 i) (sectionMap (binaryVectorOfMask 8 143)) -
      rowAction (orbitRows_code_143 j) (sectionMap (binaryVectorOfMask 8 143)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_143_0_1
  · exact sep_143_0_2
  · exact reverse_sep_143 _ _ sep_143_0_1
  · exact False.elim (hij rfl)
  · exact sep_143_1_2
  · exact reverse_sep_143 _ _ sep_143_0_2
  · exact reverse_sep_143 _ _ sep_143_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_143 (i : Fin 3) :
    topPermutation (orbitRows_code_143 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_143 (i : Fin 3) :
    destinationOffset (orbitRows_code_143 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_144 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_144_0_1 :
    rowAction (orbitRows_code_144 0) (sectionMap (binaryVectorOfMask 8 144)) -
      rowAction (orbitRows_code_144 1) (sectionMap (binaryVectorOfMask 8 144)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_144_0_2 :
    rowAction (orbitRows_code_144 0) (sectionMap (binaryVectorOfMask 8 144)) -
      rowAction (orbitRows_code_144 2) (sectionMap (binaryVectorOfMask 8 144)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_144_1_2 :
    rowAction (orbitRows_code_144 1) (sectionMap (binaryVectorOfMask 8 144)) -
      rowAction (orbitRows_code_144 2) (sectionMap (binaryVectorOfMask 8 144)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_144 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_144 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_144 i) (sectionMap (binaryVectorOfMask 8 144)) -
      rowAction (orbitRows_code_144 j) (sectionMap (binaryVectorOfMask 8 144)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_144_0_1
  · exact sep_144_0_2
  · exact reverse_sep_144 _ _ sep_144_0_1
  · exact False.elim (hij rfl)
  · exact sep_144_1_2
  · exact reverse_sep_144 _ _ sep_144_0_2
  · exact reverse_sep_144 _ _ sep_144_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_144 (i : Fin 3) :
    topPermutation (orbitRows_code_144 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_144 (i : Fin 3) :
    destinationOffset (orbitRows_code_144 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_145 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_145_0_1 :
    rowAction (orbitRows_code_145 0) (sectionMap (binaryVectorOfMask 8 145)) -
      rowAction (orbitRows_code_145 1) (sectionMap (binaryVectorOfMask 8 145)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_145_0_2 :
    rowAction (orbitRows_code_145 0) (sectionMap (binaryVectorOfMask 8 145)) -
      rowAction (orbitRows_code_145 2) (sectionMap (binaryVectorOfMask 8 145)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_145_1_2 :
    rowAction (orbitRows_code_145 1) (sectionMap (binaryVectorOfMask 8 145)) -
      rowAction (orbitRows_code_145 2) (sectionMap (binaryVectorOfMask 8 145)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_145 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_145 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_145 i) (sectionMap (binaryVectorOfMask 8 145)) -
      rowAction (orbitRows_code_145 j) (sectionMap (binaryVectorOfMask 8 145)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_145_0_1
  · exact sep_145_0_2
  · exact reverse_sep_145 _ _ sep_145_0_1
  · exact False.elim (hij rfl)
  · exact sep_145_1_2
  · exact reverse_sep_145 _ _ sep_145_0_2
  · exact reverse_sep_145 _ _ sep_145_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_145 (i : Fin 3) :
    topPermutation (orbitRows_code_145 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_145 (i : Fin 3) :
    destinationOffset (orbitRows_code_145 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_146 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_146_0_1 :
    rowAction (orbitRows_code_146 0) (sectionMap (binaryVectorOfMask 8 146)) -
      rowAction (orbitRows_code_146 1) (sectionMap (binaryVectorOfMask 8 146)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_146_0_2 :
    rowAction (orbitRows_code_146 0) (sectionMap (binaryVectorOfMask 8 146)) -
      rowAction (orbitRows_code_146 2) (sectionMap (binaryVectorOfMask 8 146)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_146_1_2 :
    rowAction (orbitRows_code_146 1) (sectionMap (binaryVectorOfMask 8 146)) -
      rowAction (orbitRows_code_146 2) (sectionMap (binaryVectorOfMask 8 146)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_146 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_146 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_146 i) (sectionMap (binaryVectorOfMask 8 146)) -
      rowAction (orbitRows_code_146 j) (sectionMap (binaryVectorOfMask 8 146)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_146_0_1
  · exact sep_146_0_2
  · exact reverse_sep_146 _ _ sep_146_0_1
  · exact False.elim (hij rfl)
  · exact sep_146_1_2
  · exact reverse_sep_146 _ _ sep_146_0_2
  · exact reverse_sep_146 _ _ sep_146_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_146 (i : Fin 3) :
    topPermutation (orbitRows_code_146 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_146 (i : Fin 3) :
    destinationOffset (orbitRows_code_146 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_147 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_147_0_1 :
    rowAction (orbitRows_code_147 0) (sectionMap (binaryVectorOfMask 8 147)) -
      rowAction (orbitRows_code_147 1) (sectionMap (binaryVectorOfMask 8 147)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_147_0_2 :
    rowAction (orbitRows_code_147 0) (sectionMap (binaryVectorOfMask 8 147)) -
      rowAction (orbitRows_code_147 2) (sectionMap (binaryVectorOfMask 8 147)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_147_1_2 :
    rowAction (orbitRows_code_147 1) (sectionMap (binaryVectorOfMask 8 147)) -
      rowAction (orbitRows_code_147 2) (sectionMap (binaryVectorOfMask 8 147)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_147 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_147 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_147 i) (sectionMap (binaryVectorOfMask 8 147)) -
      rowAction (orbitRows_code_147 j) (sectionMap (binaryVectorOfMask 8 147)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_147_0_1
  · exact sep_147_0_2
  · exact reverse_sep_147 _ _ sep_147_0_1
  · exact False.elim (hij rfl)
  · exact sep_147_1_2
  · exact reverse_sep_147 _ _ sep_147_0_2
  · exact reverse_sep_147 _ _ sep_147_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_147 (i : Fin 3) :
    topPermutation (orbitRows_code_147 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_147 (i : Fin 3) :
    destinationOffset (orbitRows_code_147 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_148 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_148_0_1 :
    rowAction (orbitRows_code_148 0) (sectionMap (binaryVectorOfMask 8 148)) -
      rowAction (orbitRows_code_148 1) (sectionMap (binaryVectorOfMask 8 148)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_148_0_2 :
    rowAction (orbitRows_code_148 0) (sectionMap (binaryVectorOfMask 8 148)) -
      rowAction (orbitRows_code_148 2) (sectionMap (binaryVectorOfMask 8 148)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_148_1_2 :
    rowAction (orbitRows_code_148 1) (sectionMap (binaryVectorOfMask 8 148)) -
      rowAction (orbitRows_code_148 2) (sectionMap (binaryVectorOfMask 8 148)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_148 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_148 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_148 i) (sectionMap (binaryVectorOfMask 8 148)) -
      rowAction (orbitRows_code_148 j) (sectionMap (binaryVectorOfMask 8 148)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_148_0_1
  · exact sep_148_0_2
  · exact reverse_sep_148 _ _ sep_148_0_1
  · exact False.elim (hij rfl)
  · exact sep_148_1_2
  · exact reverse_sep_148 _ _ sep_148_0_2
  · exact reverse_sep_148 _ _ sep_148_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_148 (i : Fin 3) :
    topPermutation (orbitRows_code_148 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_148 (i : Fin 3) :
    destinationOffset (orbitRows_code_148 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_149 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_149_0_1 :
    rowAction (orbitRows_code_149 0) (sectionMap (binaryVectorOfMask 8 149)) -
      rowAction (orbitRows_code_149 1) (sectionMap (binaryVectorOfMask 8 149)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_149_0_2 :
    rowAction (orbitRows_code_149 0) (sectionMap (binaryVectorOfMask 8 149)) -
      rowAction (orbitRows_code_149 2) (sectionMap (binaryVectorOfMask 8 149)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_149_1_2 :
    rowAction (orbitRows_code_149 1) (sectionMap (binaryVectorOfMask 8 149)) -
      rowAction (orbitRows_code_149 2) (sectionMap (binaryVectorOfMask 8 149)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_149 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_149 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_149 i) (sectionMap (binaryVectorOfMask 8 149)) -
      rowAction (orbitRows_code_149 j) (sectionMap (binaryVectorOfMask 8 149)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_149_0_1
  · exact sep_149_0_2
  · exact reverse_sep_149 _ _ sep_149_0_1
  · exact False.elim (hij rfl)
  · exact sep_149_1_2
  · exact reverse_sep_149 _ _ sep_149_0_2
  · exact reverse_sep_149 _ _ sep_149_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_149 (i : Fin 3) :
    topPermutation (orbitRows_code_149 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_149 (i : Fin 3) :
    destinationOffset (orbitRows_code_149 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_150 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_150_0_1 :
    rowAction (orbitRows_code_150 0) (sectionMap (binaryVectorOfMask 8 150)) -
      rowAction (orbitRows_code_150 1) (sectionMap (binaryVectorOfMask 8 150)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_150_0_2 :
    rowAction (orbitRows_code_150 0) (sectionMap (binaryVectorOfMask 8 150)) -
      rowAction (orbitRows_code_150 2) (sectionMap (binaryVectorOfMask 8 150)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_150_1_2 :
    rowAction (orbitRows_code_150 1) (sectionMap (binaryVectorOfMask 8 150)) -
      rowAction (orbitRows_code_150 2) (sectionMap (binaryVectorOfMask 8 150)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_150 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_150 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_150 i) (sectionMap (binaryVectorOfMask 8 150)) -
      rowAction (orbitRows_code_150 j) (sectionMap (binaryVectorOfMask 8 150)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_150_0_1
  · exact sep_150_0_2
  · exact reverse_sep_150 _ _ sep_150_0_1
  · exact False.elim (hij rfl)
  · exact sep_150_1_2
  · exact reverse_sep_150 _ _ sep_150_0_2
  · exact reverse_sep_150 _ _ sep_150_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_150 (i : Fin 3) :
    topPermutation (orbitRows_code_150 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_150 (i : Fin 3) :
    destinationOffset (orbitRows_code_150 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_151 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_151_0_1 :
    rowAction (orbitRows_code_151 0) (sectionMap (binaryVectorOfMask 8 151)) -
      rowAction (orbitRows_code_151 1) (sectionMap (binaryVectorOfMask 8 151)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_151_0_2 :
    rowAction (orbitRows_code_151 0) (sectionMap (binaryVectorOfMask 8 151)) -
      rowAction (orbitRows_code_151 2) (sectionMap (binaryVectorOfMask 8 151)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_151_1_2 :
    rowAction (orbitRows_code_151 1) (sectionMap (binaryVectorOfMask 8 151)) -
      rowAction (orbitRows_code_151 2) (sectionMap (binaryVectorOfMask 8 151)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_151 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_151 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_151 i) (sectionMap (binaryVectorOfMask 8 151)) -
      rowAction (orbitRows_code_151 j) (sectionMap (binaryVectorOfMask 8 151)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_151_0_1
  · exact sep_151_0_2
  · exact reverse_sep_151 _ _ sep_151_0_1
  · exact False.elim (hij rfl)
  · exact sep_151_1_2
  · exact reverse_sep_151 _ _ sep_151_0_2
  · exact reverse_sep_151 _ _ sep_151_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_151 (i : Fin 3) :
    topPermutation (orbitRows_code_151 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_151 (i : Fin 3) :
    destinationOffset (orbitRows_code_151 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_152 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_152_0_1 :
    rowAction (orbitRows_code_152 0) (sectionMap (binaryVectorOfMask 8 152)) -
      rowAction (orbitRows_code_152 1) (sectionMap (binaryVectorOfMask 8 152)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_152_0_2 :
    rowAction (orbitRows_code_152 0) (sectionMap (binaryVectorOfMask 8 152)) -
      rowAction (orbitRows_code_152 2) (sectionMap (binaryVectorOfMask 8 152)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_152_1_2 :
    rowAction (orbitRows_code_152 1) (sectionMap (binaryVectorOfMask 8 152)) -
      rowAction (orbitRows_code_152 2) (sectionMap (binaryVectorOfMask 8 152)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_152 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_152 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_152 i) (sectionMap (binaryVectorOfMask 8 152)) -
      rowAction (orbitRows_code_152 j) (sectionMap (binaryVectorOfMask 8 152)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_152_0_1
  · exact sep_152_0_2
  · exact reverse_sep_152 _ _ sep_152_0_1
  · exact False.elim (hij rfl)
  · exact sep_152_1_2
  · exact reverse_sep_152 _ _ sep_152_0_2
  · exact reverse_sep_152 _ _ sep_152_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_152 (i : Fin 3) :
    topPermutation (orbitRows_code_152 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_152 (i : Fin 3) :
    destinationOffset (orbitRows_code_152 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_153 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_153_0_1 :
    rowAction (orbitRows_code_153 0) (sectionMap (binaryVectorOfMask 8 153)) -
      rowAction (orbitRows_code_153 1) (sectionMap (binaryVectorOfMask 8 153)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_153_0_2 :
    rowAction (orbitRows_code_153 0) (sectionMap (binaryVectorOfMask 8 153)) -
      rowAction (orbitRows_code_153 2) (sectionMap (binaryVectorOfMask 8 153)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_153_1_2 :
    rowAction (orbitRows_code_153 1) (sectionMap (binaryVectorOfMask 8 153)) -
      rowAction (orbitRows_code_153 2) (sectionMap (binaryVectorOfMask 8 153)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_153 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_153 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_153 i) (sectionMap (binaryVectorOfMask 8 153)) -
      rowAction (orbitRows_code_153 j) (sectionMap (binaryVectorOfMask 8 153)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_153_0_1
  · exact sep_153_0_2
  · exact reverse_sep_153 _ _ sep_153_0_1
  · exact False.elim (hij rfl)
  · exact sep_153_1_2
  · exact reverse_sep_153 _ _ sep_153_0_2
  · exact reverse_sep_153 _ _ sep_153_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_153 (i : Fin 3) :
    topPermutation (orbitRows_code_153 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_153 (i : Fin 3) :
    destinationOffset (orbitRows_code_153 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_154 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_154_0_1 :
    rowAction (orbitRows_code_154 0) (sectionMap (binaryVectorOfMask 8 154)) -
      rowAction (orbitRows_code_154 1) (sectionMap (binaryVectorOfMask 8 154)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_154_0_2 :
    rowAction (orbitRows_code_154 0) (sectionMap (binaryVectorOfMask 8 154)) -
      rowAction (orbitRows_code_154 2) (sectionMap (binaryVectorOfMask 8 154)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_154_1_2 :
    rowAction (orbitRows_code_154 1) (sectionMap (binaryVectorOfMask 8 154)) -
      rowAction (orbitRows_code_154 2) (sectionMap (binaryVectorOfMask 8 154)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_154 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_154 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_154 i) (sectionMap (binaryVectorOfMask 8 154)) -
      rowAction (orbitRows_code_154 j) (sectionMap (binaryVectorOfMask 8 154)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_154_0_1
  · exact sep_154_0_2
  · exact reverse_sep_154 _ _ sep_154_0_1
  · exact False.elim (hij rfl)
  · exact sep_154_1_2
  · exact reverse_sep_154 _ _ sep_154_0_2
  · exact reverse_sep_154 _ _ sep_154_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_154 (i : Fin 3) :
    topPermutation (orbitRows_code_154 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_154 (i : Fin 3) :
    destinationOffset (orbitRows_code_154 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_155 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_155_0_1 :
    rowAction (orbitRows_code_155 0) (sectionMap (binaryVectorOfMask 8 155)) -
      rowAction (orbitRows_code_155 1) (sectionMap (binaryVectorOfMask 8 155)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_155_0_2 :
    rowAction (orbitRows_code_155 0) (sectionMap (binaryVectorOfMask 8 155)) -
      rowAction (orbitRows_code_155 2) (sectionMap (binaryVectorOfMask 8 155)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_155_1_2 :
    rowAction (orbitRows_code_155 1) (sectionMap (binaryVectorOfMask 8 155)) -
      rowAction (orbitRows_code_155 2) (sectionMap (binaryVectorOfMask 8 155)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_155 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_155 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_155 i) (sectionMap (binaryVectorOfMask 8 155)) -
      rowAction (orbitRows_code_155 j) (sectionMap (binaryVectorOfMask 8 155)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_155_0_1
  · exact sep_155_0_2
  · exact reverse_sep_155 _ _ sep_155_0_1
  · exact False.elim (hij rfl)
  · exact sep_155_1_2
  · exact reverse_sep_155 _ _ sep_155_0_2
  · exact reverse_sep_155 _ _ sep_155_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_155 (i : Fin 3) :
    topPermutation (orbitRows_code_155 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_155 (i : Fin 3) :
    destinationOffset (orbitRows_code_155 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_156 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_156_0_1 :
    rowAction (orbitRows_code_156 0) (sectionMap (binaryVectorOfMask 8 156)) -
      rowAction (orbitRows_code_156 1) (sectionMap (binaryVectorOfMask 8 156)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_156_0_2 :
    rowAction (orbitRows_code_156 0) (sectionMap (binaryVectorOfMask 8 156)) -
      rowAction (orbitRows_code_156 2) (sectionMap (binaryVectorOfMask 8 156)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_156_1_2 :
    rowAction (orbitRows_code_156 1) (sectionMap (binaryVectorOfMask 8 156)) -
      rowAction (orbitRows_code_156 2) (sectionMap (binaryVectorOfMask 8 156)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_156 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_156 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_156 i) (sectionMap (binaryVectorOfMask 8 156)) -
      rowAction (orbitRows_code_156 j) (sectionMap (binaryVectorOfMask 8 156)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_156_0_1
  · exact sep_156_0_2
  · exact reverse_sep_156 _ _ sep_156_0_1
  · exact False.elim (hij rfl)
  · exact sep_156_1_2
  · exact reverse_sep_156 _ _ sep_156_0_2
  · exact reverse_sep_156 _ _ sep_156_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_156 (i : Fin 3) :
    topPermutation (orbitRows_code_156 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_156 (i : Fin 3) :
    destinationOffset (orbitRows_code_156 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_157 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_157_0_1 :
    rowAction (orbitRows_code_157 0) (sectionMap (binaryVectorOfMask 8 157)) -
      rowAction (orbitRows_code_157 1) (sectionMap (binaryVectorOfMask 8 157)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_157_0_2 :
    rowAction (orbitRows_code_157 0) (sectionMap (binaryVectorOfMask 8 157)) -
      rowAction (orbitRows_code_157 2) (sectionMap (binaryVectorOfMask 8 157)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_157_1_2 :
    rowAction (orbitRows_code_157 1) (sectionMap (binaryVectorOfMask 8 157)) -
      rowAction (orbitRows_code_157 2) (sectionMap (binaryVectorOfMask 8 157)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_157 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_157 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_157 i) (sectionMap (binaryVectorOfMask 8 157)) -
      rowAction (orbitRows_code_157 j) (sectionMap (binaryVectorOfMask 8 157)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_157_0_1
  · exact sep_157_0_2
  · exact reverse_sep_157 _ _ sep_157_0_1
  · exact False.elim (hij rfl)
  · exact sep_157_1_2
  · exact reverse_sep_157 _ _ sep_157_0_2
  · exact reverse_sep_157 _ _ sep_157_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_157 (i : Fin 3) :
    topPermutation (orbitRows_code_157 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_157 (i : Fin 3) :
    destinationOffset (orbitRows_code_157 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_158 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_158_0_1 :
    rowAction (orbitRows_code_158 0) (sectionMap (binaryVectorOfMask 8 158)) -
      rowAction (orbitRows_code_158 1) (sectionMap (binaryVectorOfMask 8 158)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_158_0_2 :
    rowAction (orbitRows_code_158 0) (sectionMap (binaryVectorOfMask 8 158)) -
      rowAction (orbitRows_code_158 2) (sectionMap (binaryVectorOfMask 8 158)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_158_1_2 :
    rowAction (orbitRows_code_158 1) (sectionMap (binaryVectorOfMask 8 158)) -
      rowAction (orbitRows_code_158 2) (sectionMap (binaryVectorOfMask 8 158)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_158 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_158 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_158 i) (sectionMap (binaryVectorOfMask 8 158)) -
      rowAction (orbitRows_code_158 j) (sectionMap (binaryVectorOfMask 8 158)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_158_0_1
  · exact sep_158_0_2
  · exact reverse_sep_158 _ _ sep_158_0_1
  · exact False.elim (hij rfl)
  · exact sep_158_1_2
  · exact reverse_sep_158 _ _ sep_158_0_2
  · exact reverse_sep_158 _ _ sep_158_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_158 (i : Fin 3) :
    topPermutation (orbitRows_code_158 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_158 (i : Fin 3) :
    destinationOffset (orbitRows_code_158 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_159 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_159_0_1 :
    rowAction (orbitRows_code_159 0) (sectionMap (binaryVectorOfMask 8 159)) -
      rowAction (orbitRows_code_159 1) (sectionMap (binaryVectorOfMask 8 159)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_159_0_2 :
    rowAction (orbitRows_code_159 0) (sectionMap (binaryVectorOfMask 8 159)) -
      rowAction (orbitRows_code_159 2) (sectionMap (binaryVectorOfMask 8 159)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_159_1_2 :
    rowAction (orbitRows_code_159 1) (sectionMap (binaryVectorOfMask 8 159)) -
      rowAction (orbitRows_code_159 2) (sectionMap (binaryVectorOfMask 8 159)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_159 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_159 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_159 i) (sectionMap (binaryVectorOfMask 8 159)) -
      rowAction (orbitRows_code_159 j) (sectionMap (binaryVectorOfMask 8 159)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_159_0_1
  · exact sep_159_0_2
  · exact reverse_sep_159 _ _ sep_159_0_1
  · exact False.elim (hij rfl)
  · exact sep_159_1_2
  · exact reverse_sep_159 _ _ sep_159_0_2
  · exact reverse_sep_159 _ _ sep_159_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_159 (i : Fin 3) :
    topPermutation (orbitRows_code_159 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_159 (i : Fin 3) :
    destinationOffset (orbitRows_code_159 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_160 : Fin 3 → Fin 128 := ![0,2,8]

private theorem sep_160_0_1 :
    rowAction (orbitRows_code_160 0) (sectionMap (binaryVectorOfMask 8 160)) -
      rowAction (orbitRows_code_160 1) (sectionMap (binaryVectorOfMask 8 160)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_160_0_2 :
    rowAction (orbitRows_code_160 0) (sectionMap (binaryVectorOfMask 8 160)) -
      rowAction (orbitRows_code_160 2) (sectionMap (binaryVectorOfMask 8 160)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_160_1_2 :
    rowAction (orbitRows_code_160 1) (sectionMap (binaryVectorOfMask 8 160)) -
      rowAction (orbitRows_code_160 2) (sectionMap (binaryVectorOfMask 8 160)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_160 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_160 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_160 i) (sectionMap (binaryVectorOfMask 8 160)) -
      rowAction (orbitRows_code_160 j) (sectionMap (binaryVectorOfMask 8 160)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_160_0_1
  · exact sep_160_0_2
  · exact reverse_sep_160 _ _ sep_160_0_1
  · exact False.elim (hij rfl)
  · exact sep_160_1_2
  · exact reverse_sep_160 _ _ sep_160_0_2
  · exact reverse_sep_160 _ _ sep_160_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_160 (i : Fin 3) :
    topPermutation (orbitRows_code_160 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_160 (i : Fin 3) :
    destinationOffset (orbitRows_code_160 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_161 : Fin 3 → Fin 128 := ![0,2,8]

private theorem sep_161_0_1 :
    rowAction (orbitRows_code_161 0) (sectionMap (binaryVectorOfMask 8 161)) -
      rowAction (orbitRows_code_161 1) (sectionMap (binaryVectorOfMask 8 161)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_161_0_2 :
    rowAction (orbitRows_code_161 0) (sectionMap (binaryVectorOfMask 8 161)) -
      rowAction (orbitRows_code_161 2) (sectionMap (binaryVectorOfMask 8 161)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_161_1_2 :
    rowAction (orbitRows_code_161 1) (sectionMap (binaryVectorOfMask 8 161)) -
      rowAction (orbitRows_code_161 2) (sectionMap (binaryVectorOfMask 8 161)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_161 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_161 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_161 i) (sectionMap (binaryVectorOfMask 8 161)) -
      rowAction (orbitRows_code_161 j) (sectionMap (binaryVectorOfMask 8 161)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_161_0_1
  · exact sep_161_0_2
  · exact reverse_sep_161 _ _ sep_161_0_1
  · exact False.elim (hij rfl)
  · exact sep_161_1_2
  · exact reverse_sep_161 _ _ sep_161_0_2
  · exact reverse_sep_161 _ _ sep_161_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_161 (i : Fin 3) :
    topPermutation (orbitRows_code_161 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_161 (i : Fin 3) :
    destinationOffset (orbitRows_code_161 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_162 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_162_0_1 :
    rowAction (orbitRows_code_162 0) (sectionMap (binaryVectorOfMask 8 162)) -
      rowAction (orbitRows_code_162 1) (sectionMap (binaryVectorOfMask 8 162)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_162_0_2 :
    rowAction (orbitRows_code_162 0) (sectionMap (binaryVectorOfMask 8 162)) -
      rowAction (orbitRows_code_162 2) (sectionMap (binaryVectorOfMask 8 162)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_162_1_2 :
    rowAction (orbitRows_code_162 1) (sectionMap (binaryVectorOfMask 8 162)) -
      rowAction (orbitRows_code_162 2) (sectionMap (binaryVectorOfMask 8 162)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_162 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_162 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_162 i) (sectionMap (binaryVectorOfMask 8 162)) -
      rowAction (orbitRows_code_162 j) (sectionMap (binaryVectorOfMask 8 162)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_162_0_1
  · exact sep_162_0_2
  · exact reverse_sep_162 _ _ sep_162_0_1
  · exact False.elim (hij rfl)
  · exact sep_162_1_2
  · exact reverse_sep_162 _ _ sep_162_0_2
  · exact reverse_sep_162 _ _ sep_162_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_162 (i : Fin 3) :
    topPermutation (orbitRows_code_162 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_162 (i : Fin 3) :
    destinationOffset (orbitRows_code_162 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_163 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_163_0_1 :
    rowAction (orbitRows_code_163 0) (sectionMap (binaryVectorOfMask 8 163)) -
      rowAction (orbitRows_code_163 1) (sectionMap (binaryVectorOfMask 8 163)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_163_0_2 :
    rowAction (orbitRows_code_163 0) (sectionMap (binaryVectorOfMask 8 163)) -
      rowAction (orbitRows_code_163 2) (sectionMap (binaryVectorOfMask 8 163)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_163_1_2 :
    rowAction (orbitRows_code_163 1) (sectionMap (binaryVectorOfMask 8 163)) -
      rowAction (orbitRows_code_163 2) (sectionMap (binaryVectorOfMask 8 163)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_163 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_163 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_163 i) (sectionMap (binaryVectorOfMask 8 163)) -
      rowAction (orbitRows_code_163 j) (sectionMap (binaryVectorOfMask 8 163)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_163_0_1
  · exact sep_163_0_2
  · exact reverse_sep_163 _ _ sep_163_0_1
  · exact False.elim (hij rfl)
  · exact sep_163_1_2
  · exact reverse_sep_163 _ _ sep_163_0_2
  · exact reverse_sep_163 _ _ sep_163_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_163 (i : Fin 3) :
    topPermutation (orbitRows_code_163 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_163 (i : Fin 3) :
    destinationOffset (orbitRows_code_163 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_164 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_164_0_1 :
    rowAction (orbitRows_code_164 0) (sectionMap (binaryVectorOfMask 8 164)) -
      rowAction (orbitRows_code_164 1) (sectionMap (binaryVectorOfMask 8 164)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_164_0_2 :
    rowAction (orbitRows_code_164 0) (sectionMap (binaryVectorOfMask 8 164)) -
      rowAction (orbitRows_code_164 2) (sectionMap (binaryVectorOfMask 8 164)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_164_1_2 :
    rowAction (orbitRows_code_164 1) (sectionMap (binaryVectorOfMask 8 164)) -
      rowAction (orbitRows_code_164 2) (sectionMap (binaryVectorOfMask 8 164)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_164 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_164 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_164 i) (sectionMap (binaryVectorOfMask 8 164)) -
      rowAction (orbitRows_code_164 j) (sectionMap (binaryVectorOfMask 8 164)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_164_0_1
  · exact sep_164_0_2
  · exact reverse_sep_164 _ _ sep_164_0_1
  · exact False.elim (hij rfl)
  · exact sep_164_1_2
  · exact reverse_sep_164 _ _ sep_164_0_2
  · exact reverse_sep_164 _ _ sep_164_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_164 (i : Fin 3) :
    topPermutation (orbitRows_code_164 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_164 (i : Fin 3) :
    destinationOffset (orbitRows_code_164 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_165 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_165_0_1 :
    rowAction (orbitRows_code_165 0) (sectionMap (binaryVectorOfMask 8 165)) -
      rowAction (orbitRows_code_165 1) (sectionMap (binaryVectorOfMask 8 165)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_165_0_2 :
    rowAction (orbitRows_code_165 0) (sectionMap (binaryVectorOfMask 8 165)) -
      rowAction (orbitRows_code_165 2) (sectionMap (binaryVectorOfMask 8 165)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_165_1_2 :
    rowAction (orbitRows_code_165 1) (sectionMap (binaryVectorOfMask 8 165)) -
      rowAction (orbitRows_code_165 2) (sectionMap (binaryVectorOfMask 8 165)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_165 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_165 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_165 i) (sectionMap (binaryVectorOfMask 8 165)) -
      rowAction (orbitRows_code_165 j) (sectionMap (binaryVectorOfMask 8 165)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_165_0_1
  · exact sep_165_0_2
  · exact reverse_sep_165 _ _ sep_165_0_1
  · exact False.elim (hij rfl)
  · exact sep_165_1_2
  · exact reverse_sep_165 _ _ sep_165_0_2
  · exact reverse_sep_165 _ _ sep_165_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_165 (i : Fin 3) :
    topPermutation (orbitRows_code_165 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_165 (i : Fin 3) :
    destinationOffset (orbitRows_code_165 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_166 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_166_0_1 :
    rowAction (orbitRows_code_166 0) (sectionMap (binaryVectorOfMask 8 166)) -
      rowAction (orbitRows_code_166 1) (sectionMap (binaryVectorOfMask 8 166)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_166_0_2 :
    rowAction (orbitRows_code_166 0) (sectionMap (binaryVectorOfMask 8 166)) -
      rowAction (orbitRows_code_166 2) (sectionMap (binaryVectorOfMask 8 166)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_166_1_2 :
    rowAction (orbitRows_code_166 1) (sectionMap (binaryVectorOfMask 8 166)) -
      rowAction (orbitRows_code_166 2) (sectionMap (binaryVectorOfMask 8 166)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_166 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_166 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_166 i) (sectionMap (binaryVectorOfMask 8 166)) -
      rowAction (orbitRows_code_166 j) (sectionMap (binaryVectorOfMask 8 166)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_166_0_1
  · exact sep_166_0_2
  · exact reverse_sep_166 _ _ sep_166_0_1
  · exact False.elim (hij rfl)
  · exact sep_166_1_2
  · exact reverse_sep_166 _ _ sep_166_0_2
  · exact reverse_sep_166 _ _ sep_166_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_166 (i : Fin 3) :
    topPermutation (orbitRows_code_166 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_166 (i : Fin 3) :
    destinationOffset (orbitRows_code_166 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_167 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_167_0_1 :
    rowAction (orbitRows_code_167 0) (sectionMap (binaryVectorOfMask 8 167)) -
      rowAction (orbitRows_code_167 1) (sectionMap (binaryVectorOfMask 8 167)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_167_0_2 :
    rowAction (orbitRows_code_167 0) (sectionMap (binaryVectorOfMask 8 167)) -
      rowAction (orbitRows_code_167 2) (sectionMap (binaryVectorOfMask 8 167)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_167_1_2 :
    rowAction (orbitRows_code_167 1) (sectionMap (binaryVectorOfMask 8 167)) -
      rowAction (orbitRows_code_167 2) (sectionMap (binaryVectorOfMask 8 167)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_167 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_167 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_167 i) (sectionMap (binaryVectorOfMask 8 167)) -
      rowAction (orbitRows_code_167 j) (sectionMap (binaryVectorOfMask 8 167)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_167_0_1
  · exact sep_167_0_2
  · exact reverse_sep_167 _ _ sep_167_0_1
  · exact False.elim (hij rfl)
  · exact sep_167_1_2
  · exact reverse_sep_167 _ _ sep_167_0_2
  · exact reverse_sep_167 _ _ sep_167_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_167 (i : Fin 3) :
    topPermutation (orbitRows_code_167 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_167 (i : Fin 3) :
    destinationOffset (orbitRows_code_167 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_168 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_168_0_1 :
    rowAction (orbitRows_code_168 0) (sectionMap (binaryVectorOfMask 8 168)) -
      rowAction (orbitRows_code_168 1) (sectionMap (binaryVectorOfMask 8 168)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_168_0_2 :
    rowAction (orbitRows_code_168 0) (sectionMap (binaryVectorOfMask 8 168)) -
      rowAction (orbitRows_code_168 2) (sectionMap (binaryVectorOfMask 8 168)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_168_1_2 :
    rowAction (orbitRows_code_168 1) (sectionMap (binaryVectorOfMask 8 168)) -
      rowAction (orbitRows_code_168 2) (sectionMap (binaryVectorOfMask 8 168)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_168 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_168 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_168 i) (sectionMap (binaryVectorOfMask 8 168)) -
      rowAction (orbitRows_code_168 j) (sectionMap (binaryVectorOfMask 8 168)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_168_0_1
  · exact sep_168_0_2
  · exact reverse_sep_168 _ _ sep_168_0_1
  · exact False.elim (hij rfl)
  · exact sep_168_1_2
  · exact reverse_sep_168 _ _ sep_168_0_2
  · exact reverse_sep_168 _ _ sep_168_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_168 (i : Fin 3) :
    topPermutation (orbitRows_code_168 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_168 (i : Fin 3) :
    destinationOffset (orbitRows_code_168 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_169 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_169_0_1 :
    rowAction (orbitRows_code_169 0) (sectionMap (binaryVectorOfMask 8 169)) -
      rowAction (orbitRows_code_169 1) (sectionMap (binaryVectorOfMask 8 169)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_169_0_2 :
    rowAction (orbitRows_code_169 0) (sectionMap (binaryVectorOfMask 8 169)) -
      rowAction (orbitRows_code_169 2) (sectionMap (binaryVectorOfMask 8 169)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_169_1_2 :
    rowAction (orbitRows_code_169 1) (sectionMap (binaryVectorOfMask 8 169)) -
      rowAction (orbitRows_code_169 2) (sectionMap (binaryVectorOfMask 8 169)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_169 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_169 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_169 i) (sectionMap (binaryVectorOfMask 8 169)) -
      rowAction (orbitRows_code_169 j) (sectionMap (binaryVectorOfMask 8 169)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_169_0_1
  · exact sep_169_0_2
  · exact reverse_sep_169 _ _ sep_169_0_1
  · exact False.elim (hij rfl)
  · exact sep_169_1_2
  · exact reverse_sep_169 _ _ sep_169_0_2
  · exact reverse_sep_169 _ _ sep_169_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_169 (i : Fin 3) :
    topPermutation (orbitRows_code_169 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_169 (i : Fin 3) :
    destinationOffset (orbitRows_code_169 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_170 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_170_0_1 :
    rowAction (orbitRows_code_170 0) (sectionMap (binaryVectorOfMask 8 170)) -
      rowAction (orbitRows_code_170 1) (sectionMap (binaryVectorOfMask 8 170)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_170_0_2 :
    rowAction (orbitRows_code_170 0) (sectionMap (binaryVectorOfMask 8 170)) -
      rowAction (orbitRows_code_170 2) (sectionMap (binaryVectorOfMask 8 170)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_170_1_2 :
    rowAction (orbitRows_code_170 1) (sectionMap (binaryVectorOfMask 8 170)) -
      rowAction (orbitRows_code_170 2) (sectionMap (binaryVectorOfMask 8 170)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_170 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_170 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_170 i) (sectionMap (binaryVectorOfMask 8 170)) -
      rowAction (orbitRows_code_170 j) (sectionMap (binaryVectorOfMask 8 170)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_170_0_1
  · exact sep_170_0_2
  · exact reverse_sep_170 _ _ sep_170_0_1
  · exact False.elim (hij rfl)
  · exact sep_170_1_2
  · exact reverse_sep_170 _ _ sep_170_0_2
  · exact reverse_sep_170 _ _ sep_170_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_170 (i : Fin 3) :
    topPermutation (orbitRows_code_170 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_170 (i : Fin 3) :
    destinationOffset (orbitRows_code_170 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_171 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_171_0_1 :
    rowAction (orbitRows_code_171 0) (sectionMap (binaryVectorOfMask 8 171)) -
      rowAction (orbitRows_code_171 1) (sectionMap (binaryVectorOfMask 8 171)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_171_0_2 :
    rowAction (orbitRows_code_171 0) (sectionMap (binaryVectorOfMask 8 171)) -
      rowAction (orbitRows_code_171 2) (sectionMap (binaryVectorOfMask 8 171)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_171_1_2 :
    rowAction (orbitRows_code_171 1) (sectionMap (binaryVectorOfMask 8 171)) -
      rowAction (orbitRows_code_171 2) (sectionMap (binaryVectorOfMask 8 171)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_171 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_171 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_171 i) (sectionMap (binaryVectorOfMask 8 171)) -
      rowAction (orbitRows_code_171 j) (sectionMap (binaryVectorOfMask 8 171)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_171_0_1
  · exact sep_171_0_2
  · exact reverse_sep_171 _ _ sep_171_0_1
  · exact False.elim (hij rfl)
  · exact sep_171_1_2
  · exact reverse_sep_171 _ _ sep_171_0_2
  · exact reverse_sep_171 _ _ sep_171_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_171 (i : Fin 3) :
    topPermutation (orbitRows_code_171 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_171 (i : Fin 3) :
    destinationOffset (orbitRows_code_171 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_172 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_172_0_1 :
    rowAction (orbitRows_code_172 0) (sectionMap (binaryVectorOfMask 8 172)) -
      rowAction (orbitRows_code_172 1) (sectionMap (binaryVectorOfMask 8 172)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_172_0_2 :
    rowAction (orbitRows_code_172 0) (sectionMap (binaryVectorOfMask 8 172)) -
      rowAction (orbitRows_code_172 2) (sectionMap (binaryVectorOfMask 8 172)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_172_1_2 :
    rowAction (orbitRows_code_172 1) (sectionMap (binaryVectorOfMask 8 172)) -
      rowAction (orbitRows_code_172 2) (sectionMap (binaryVectorOfMask 8 172)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_172 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_172 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_172 i) (sectionMap (binaryVectorOfMask 8 172)) -
      rowAction (orbitRows_code_172 j) (sectionMap (binaryVectorOfMask 8 172)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_172_0_1
  · exact sep_172_0_2
  · exact reverse_sep_172 _ _ sep_172_0_1
  · exact False.elim (hij rfl)
  · exact sep_172_1_2
  · exact reverse_sep_172 _ _ sep_172_0_2
  · exact reverse_sep_172 _ _ sep_172_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_172 (i : Fin 3) :
    topPermutation (orbitRows_code_172 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_172 (i : Fin 3) :
    destinationOffset (orbitRows_code_172 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_173 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_173_0_1 :
    rowAction (orbitRows_code_173 0) (sectionMap (binaryVectorOfMask 8 173)) -
      rowAction (orbitRows_code_173 1) (sectionMap (binaryVectorOfMask 8 173)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_173_0_2 :
    rowAction (orbitRows_code_173 0) (sectionMap (binaryVectorOfMask 8 173)) -
      rowAction (orbitRows_code_173 2) (sectionMap (binaryVectorOfMask 8 173)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_173_1_2 :
    rowAction (orbitRows_code_173 1) (sectionMap (binaryVectorOfMask 8 173)) -
      rowAction (orbitRows_code_173 2) (sectionMap (binaryVectorOfMask 8 173)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_173 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_173 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_173 i) (sectionMap (binaryVectorOfMask 8 173)) -
      rowAction (orbitRows_code_173 j) (sectionMap (binaryVectorOfMask 8 173)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_173_0_1
  · exact sep_173_0_2
  · exact reverse_sep_173 _ _ sep_173_0_1
  · exact False.elim (hij rfl)
  · exact sep_173_1_2
  · exact reverse_sep_173 _ _ sep_173_0_2
  · exact reverse_sep_173 _ _ sep_173_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_173 (i : Fin 3) :
    topPermutation (orbitRows_code_173 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_173 (i : Fin 3) :
    destinationOffset (orbitRows_code_173 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_174 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_174_0_1 :
    rowAction (orbitRows_code_174 0) (sectionMap (binaryVectorOfMask 8 174)) -
      rowAction (orbitRows_code_174 1) (sectionMap (binaryVectorOfMask 8 174)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_174_0_2 :
    rowAction (orbitRows_code_174 0) (sectionMap (binaryVectorOfMask 8 174)) -
      rowAction (orbitRows_code_174 2) (sectionMap (binaryVectorOfMask 8 174)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_174_1_2 :
    rowAction (orbitRows_code_174 1) (sectionMap (binaryVectorOfMask 8 174)) -
      rowAction (orbitRows_code_174 2) (sectionMap (binaryVectorOfMask 8 174)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_174 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_174 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_174 i) (sectionMap (binaryVectorOfMask 8 174)) -
      rowAction (orbitRows_code_174 j) (sectionMap (binaryVectorOfMask 8 174)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_174_0_1
  · exact sep_174_0_2
  · exact reverse_sep_174 _ _ sep_174_0_1
  · exact False.elim (hij rfl)
  · exact sep_174_1_2
  · exact reverse_sep_174 _ _ sep_174_0_2
  · exact reverse_sep_174 _ _ sep_174_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_174 (i : Fin 3) :
    topPermutation (orbitRows_code_174 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_174 (i : Fin 3) :
    destinationOffset (orbitRows_code_174 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_175 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_175_0_1 :
    rowAction (orbitRows_code_175 0) (sectionMap (binaryVectorOfMask 8 175)) -
      rowAction (orbitRows_code_175 1) (sectionMap (binaryVectorOfMask 8 175)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_175_0_2 :
    rowAction (orbitRows_code_175 0) (sectionMap (binaryVectorOfMask 8 175)) -
      rowAction (orbitRows_code_175 2) (sectionMap (binaryVectorOfMask 8 175)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_175_1_2 :
    rowAction (orbitRows_code_175 1) (sectionMap (binaryVectorOfMask 8 175)) -
      rowAction (orbitRows_code_175 2) (sectionMap (binaryVectorOfMask 8 175)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_175 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_175 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_175 i) (sectionMap (binaryVectorOfMask 8 175)) -
      rowAction (orbitRows_code_175 j) (sectionMap (binaryVectorOfMask 8 175)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_175_0_1
  · exact sep_175_0_2
  · exact reverse_sep_175 _ _ sep_175_0_1
  · exact False.elim (hij rfl)
  · exact sep_175_1_2
  · exact reverse_sep_175 _ _ sep_175_0_2
  · exact reverse_sep_175 _ _ sep_175_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_175 (i : Fin 3) :
    topPermutation (orbitRows_code_175 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_175 (i : Fin 3) :
    destinationOffset (orbitRows_code_175 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_176 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_176_0_1 :
    rowAction (orbitRows_code_176 0) (sectionMap (binaryVectorOfMask 8 176)) -
      rowAction (orbitRows_code_176 1) (sectionMap (binaryVectorOfMask 8 176)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_176_0_2 :
    rowAction (orbitRows_code_176 0) (sectionMap (binaryVectorOfMask 8 176)) -
      rowAction (orbitRows_code_176 2) (sectionMap (binaryVectorOfMask 8 176)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_176_1_2 :
    rowAction (orbitRows_code_176 1) (sectionMap (binaryVectorOfMask 8 176)) -
      rowAction (orbitRows_code_176 2) (sectionMap (binaryVectorOfMask 8 176)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_176 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_176 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_176 i) (sectionMap (binaryVectorOfMask 8 176)) -
      rowAction (orbitRows_code_176 j) (sectionMap (binaryVectorOfMask 8 176)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_176_0_1
  · exact sep_176_0_2
  · exact reverse_sep_176 _ _ sep_176_0_1
  · exact False.elim (hij rfl)
  · exact sep_176_1_2
  · exact reverse_sep_176 _ _ sep_176_0_2
  · exact reverse_sep_176 _ _ sep_176_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_176 (i : Fin 3) :
    topPermutation (orbitRows_code_176 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_176 (i : Fin 3) :
    destinationOffset (orbitRows_code_176 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_177 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_177_0_1 :
    rowAction (orbitRows_code_177 0) (sectionMap (binaryVectorOfMask 8 177)) -
      rowAction (orbitRows_code_177 1) (sectionMap (binaryVectorOfMask 8 177)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_177_0_2 :
    rowAction (orbitRows_code_177 0) (sectionMap (binaryVectorOfMask 8 177)) -
      rowAction (orbitRows_code_177 2) (sectionMap (binaryVectorOfMask 8 177)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_177_1_2 :
    rowAction (orbitRows_code_177 1) (sectionMap (binaryVectorOfMask 8 177)) -
      rowAction (orbitRows_code_177 2) (sectionMap (binaryVectorOfMask 8 177)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_177 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_177 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_177 i) (sectionMap (binaryVectorOfMask 8 177)) -
      rowAction (orbitRows_code_177 j) (sectionMap (binaryVectorOfMask 8 177)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_177_0_1
  · exact sep_177_0_2
  · exact reverse_sep_177 _ _ sep_177_0_1
  · exact False.elim (hij rfl)
  · exact sep_177_1_2
  · exact reverse_sep_177 _ _ sep_177_0_2
  · exact reverse_sep_177 _ _ sep_177_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_177 (i : Fin 3) :
    topPermutation (orbitRows_code_177 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_177 (i : Fin 3) :
    destinationOffset (orbitRows_code_177 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_178 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_178_0_1 :
    rowAction (orbitRows_code_178 0) (sectionMap (binaryVectorOfMask 8 178)) -
      rowAction (orbitRows_code_178 1) (sectionMap (binaryVectorOfMask 8 178)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_178_0_2 :
    rowAction (orbitRows_code_178 0) (sectionMap (binaryVectorOfMask 8 178)) -
      rowAction (orbitRows_code_178 2) (sectionMap (binaryVectorOfMask 8 178)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_178_1_2 :
    rowAction (orbitRows_code_178 1) (sectionMap (binaryVectorOfMask 8 178)) -
      rowAction (orbitRows_code_178 2) (sectionMap (binaryVectorOfMask 8 178)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_178 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_178 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_178 i) (sectionMap (binaryVectorOfMask 8 178)) -
      rowAction (orbitRows_code_178 j) (sectionMap (binaryVectorOfMask 8 178)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_178_0_1
  · exact sep_178_0_2
  · exact reverse_sep_178 _ _ sep_178_0_1
  · exact False.elim (hij rfl)
  · exact sep_178_1_2
  · exact reverse_sep_178 _ _ sep_178_0_2
  · exact reverse_sep_178 _ _ sep_178_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_178 (i : Fin 3) :
    topPermutation (orbitRows_code_178 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_178 (i : Fin 3) :
    destinationOffset (orbitRows_code_178 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_179 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_179_0_1 :
    rowAction (orbitRows_code_179 0) (sectionMap (binaryVectorOfMask 8 179)) -
      rowAction (orbitRows_code_179 1) (sectionMap (binaryVectorOfMask 8 179)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_179_0_2 :
    rowAction (orbitRows_code_179 0) (sectionMap (binaryVectorOfMask 8 179)) -
      rowAction (orbitRows_code_179 2) (sectionMap (binaryVectorOfMask 8 179)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_179_1_2 :
    rowAction (orbitRows_code_179 1) (sectionMap (binaryVectorOfMask 8 179)) -
      rowAction (orbitRows_code_179 2) (sectionMap (binaryVectorOfMask 8 179)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_179 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_179 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_179 i) (sectionMap (binaryVectorOfMask 8 179)) -
      rowAction (orbitRows_code_179 j) (sectionMap (binaryVectorOfMask 8 179)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_179_0_1
  · exact sep_179_0_2
  · exact reverse_sep_179 _ _ sep_179_0_1
  · exact False.elim (hij rfl)
  · exact sep_179_1_2
  · exact reverse_sep_179 _ _ sep_179_0_2
  · exact reverse_sep_179 _ _ sep_179_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_179 (i : Fin 3) :
    topPermutation (orbitRows_code_179 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_179 (i : Fin 3) :
    destinationOffset (orbitRows_code_179 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_180 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_180_0_1 :
    rowAction (orbitRows_code_180 0) (sectionMap (binaryVectorOfMask 8 180)) -
      rowAction (orbitRows_code_180 1) (sectionMap (binaryVectorOfMask 8 180)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_180_0_2 :
    rowAction (orbitRows_code_180 0) (sectionMap (binaryVectorOfMask 8 180)) -
      rowAction (orbitRows_code_180 2) (sectionMap (binaryVectorOfMask 8 180)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_180_1_2 :
    rowAction (orbitRows_code_180 1) (sectionMap (binaryVectorOfMask 8 180)) -
      rowAction (orbitRows_code_180 2) (sectionMap (binaryVectorOfMask 8 180)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_180 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_180 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_180 i) (sectionMap (binaryVectorOfMask 8 180)) -
      rowAction (orbitRows_code_180 j) (sectionMap (binaryVectorOfMask 8 180)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_180_0_1
  · exact sep_180_0_2
  · exact reverse_sep_180 _ _ sep_180_0_1
  · exact False.elim (hij rfl)
  · exact sep_180_1_2
  · exact reverse_sep_180 _ _ sep_180_0_2
  · exact reverse_sep_180 _ _ sep_180_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_180 (i : Fin 3) :
    topPermutation (orbitRows_code_180 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_180 (i : Fin 3) :
    destinationOffset (orbitRows_code_180 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_181 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_181_0_1 :
    rowAction (orbitRows_code_181 0) (sectionMap (binaryVectorOfMask 8 181)) -
      rowAction (orbitRows_code_181 1) (sectionMap (binaryVectorOfMask 8 181)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_181_0_2 :
    rowAction (orbitRows_code_181 0) (sectionMap (binaryVectorOfMask 8 181)) -
      rowAction (orbitRows_code_181 2) (sectionMap (binaryVectorOfMask 8 181)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_181_1_2 :
    rowAction (orbitRows_code_181 1) (sectionMap (binaryVectorOfMask 8 181)) -
      rowAction (orbitRows_code_181 2) (sectionMap (binaryVectorOfMask 8 181)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_181 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_181 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_181 i) (sectionMap (binaryVectorOfMask 8 181)) -
      rowAction (orbitRows_code_181 j) (sectionMap (binaryVectorOfMask 8 181)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_181_0_1
  · exact sep_181_0_2
  · exact reverse_sep_181 _ _ sep_181_0_1
  · exact False.elim (hij rfl)
  · exact sep_181_1_2
  · exact reverse_sep_181 _ _ sep_181_0_2
  · exact reverse_sep_181 _ _ sep_181_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_181 (i : Fin 3) :
    topPermutation (orbitRows_code_181 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_181 (i : Fin 3) :
    destinationOffset (orbitRows_code_181 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_182 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_182_0_1 :
    rowAction (orbitRows_code_182 0) (sectionMap (binaryVectorOfMask 8 182)) -
      rowAction (orbitRows_code_182 1) (sectionMap (binaryVectorOfMask 8 182)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_182_0_2 :
    rowAction (orbitRows_code_182 0) (sectionMap (binaryVectorOfMask 8 182)) -
      rowAction (orbitRows_code_182 2) (sectionMap (binaryVectorOfMask 8 182)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_182_1_2 :
    rowAction (orbitRows_code_182 1) (sectionMap (binaryVectorOfMask 8 182)) -
      rowAction (orbitRows_code_182 2) (sectionMap (binaryVectorOfMask 8 182)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_182 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_182 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_182 i) (sectionMap (binaryVectorOfMask 8 182)) -
      rowAction (orbitRows_code_182 j) (sectionMap (binaryVectorOfMask 8 182)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_182_0_1
  · exact sep_182_0_2
  · exact reverse_sep_182 _ _ sep_182_0_1
  · exact False.elim (hij rfl)
  · exact sep_182_1_2
  · exact reverse_sep_182 _ _ sep_182_0_2
  · exact reverse_sep_182 _ _ sep_182_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_182 (i : Fin 3) :
    topPermutation (orbitRows_code_182 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_182 (i : Fin 3) :
    destinationOffset (orbitRows_code_182 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_183 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_183_0_1 :
    rowAction (orbitRows_code_183 0) (sectionMap (binaryVectorOfMask 8 183)) -
      rowAction (orbitRows_code_183 1) (sectionMap (binaryVectorOfMask 8 183)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_183_0_2 :
    rowAction (orbitRows_code_183 0) (sectionMap (binaryVectorOfMask 8 183)) -
      rowAction (orbitRows_code_183 2) (sectionMap (binaryVectorOfMask 8 183)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_183_1_2 :
    rowAction (orbitRows_code_183 1) (sectionMap (binaryVectorOfMask 8 183)) -
      rowAction (orbitRows_code_183 2) (sectionMap (binaryVectorOfMask 8 183)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_183 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_183 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_183 i) (sectionMap (binaryVectorOfMask 8 183)) -
      rowAction (orbitRows_code_183 j) (sectionMap (binaryVectorOfMask 8 183)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_183_0_1
  · exact sep_183_0_2
  · exact reverse_sep_183 _ _ sep_183_0_1
  · exact False.elim (hij rfl)
  · exact sep_183_1_2
  · exact reverse_sep_183 _ _ sep_183_0_2
  · exact reverse_sep_183 _ _ sep_183_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_183 (i : Fin 3) :
    topPermutation (orbitRows_code_183 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_183 (i : Fin 3) :
    destinationOffset (orbitRows_code_183 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_184 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_184_0_1 :
    rowAction (orbitRows_code_184 0) (sectionMap (binaryVectorOfMask 8 184)) -
      rowAction (orbitRows_code_184 1) (sectionMap (binaryVectorOfMask 8 184)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_184_0_2 :
    rowAction (orbitRows_code_184 0) (sectionMap (binaryVectorOfMask 8 184)) -
      rowAction (orbitRows_code_184 2) (sectionMap (binaryVectorOfMask 8 184)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_184_1_2 :
    rowAction (orbitRows_code_184 1) (sectionMap (binaryVectorOfMask 8 184)) -
      rowAction (orbitRows_code_184 2) (sectionMap (binaryVectorOfMask 8 184)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_184 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_184 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_184 i) (sectionMap (binaryVectorOfMask 8 184)) -
      rowAction (orbitRows_code_184 j) (sectionMap (binaryVectorOfMask 8 184)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_184_0_1
  · exact sep_184_0_2
  · exact reverse_sep_184 _ _ sep_184_0_1
  · exact False.elim (hij rfl)
  · exact sep_184_1_2
  · exact reverse_sep_184 _ _ sep_184_0_2
  · exact reverse_sep_184 _ _ sep_184_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_184 (i : Fin 3) :
    topPermutation (orbitRows_code_184 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_184 (i : Fin 3) :
    destinationOffset (orbitRows_code_184 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_185 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_185_0_1 :
    rowAction (orbitRows_code_185 0) (sectionMap (binaryVectorOfMask 8 185)) -
      rowAction (orbitRows_code_185 1) (sectionMap (binaryVectorOfMask 8 185)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_185_0_2 :
    rowAction (orbitRows_code_185 0) (sectionMap (binaryVectorOfMask 8 185)) -
      rowAction (orbitRows_code_185 2) (sectionMap (binaryVectorOfMask 8 185)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_185_1_2 :
    rowAction (orbitRows_code_185 1) (sectionMap (binaryVectorOfMask 8 185)) -
      rowAction (orbitRows_code_185 2) (sectionMap (binaryVectorOfMask 8 185)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_185 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_185 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_185 i) (sectionMap (binaryVectorOfMask 8 185)) -
      rowAction (orbitRows_code_185 j) (sectionMap (binaryVectorOfMask 8 185)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_185_0_1
  · exact sep_185_0_2
  · exact reverse_sep_185 _ _ sep_185_0_1
  · exact False.elim (hij rfl)
  · exact sep_185_1_2
  · exact reverse_sep_185 _ _ sep_185_0_2
  · exact reverse_sep_185 _ _ sep_185_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_185 (i : Fin 3) :
    topPermutation (orbitRows_code_185 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_185 (i : Fin 3) :
    destinationOffset (orbitRows_code_185 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_186 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_186_0_1 :
    rowAction (orbitRows_code_186 0) (sectionMap (binaryVectorOfMask 8 186)) -
      rowAction (orbitRows_code_186 1) (sectionMap (binaryVectorOfMask 8 186)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_186_0_2 :
    rowAction (orbitRows_code_186 0) (sectionMap (binaryVectorOfMask 8 186)) -
      rowAction (orbitRows_code_186 2) (sectionMap (binaryVectorOfMask 8 186)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_186_1_2 :
    rowAction (orbitRows_code_186 1) (sectionMap (binaryVectorOfMask 8 186)) -
      rowAction (orbitRows_code_186 2) (sectionMap (binaryVectorOfMask 8 186)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_186 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_186 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_186 i) (sectionMap (binaryVectorOfMask 8 186)) -
      rowAction (orbitRows_code_186 j) (sectionMap (binaryVectorOfMask 8 186)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_186_0_1
  · exact sep_186_0_2
  · exact reverse_sep_186 _ _ sep_186_0_1
  · exact False.elim (hij rfl)
  · exact sep_186_1_2
  · exact reverse_sep_186 _ _ sep_186_0_2
  · exact reverse_sep_186 _ _ sep_186_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_186 (i : Fin 3) :
    topPermutation (orbitRows_code_186 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_186 (i : Fin 3) :
    destinationOffset (orbitRows_code_186 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_187 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_187_0_1 :
    rowAction (orbitRows_code_187 0) (sectionMap (binaryVectorOfMask 8 187)) -
      rowAction (orbitRows_code_187 1) (sectionMap (binaryVectorOfMask 8 187)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_187_0_2 :
    rowAction (orbitRows_code_187 0) (sectionMap (binaryVectorOfMask 8 187)) -
      rowAction (orbitRows_code_187 2) (sectionMap (binaryVectorOfMask 8 187)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_187_1_2 :
    rowAction (orbitRows_code_187 1) (sectionMap (binaryVectorOfMask 8 187)) -
      rowAction (orbitRows_code_187 2) (sectionMap (binaryVectorOfMask 8 187)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_187 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_187 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_187 i) (sectionMap (binaryVectorOfMask 8 187)) -
      rowAction (orbitRows_code_187 j) (sectionMap (binaryVectorOfMask 8 187)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_187_0_1
  · exact sep_187_0_2
  · exact reverse_sep_187 _ _ sep_187_0_1
  · exact False.elim (hij rfl)
  · exact sep_187_1_2
  · exact reverse_sep_187 _ _ sep_187_0_2
  · exact reverse_sep_187 _ _ sep_187_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_187 (i : Fin 3) :
    topPermutation (orbitRows_code_187 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_187 (i : Fin 3) :
    destinationOffset (orbitRows_code_187 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_188 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_188_0_1 :
    rowAction (orbitRows_code_188 0) (sectionMap (binaryVectorOfMask 8 188)) -
      rowAction (orbitRows_code_188 1) (sectionMap (binaryVectorOfMask 8 188)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_188_0_2 :
    rowAction (orbitRows_code_188 0) (sectionMap (binaryVectorOfMask 8 188)) -
      rowAction (orbitRows_code_188 2) (sectionMap (binaryVectorOfMask 8 188)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_188_1_2 :
    rowAction (orbitRows_code_188 1) (sectionMap (binaryVectorOfMask 8 188)) -
      rowAction (orbitRows_code_188 2) (sectionMap (binaryVectorOfMask 8 188)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_188 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_188 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_188 i) (sectionMap (binaryVectorOfMask 8 188)) -
      rowAction (orbitRows_code_188 j) (sectionMap (binaryVectorOfMask 8 188)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_188_0_1
  · exact sep_188_0_2
  · exact reverse_sep_188 _ _ sep_188_0_1
  · exact False.elim (hij rfl)
  · exact sep_188_1_2
  · exact reverse_sep_188 _ _ sep_188_0_2
  · exact reverse_sep_188 _ _ sep_188_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_188 (i : Fin 3) :
    topPermutation (orbitRows_code_188 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_188 (i : Fin 3) :
    destinationOffset (orbitRows_code_188 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_189 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_189_0_1 :
    rowAction (orbitRows_code_189 0) (sectionMap (binaryVectorOfMask 8 189)) -
      rowAction (orbitRows_code_189 1) (sectionMap (binaryVectorOfMask 8 189)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_189_0_2 :
    rowAction (orbitRows_code_189 0) (sectionMap (binaryVectorOfMask 8 189)) -
      rowAction (orbitRows_code_189 2) (sectionMap (binaryVectorOfMask 8 189)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_189_1_2 :
    rowAction (orbitRows_code_189 1) (sectionMap (binaryVectorOfMask 8 189)) -
      rowAction (orbitRows_code_189 2) (sectionMap (binaryVectorOfMask 8 189)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_189 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_189 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_189 i) (sectionMap (binaryVectorOfMask 8 189)) -
      rowAction (orbitRows_code_189 j) (sectionMap (binaryVectorOfMask 8 189)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_189_0_1
  · exact sep_189_0_2
  · exact reverse_sep_189 _ _ sep_189_0_1
  · exact False.elim (hij rfl)
  · exact sep_189_1_2
  · exact reverse_sep_189 _ _ sep_189_0_2
  · exact reverse_sep_189 _ _ sep_189_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_189 (i : Fin 3) :
    topPermutation (orbitRows_code_189 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_189 (i : Fin 3) :
    destinationOffset (orbitRows_code_189 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_190 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_190_0_1 :
    rowAction (orbitRows_code_190 0) (sectionMap (binaryVectorOfMask 8 190)) -
      rowAction (orbitRows_code_190 1) (sectionMap (binaryVectorOfMask 8 190)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_190_0_2 :
    rowAction (orbitRows_code_190 0) (sectionMap (binaryVectorOfMask 8 190)) -
      rowAction (orbitRows_code_190 2) (sectionMap (binaryVectorOfMask 8 190)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_190_1_2 :
    rowAction (orbitRows_code_190 1) (sectionMap (binaryVectorOfMask 8 190)) -
      rowAction (orbitRows_code_190 2) (sectionMap (binaryVectorOfMask 8 190)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_190 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_190 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_190 i) (sectionMap (binaryVectorOfMask 8 190)) -
      rowAction (orbitRows_code_190 j) (sectionMap (binaryVectorOfMask 8 190)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_190_0_1
  · exact sep_190_0_2
  · exact reverse_sep_190 _ _ sep_190_0_1
  · exact False.elim (hij rfl)
  · exact sep_190_1_2
  · exact reverse_sep_190 _ _ sep_190_0_2
  · exact reverse_sep_190 _ _ sep_190_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_190 (i : Fin 3) :
    topPermutation (orbitRows_code_190 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_190 (i : Fin 3) :
    destinationOffset (orbitRows_code_190 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_191 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_191_0_1 :
    rowAction (orbitRows_code_191 0) (sectionMap (binaryVectorOfMask 8 191)) -
      rowAction (orbitRows_code_191 1) (sectionMap (binaryVectorOfMask 8 191)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_191_0_2 :
    rowAction (orbitRows_code_191 0) (sectionMap (binaryVectorOfMask 8 191)) -
      rowAction (orbitRows_code_191 2) (sectionMap (binaryVectorOfMask 8 191)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_191_1_2 :
    rowAction (orbitRows_code_191 1) (sectionMap (binaryVectorOfMask 8 191)) -
      rowAction (orbitRows_code_191 2) (sectionMap (binaryVectorOfMask 8 191)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_191 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_191 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_191 i) (sectionMap (binaryVectorOfMask 8 191)) -
      rowAction (orbitRows_code_191 j) (sectionMap (binaryVectorOfMask 8 191)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_191_0_1
  · exact sep_191_0_2
  · exact reverse_sep_191 _ _ sep_191_0_1
  · exact False.elim (hij rfl)
  · exact sep_191_1_2
  · exact reverse_sep_191 _ _ sep_191_0_2
  · exact reverse_sep_191 _ _ sep_191_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_191 (i : Fin 3) :
    topPermutation (orbitRows_code_191 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_191 (i : Fin 3) :
    destinationOffset (orbitRows_code_191 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_192 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_192_0_1 :
    rowAction (orbitRows_code_192 0) (sectionMap (binaryVectorOfMask 8 192)) -
      rowAction (orbitRows_code_192 1) (sectionMap (binaryVectorOfMask 8 192)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_192_0_2 :
    rowAction (orbitRows_code_192 0) (sectionMap (binaryVectorOfMask 8 192)) -
      rowAction (orbitRows_code_192 2) (sectionMap (binaryVectorOfMask 8 192)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_192_1_2 :
    rowAction (orbitRows_code_192 1) (sectionMap (binaryVectorOfMask 8 192)) -
      rowAction (orbitRows_code_192 2) (sectionMap (binaryVectorOfMask 8 192)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_192 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_192 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_192 i) (sectionMap (binaryVectorOfMask 8 192)) -
      rowAction (orbitRows_code_192 j) (sectionMap (binaryVectorOfMask 8 192)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_192_0_1
  · exact sep_192_0_2
  · exact reverse_sep_192 _ _ sep_192_0_1
  · exact False.elim (hij rfl)
  · exact sep_192_1_2
  · exact reverse_sep_192 _ _ sep_192_0_2
  · exact reverse_sep_192 _ _ sep_192_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_192 (i : Fin 3) :
    topPermutation (orbitRows_code_192 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_192 (i : Fin 3) :
    destinationOffset (orbitRows_code_192 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_193 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_193_0_1 :
    rowAction (orbitRows_code_193 0) (sectionMap (binaryVectorOfMask 8 193)) -
      rowAction (orbitRows_code_193 1) (sectionMap (binaryVectorOfMask 8 193)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_193_0_2 :
    rowAction (orbitRows_code_193 0) (sectionMap (binaryVectorOfMask 8 193)) -
      rowAction (orbitRows_code_193 2) (sectionMap (binaryVectorOfMask 8 193)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_193_1_2 :
    rowAction (orbitRows_code_193 1) (sectionMap (binaryVectorOfMask 8 193)) -
      rowAction (orbitRows_code_193 2) (sectionMap (binaryVectorOfMask 8 193)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_193 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_193 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_193 i) (sectionMap (binaryVectorOfMask 8 193)) -
      rowAction (orbitRows_code_193 j) (sectionMap (binaryVectorOfMask 8 193)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_193_0_1
  · exact sep_193_0_2
  · exact reverse_sep_193 _ _ sep_193_0_1
  · exact False.elim (hij rfl)
  · exact sep_193_1_2
  · exact reverse_sep_193 _ _ sep_193_0_2
  · exact reverse_sep_193 _ _ sep_193_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_193 (i : Fin 3) :
    topPermutation (orbitRows_code_193 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_193 (i : Fin 3) :
    destinationOffset (orbitRows_code_193 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_194 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_194_0_1 :
    rowAction (orbitRows_code_194 0) (sectionMap (binaryVectorOfMask 8 194)) -
      rowAction (orbitRows_code_194 1) (sectionMap (binaryVectorOfMask 8 194)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_194_0_2 :
    rowAction (orbitRows_code_194 0) (sectionMap (binaryVectorOfMask 8 194)) -
      rowAction (orbitRows_code_194 2) (sectionMap (binaryVectorOfMask 8 194)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_194_1_2 :
    rowAction (orbitRows_code_194 1) (sectionMap (binaryVectorOfMask 8 194)) -
      rowAction (orbitRows_code_194 2) (sectionMap (binaryVectorOfMask 8 194)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_194 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_194 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_194 i) (sectionMap (binaryVectorOfMask 8 194)) -
      rowAction (orbitRows_code_194 j) (sectionMap (binaryVectorOfMask 8 194)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_194_0_1
  · exact sep_194_0_2
  · exact reverse_sep_194 _ _ sep_194_0_1
  · exact False.elim (hij rfl)
  · exact sep_194_1_2
  · exact reverse_sep_194 _ _ sep_194_0_2
  · exact reverse_sep_194 _ _ sep_194_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_194 (i : Fin 3) :
    topPermutation (orbitRows_code_194 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_194 (i : Fin 3) :
    destinationOffset (orbitRows_code_194 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_195 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_195_0_1 :
    rowAction (orbitRows_code_195 0) (sectionMap (binaryVectorOfMask 8 195)) -
      rowAction (orbitRows_code_195 1) (sectionMap (binaryVectorOfMask 8 195)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_195_0_2 :
    rowAction (orbitRows_code_195 0) (sectionMap (binaryVectorOfMask 8 195)) -
      rowAction (orbitRows_code_195 2) (sectionMap (binaryVectorOfMask 8 195)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_195_1_2 :
    rowAction (orbitRows_code_195 1) (sectionMap (binaryVectorOfMask 8 195)) -
      rowAction (orbitRows_code_195 2) (sectionMap (binaryVectorOfMask 8 195)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_195 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_195 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_195 i) (sectionMap (binaryVectorOfMask 8 195)) -
      rowAction (orbitRows_code_195 j) (sectionMap (binaryVectorOfMask 8 195)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_195_0_1
  · exact sep_195_0_2
  · exact reverse_sep_195 _ _ sep_195_0_1
  · exact False.elim (hij rfl)
  · exact sep_195_1_2
  · exact reverse_sep_195 _ _ sep_195_0_2
  · exact reverse_sep_195 _ _ sep_195_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_195 (i : Fin 3) :
    topPermutation (orbitRows_code_195 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_195 (i : Fin 3) :
    destinationOffset (orbitRows_code_195 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_196 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_196_0_1 :
    rowAction (orbitRows_code_196 0) (sectionMap (binaryVectorOfMask 8 196)) -
      rowAction (orbitRows_code_196 1) (sectionMap (binaryVectorOfMask 8 196)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_196_0_2 :
    rowAction (orbitRows_code_196 0) (sectionMap (binaryVectorOfMask 8 196)) -
      rowAction (orbitRows_code_196 2) (sectionMap (binaryVectorOfMask 8 196)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_196_1_2 :
    rowAction (orbitRows_code_196 1) (sectionMap (binaryVectorOfMask 8 196)) -
      rowAction (orbitRows_code_196 2) (sectionMap (binaryVectorOfMask 8 196)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_196 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_196 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_196 i) (sectionMap (binaryVectorOfMask 8 196)) -
      rowAction (orbitRows_code_196 j) (sectionMap (binaryVectorOfMask 8 196)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_196_0_1
  · exact sep_196_0_2
  · exact reverse_sep_196 _ _ sep_196_0_1
  · exact False.elim (hij rfl)
  · exact sep_196_1_2
  · exact reverse_sep_196 _ _ sep_196_0_2
  · exact reverse_sep_196 _ _ sep_196_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_196 (i : Fin 3) :
    topPermutation (orbitRows_code_196 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_196 (i : Fin 3) :
    destinationOffset (orbitRows_code_196 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_197 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_197_0_1 :
    rowAction (orbitRows_code_197 0) (sectionMap (binaryVectorOfMask 8 197)) -
      rowAction (orbitRows_code_197 1) (sectionMap (binaryVectorOfMask 8 197)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_197_0_2 :
    rowAction (orbitRows_code_197 0) (sectionMap (binaryVectorOfMask 8 197)) -
      rowAction (orbitRows_code_197 2) (sectionMap (binaryVectorOfMask 8 197)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_197_1_2 :
    rowAction (orbitRows_code_197 1) (sectionMap (binaryVectorOfMask 8 197)) -
      rowAction (orbitRows_code_197 2) (sectionMap (binaryVectorOfMask 8 197)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_197 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_197 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_197 i) (sectionMap (binaryVectorOfMask 8 197)) -
      rowAction (orbitRows_code_197 j) (sectionMap (binaryVectorOfMask 8 197)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_197_0_1
  · exact sep_197_0_2
  · exact reverse_sep_197 _ _ sep_197_0_1
  · exact False.elim (hij rfl)
  · exact sep_197_1_2
  · exact reverse_sep_197 _ _ sep_197_0_2
  · exact reverse_sep_197 _ _ sep_197_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_197 (i : Fin 3) :
    topPermutation (orbitRows_code_197 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_197 (i : Fin 3) :
    destinationOffset (orbitRows_code_197 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_198 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_198_0_1 :
    rowAction (orbitRows_code_198 0) (sectionMap (binaryVectorOfMask 8 198)) -
      rowAction (orbitRows_code_198 1) (sectionMap (binaryVectorOfMask 8 198)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_198_0_2 :
    rowAction (orbitRows_code_198 0) (sectionMap (binaryVectorOfMask 8 198)) -
      rowAction (orbitRows_code_198 2) (sectionMap (binaryVectorOfMask 8 198)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_198_1_2 :
    rowAction (orbitRows_code_198 1) (sectionMap (binaryVectorOfMask 8 198)) -
      rowAction (orbitRows_code_198 2) (sectionMap (binaryVectorOfMask 8 198)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_198 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_198 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_198 i) (sectionMap (binaryVectorOfMask 8 198)) -
      rowAction (orbitRows_code_198 j) (sectionMap (binaryVectorOfMask 8 198)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_198_0_1
  · exact sep_198_0_2
  · exact reverse_sep_198 _ _ sep_198_0_1
  · exact False.elim (hij rfl)
  · exact sep_198_1_2
  · exact reverse_sep_198 _ _ sep_198_0_2
  · exact reverse_sep_198 _ _ sep_198_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_198 (i : Fin 3) :
    topPermutation (orbitRows_code_198 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_198 (i : Fin 3) :
    destinationOffset (orbitRows_code_198 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_199 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_199_0_1 :
    rowAction (orbitRows_code_199 0) (sectionMap (binaryVectorOfMask 8 199)) -
      rowAction (orbitRows_code_199 1) (sectionMap (binaryVectorOfMask 8 199)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_199_0_2 :
    rowAction (orbitRows_code_199 0) (sectionMap (binaryVectorOfMask 8 199)) -
      rowAction (orbitRows_code_199 2) (sectionMap (binaryVectorOfMask 8 199)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_199_1_2 :
    rowAction (orbitRows_code_199 1) (sectionMap (binaryVectorOfMask 8 199)) -
      rowAction (orbitRows_code_199 2) (sectionMap (binaryVectorOfMask 8 199)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_199 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_199 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_199 i) (sectionMap (binaryVectorOfMask 8 199)) -
      rowAction (orbitRows_code_199 j) (sectionMap (binaryVectorOfMask 8 199)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_199_0_1
  · exact sep_199_0_2
  · exact reverse_sep_199 _ _ sep_199_0_1
  · exact False.elim (hij rfl)
  · exact sep_199_1_2
  · exact reverse_sep_199 _ _ sep_199_0_2
  · exact reverse_sep_199 _ _ sep_199_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_199 (i : Fin 3) :
    topPermutation (orbitRows_code_199 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_199 (i : Fin 3) :
    destinationOffset (orbitRows_code_199 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_200 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_200_0_1 :
    rowAction (orbitRows_code_200 0) (sectionMap (binaryVectorOfMask 8 200)) -
      rowAction (orbitRows_code_200 1) (sectionMap (binaryVectorOfMask 8 200)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_200_0_2 :
    rowAction (orbitRows_code_200 0) (sectionMap (binaryVectorOfMask 8 200)) -
      rowAction (orbitRows_code_200 2) (sectionMap (binaryVectorOfMask 8 200)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_200_1_2 :
    rowAction (orbitRows_code_200 1) (sectionMap (binaryVectorOfMask 8 200)) -
      rowAction (orbitRows_code_200 2) (sectionMap (binaryVectorOfMask 8 200)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_200 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_200 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_200 i) (sectionMap (binaryVectorOfMask 8 200)) -
      rowAction (orbitRows_code_200 j) (sectionMap (binaryVectorOfMask 8 200)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_200_0_1
  · exact sep_200_0_2
  · exact reverse_sep_200 _ _ sep_200_0_1
  · exact False.elim (hij rfl)
  · exact sep_200_1_2
  · exact reverse_sep_200 _ _ sep_200_0_2
  · exact reverse_sep_200 _ _ sep_200_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_200 (i : Fin 3) :
    topPermutation (orbitRows_code_200 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_200 (i : Fin 3) :
    destinationOffset (orbitRows_code_200 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_201 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_201_0_1 :
    rowAction (orbitRows_code_201 0) (sectionMap (binaryVectorOfMask 8 201)) -
      rowAction (orbitRows_code_201 1) (sectionMap (binaryVectorOfMask 8 201)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_201_0_2 :
    rowAction (orbitRows_code_201 0) (sectionMap (binaryVectorOfMask 8 201)) -
      rowAction (orbitRows_code_201 2) (sectionMap (binaryVectorOfMask 8 201)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_201_1_2 :
    rowAction (orbitRows_code_201 1) (sectionMap (binaryVectorOfMask 8 201)) -
      rowAction (orbitRows_code_201 2) (sectionMap (binaryVectorOfMask 8 201)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_201 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_201 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_201 i) (sectionMap (binaryVectorOfMask 8 201)) -
      rowAction (orbitRows_code_201 j) (sectionMap (binaryVectorOfMask 8 201)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_201_0_1
  · exact sep_201_0_2
  · exact reverse_sep_201 _ _ sep_201_0_1
  · exact False.elim (hij rfl)
  · exact sep_201_1_2
  · exact reverse_sep_201 _ _ sep_201_0_2
  · exact reverse_sep_201 _ _ sep_201_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_201 (i : Fin 3) :
    topPermutation (orbitRows_code_201 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_201 (i : Fin 3) :
    destinationOffset (orbitRows_code_201 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_202 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_202_0_1 :
    rowAction (orbitRows_code_202 0) (sectionMap (binaryVectorOfMask 8 202)) -
      rowAction (orbitRows_code_202 1) (sectionMap (binaryVectorOfMask 8 202)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_202_0_2 :
    rowAction (orbitRows_code_202 0) (sectionMap (binaryVectorOfMask 8 202)) -
      rowAction (orbitRows_code_202 2) (sectionMap (binaryVectorOfMask 8 202)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_202_1_2 :
    rowAction (orbitRows_code_202 1) (sectionMap (binaryVectorOfMask 8 202)) -
      rowAction (orbitRows_code_202 2) (sectionMap (binaryVectorOfMask 8 202)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_202 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_202 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_202 i) (sectionMap (binaryVectorOfMask 8 202)) -
      rowAction (orbitRows_code_202 j) (sectionMap (binaryVectorOfMask 8 202)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_202_0_1
  · exact sep_202_0_2
  · exact reverse_sep_202 _ _ sep_202_0_1
  · exact False.elim (hij rfl)
  · exact sep_202_1_2
  · exact reverse_sep_202 _ _ sep_202_0_2
  · exact reverse_sep_202 _ _ sep_202_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_202 (i : Fin 3) :
    topPermutation (orbitRows_code_202 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_202 (i : Fin 3) :
    destinationOffset (orbitRows_code_202 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_203 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_203_0_1 :
    rowAction (orbitRows_code_203 0) (sectionMap (binaryVectorOfMask 8 203)) -
      rowAction (orbitRows_code_203 1) (sectionMap (binaryVectorOfMask 8 203)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_203_0_2 :
    rowAction (orbitRows_code_203 0) (sectionMap (binaryVectorOfMask 8 203)) -
      rowAction (orbitRows_code_203 2) (sectionMap (binaryVectorOfMask 8 203)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_203_1_2 :
    rowAction (orbitRows_code_203 1) (sectionMap (binaryVectorOfMask 8 203)) -
      rowAction (orbitRows_code_203 2) (sectionMap (binaryVectorOfMask 8 203)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_203 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_203 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_203 i) (sectionMap (binaryVectorOfMask 8 203)) -
      rowAction (orbitRows_code_203 j) (sectionMap (binaryVectorOfMask 8 203)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_203_0_1
  · exact sep_203_0_2
  · exact reverse_sep_203 _ _ sep_203_0_1
  · exact False.elim (hij rfl)
  · exact sep_203_1_2
  · exact reverse_sep_203 _ _ sep_203_0_2
  · exact reverse_sep_203 _ _ sep_203_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_203 (i : Fin 3) :
    topPermutation (orbitRows_code_203 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_203 (i : Fin 3) :
    destinationOffset (orbitRows_code_203 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_204 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_204_0_1 :
    rowAction (orbitRows_code_204 0) (sectionMap (binaryVectorOfMask 8 204)) -
      rowAction (orbitRows_code_204 1) (sectionMap (binaryVectorOfMask 8 204)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_204_0_2 :
    rowAction (orbitRows_code_204 0) (sectionMap (binaryVectorOfMask 8 204)) -
      rowAction (orbitRows_code_204 2) (sectionMap (binaryVectorOfMask 8 204)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_204_1_2 :
    rowAction (orbitRows_code_204 1) (sectionMap (binaryVectorOfMask 8 204)) -
      rowAction (orbitRows_code_204 2) (sectionMap (binaryVectorOfMask 8 204)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_204 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_204 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_204 i) (sectionMap (binaryVectorOfMask 8 204)) -
      rowAction (orbitRows_code_204 j) (sectionMap (binaryVectorOfMask 8 204)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_204_0_1
  · exact sep_204_0_2
  · exact reverse_sep_204 _ _ sep_204_0_1
  · exact False.elim (hij rfl)
  · exact sep_204_1_2
  · exact reverse_sep_204 _ _ sep_204_0_2
  · exact reverse_sep_204 _ _ sep_204_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_204 (i : Fin 3) :
    topPermutation (orbitRows_code_204 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_204 (i : Fin 3) :
    destinationOffset (orbitRows_code_204 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_205 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_205_0_1 :
    rowAction (orbitRows_code_205 0) (sectionMap (binaryVectorOfMask 8 205)) -
      rowAction (orbitRows_code_205 1) (sectionMap (binaryVectorOfMask 8 205)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_205_0_2 :
    rowAction (orbitRows_code_205 0) (sectionMap (binaryVectorOfMask 8 205)) -
      rowAction (orbitRows_code_205 2) (sectionMap (binaryVectorOfMask 8 205)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_205_1_2 :
    rowAction (orbitRows_code_205 1) (sectionMap (binaryVectorOfMask 8 205)) -
      rowAction (orbitRows_code_205 2) (sectionMap (binaryVectorOfMask 8 205)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_205 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_205 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_205 i) (sectionMap (binaryVectorOfMask 8 205)) -
      rowAction (orbitRows_code_205 j) (sectionMap (binaryVectorOfMask 8 205)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_205_0_1
  · exact sep_205_0_2
  · exact reverse_sep_205 _ _ sep_205_0_1
  · exact False.elim (hij rfl)
  · exact sep_205_1_2
  · exact reverse_sep_205 _ _ sep_205_0_2
  · exact reverse_sep_205 _ _ sep_205_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_205 (i : Fin 3) :
    topPermutation (orbitRows_code_205 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_205 (i : Fin 3) :
    destinationOffset (orbitRows_code_205 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_206 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_206_0_1 :
    rowAction (orbitRows_code_206 0) (sectionMap (binaryVectorOfMask 8 206)) -
      rowAction (orbitRows_code_206 1) (sectionMap (binaryVectorOfMask 8 206)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_206_0_2 :
    rowAction (orbitRows_code_206 0) (sectionMap (binaryVectorOfMask 8 206)) -
      rowAction (orbitRows_code_206 2) (sectionMap (binaryVectorOfMask 8 206)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_206_1_2 :
    rowAction (orbitRows_code_206 1) (sectionMap (binaryVectorOfMask 8 206)) -
      rowAction (orbitRows_code_206 2) (sectionMap (binaryVectorOfMask 8 206)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_206 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_206 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_206 i) (sectionMap (binaryVectorOfMask 8 206)) -
      rowAction (orbitRows_code_206 j) (sectionMap (binaryVectorOfMask 8 206)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_206_0_1
  · exact sep_206_0_2
  · exact reverse_sep_206 _ _ sep_206_0_1
  · exact False.elim (hij rfl)
  · exact sep_206_1_2
  · exact reverse_sep_206 _ _ sep_206_0_2
  · exact reverse_sep_206 _ _ sep_206_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_206 (i : Fin 3) :
    topPermutation (orbitRows_code_206 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_206 (i : Fin 3) :
    destinationOffset (orbitRows_code_206 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_207 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_207_0_1 :
    rowAction (orbitRows_code_207 0) (sectionMap (binaryVectorOfMask 8 207)) -
      rowAction (orbitRows_code_207 1) (sectionMap (binaryVectorOfMask 8 207)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_207_0_2 :
    rowAction (orbitRows_code_207 0) (sectionMap (binaryVectorOfMask 8 207)) -
      rowAction (orbitRows_code_207 2) (sectionMap (binaryVectorOfMask 8 207)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_207_1_2 :
    rowAction (orbitRows_code_207 1) (sectionMap (binaryVectorOfMask 8 207)) -
      rowAction (orbitRows_code_207 2) (sectionMap (binaryVectorOfMask 8 207)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_207 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_207 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_207 i) (sectionMap (binaryVectorOfMask 8 207)) -
      rowAction (orbitRows_code_207 j) (sectionMap (binaryVectorOfMask 8 207)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_207_0_1
  · exact sep_207_0_2
  · exact reverse_sep_207 _ _ sep_207_0_1
  · exact False.elim (hij rfl)
  · exact sep_207_1_2
  · exact reverse_sep_207 _ _ sep_207_0_2
  · exact reverse_sep_207 _ _ sep_207_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_207 (i : Fin 3) :
    topPermutation (orbitRows_code_207 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_207 (i : Fin 3) :
    destinationOffset (orbitRows_code_207 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_208 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_208_0_1 :
    rowAction (orbitRows_code_208 0) (sectionMap (binaryVectorOfMask 8 208)) -
      rowAction (orbitRows_code_208 1) (sectionMap (binaryVectorOfMask 8 208)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_208_0_2 :
    rowAction (orbitRows_code_208 0) (sectionMap (binaryVectorOfMask 8 208)) -
      rowAction (orbitRows_code_208 2) (sectionMap (binaryVectorOfMask 8 208)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_208_1_2 :
    rowAction (orbitRows_code_208 1) (sectionMap (binaryVectorOfMask 8 208)) -
      rowAction (orbitRows_code_208 2) (sectionMap (binaryVectorOfMask 8 208)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_208 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_208 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_208 i) (sectionMap (binaryVectorOfMask 8 208)) -
      rowAction (orbitRows_code_208 j) (sectionMap (binaryVectorOfMask 8 208)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_208_0_1
  · exact sep_208_0_2
  · exact reverse_sep_208 _ _ sep_208_0_1
  · exact False.elim (hij rfl)
  · exact sep_208_1_2
  · exact reverse_sep_208 _ _ sep_208_0_2
  · exact reverse_sep_208 _ _ sep_208_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_208 (i : Fin 3) :
    topPermutation (orbitRows_code_208 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_208 (i : Fin 3) :
    destinationOffset (orbitRows_code_208 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_209 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_209_0_1 :
    rowAction (orbitRows_code_209 0) (sectionMap (binaryVectorOfMask 8 209)) -
      rowAction (orbitRows_code_209 1) (sectionMap (binaryVectorOfMask 8 209)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_209_0_2 :
    rowAction (orbitRows_code_209 0) (sectionMap (binaryVectorOfMask 8 209)) -
      rowAction (orbitRows_code_209 2) (sectionMap (binaryVectorOfMask 8 209)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_209_1_2 :
    rowAction (orbitRows_code_209 1) (sectionMap (binaryVectorOfMask 8 209)) -
      rowAction (orbitRows_code_209 2) (sectionMap (binaryVectorOfMask 8 209)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_209 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_209 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_209 i) (sectionMap (binaryVectorOfMask 8 209)) -
      rowAction (orbitRows_code_209 j) (sectionMap (binaryVectorOfMask 8 209)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_209_0_1
  · exact sep_209_0_2
  · exact reverse_sep_209 _ _ sep_209_0_1
  · exact False.elim (hij rfl)
  · exact sep_209_1_2
  · exact reverse_sep_209 _ _ sep_209_0_2
  · exact reverse_sep_209 _ _ sep_209_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_209 (i : Fin 3) :
    topPermutation (orbitRows_code_209 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_209 (i : Fin 3) :
    destinationOffset (orbitRows_code_209 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_210 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_210_0_1 :
    rowAction (orbitRows_code_210 0) (sectionMap (binaryVectorOfMask 8 210)) -
      rowAction (orbitRows_code_210 1) (sectionMap (binaryVectorOfMask 8 210)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_210_0_2 :
    rowAction (orbitRows_code_210 0) (sectionMap (binaryVectorOfMask 8 210)) -
      rowAction (orbitRows_code_210 2) (sectionMap (binaryVectorOfMask 8 210)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_210_1_2 :
    rowAction (orbitRows_code_210 1) (sectionMap (binaryVectorOfMask 8 210)) -
      rowAction (orbitRows_code_210 2) (sectionMap (binaryVectorOfMask 8 210)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_210 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_210 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_210 i) (sectionMap (binaryVectorOfMask 8 210)) -
      rowAction (orbitRows_code_210 j) (sectionMap (binaryVectorOfMask 8 210)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_210_0_1
  · exact sep_210_0_2
  · exact reverse_sep_210 _ _ sep_210_0_1
  · exact False.elim (hij rfl)
  · exact sep_210_1_2
  · exact reverse_sep_210 _ _ sep_210_0_2
  · exact reverse_sep_210 _ _ sep_210_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_210 (i : Fin 3) :
    topPermutation (orbitRows_code_210 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_210 (i : Fin 3) :
    destinationOffset (orbitRows_code_210 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_211 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_211_0_1 :
    rowAction (orbitRows_code_211 0) (sectionMap (binaryVectorOfMask 8 211)) -
      rowAction (orbitRows_code_211 1) (sectionMap (binaryVectorOfMask 8 211)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_211_0_2 :
    rowAction (orbitRows_code_211 0) (sectionMap (binaryVectorOfMask 8 211)) -
      rowAction (orbitRows_code_211 2) (sectionMap (binaryVectorOfMask 8 211)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_211_1_2 :
    rowAction (orbitRows_code_211 1) (sectionMap (binaryVectorOfMask 8 211)) -
      rowAction (orbitRows_code_211 2) (sectionMap (binaryVectorOfMask 8 211)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_211 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_211 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_211 i) (sectionMap (binaryVectorOfMask 8 211)) -
      rowAction (orbitRows_code_211 j) (sectionMap (binaryVectorOfMask 8 211)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_211_0_1
  · exact sep_211_0_2
  · exact reverse_sep_211 _ _ sep_211_0_1
  · exact False.elim (hij rfl)
  · exact sep_211_1_2
  · exact reverse_sep_211 _ _ sep_211_0_2
  · exact reverse_sep_211 _ _ sep_211_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_211 (i : Fin 3) :
    topPermutation (orbitRows_code_211 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_211 (i : Fin 3) :
    destinationOffset (orbitRows_code_211 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_212 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_212_0_1 :
    rowAction (orbitRows_code_212 0) (sectionMap (binaryVectorOfMask 8 212)) -
      rowAction (orbitRows_code_212 1) (sectionMap (binaryVectorOfMask 8 212)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_212_0_2 :
    rowAction (orbitRows_code_212 0) (sectionMap (binaryVectorOfMask 8 212)) -
      rowAction (orbitRows_code_212 2) (sectionMap (binaryVectorOfMask 8 212)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_212_1_2 :
    rowAction (orbitRows_code_212 1) (sectionMap (binaryVectorOfMask 8 212)) -
      rowAction (orbitRows_code_212 2) (sectionMap (binaryVectorOfMask 8 212)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_212 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_212 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_212 i) (sectionMap (binaryVectorOfMask 8 212)) -
      rowAction (orbitRows_code_212 j) (sectionMap (binaryVectorOfMask 8 212)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_212_0_1
  · exact sep_212_0_2
  · exact reverse_sep_212 _ _ sep_212_0_1
  · exact False.elim (hij rfl)
  · exact sep_212_1_2
  · exact reverse_sep_212 _ _ sep_212_0_2
  · exact reverse_sep_212 _ _ sep_212_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_212 (i : Fin 3) :
    topPermutation (orbitRows_code_212 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_212 (i : Fin 3) :
    destinationOffset (orbitRows_code_212 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_213 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_213_0_1 :
    rowAction (orbitRows_code_213 0) (sectionMap (binaryVectorOfMask 8 213)) -
      rowAction (orbitRows_code_213 1) (sectionMap (binaryVectorOfMask 8 213)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_213_0_2 :
    rowAction (orbitRows_code_213 0) (sectionMap (binaryVectorOfMask 8 213)) -
      rowAction (orbitRows_code_213 2) (sectionMap (binaryVectorOfMask 8 213)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_213_1_2 :
    rowAction (orbitRows_code_213 1) (sectionMap (binaryVectorOfMask 8 213)) -
      rowAction (orbitRows_code_213 2) (sectionMap (binaryVectorOfMask 8 213)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_213 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_213 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_213 i) (sectionMap (binaryVectorOfMask 8 213)) -
      rowAction (orbitRows_code_213 j) (sectionMap (binaryVectorOfMask 8 213)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_213_0_1
  · exact sep_213_0_2
  · exact reverse_sep_213 _ _ sep_213_0_1
  · exact False.elim (hij rfl)
  · exact sep_213_1_2
  · exact reverse_sep_213 _ _ sep_213_0_2
  · exact reverse_sep_213 _ _ sep_213_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_213 (i : Fin 3) :
    topPermutation (orbitRows_code_213 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_213 (i : Fin 3) :
    destinationOffset (orbitRows_code_213 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_214 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_214_0_1 :
    rowAction (orbitRows_code_214 0) (sectionMap (binaryVectorOfMask 8 214)) -
      rowAction (orbitRows_code_214 1) (sectionMap (binaryVectorOfMask 8 214)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_214_0_2 :
    rowAction (orbitRows_code_214 0) (sectionMap (binaryVectorOfMask 8 214)) -
      rowAction (orbitRows_code_214 2) (sectionMap (binaryVectorOfMask 8 214)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_214_1_2 :
    rowAction (orbitRows_code_214 1) (sectionMap (binaryVectorOfMask 8 214)) -
      rowAction (orbitRows_code_214 2) (sectionMap (binaryVectorOfMask 8 214)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_214 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_214 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_214 i) (sectionMap (binaryVectorOfMask 8 214)) -
      rowAction (orbitRows_code_214 j) (sectionMap (binaryVectorOfMask 8 214)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_214_0_1
  · exact sep_214_0_2
  · exact reverse_sep_214 _ _ sep_214_0_1
  · exact False.elim (hij rfl)
  · exact sep_214_1_2
  · exact reverse_sep_214 _ _ sep_214_0_2
  · exact reverse_sep_214 _ _ sep_214_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_214 (i : Fin 3) :
    topPermutation (orbitRows_code_214 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_214 (i : Fin 3) :
    destinationOffset (orbitRows_code_214 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_215 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_215_0_1 :
    rowAction (orbitRows_code_215 0) (sectionMap (binaryVectorOfMask 8 215)) -
      rowAction (orbitRows_code_215 1) (sectionMap (binaryVectorOfMask 8 215)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_215_0_2 :
    rowAction (orbitRows_code_215 0) (sectionMap (binaryVectorOfMask 8 215)) -
      rowAction (orbitRows_code_215 2) (sectionMap (binaryVectorOfMask 8 215)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_215_1_2 :
    rowAction (orbitRows_code_215 1) (sectionMap (binaryVectorOfMask 8 215)) -
      rowAction (orbitRows_code_215 2) (sectionMap (binaryVectorOfMask 8 215)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_215 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_215 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_215 i) (sectionMap (binaryVectorOfMask 8 215)) -
      rowAction (orbitRows_code_215 j) (sectionMap (binaryVectorOfMask 8 215)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_215_0_1
  · exact sep_215_0_2
  · exact reverse_sep_215 _ _ sep_215_0_1
  · exact False.elim (hij rfl)
  · exact sep_215_1_2
  · exact reverse_sep_215 _ _ sep_215_0_2
  · exact reverse_sep_215 _ _ sep_215_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_215 (i : Fin 3) :
    topPermutation (orbitRows_code_215 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_215 (i : Fin 3) :
    destinationOffset (orbitRows_code_215 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_216 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_216_0_1 :
    rowAction (orbitRows_code_216 0) (sectionMap (binaryVectorOfMask 8 216)) -
      rowAction (orbitRows_code_216 1) (sectionMap (binaryVectorOfMask 8 216)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_216_0_2 :
    rowAction (orbitRows_code_216 0) (sectionMap (binaryVectorOfMask 8 216)) -
      rowAction (orbitRows_code_216 2) (sectionMap (binaryVectorOfMask 8 216)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_216_1_2 :
    rowAction (orbitRows_code_216 1) (sectionMap (binaryVectorOfMask 8 216)) -
      rowAction (orbitRows_code_216 2) (sectionMap (binaryVectorOfMask 8 216)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_216 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_216 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_216 i) (sectionMap (binaryVectorOfMask 8 216)) -
      rowAction (orbitRows_code_216 j) (sectionMap (binaryVectorOfMask 8 216)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_216_0_1
  · exact sep_216_0_2
  · exact reverse_sep_216 _ _ sep_216_0_1
  · exact False.elim (hij rfl)
  · exact sep_216_1_2
  · exact reverse_sep_216 _ _ sep_216_0_2
  · exact reverse_sep_216 _ _ sep_216_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_216 (i : Fin 3) :
    topPermutation (orbitRows_code_216 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_216 (i : Fin 3) :
    destinationOffset (orbitRows_code_216 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_217 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_217_0_1 :
    rowAction (orbitRows_code_217 0) (sectionMap (binaryVectorOfMask 8 217)) -
      rowAction (orbitRows_code_217 1) (sectionMap (binaryVectorOfMask 8 217)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_217_0_2 :
    rowAction (orbitRows_code_217 0) (sectionMap (binaryVectorOfMask 8 217)) -
      rowAction (orbitRows_code_217 2) (sectionMap (binaryVectorOfMask 8 217)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_217_1_2 :
    rowAction (orbitRows_code_217 1) (sectionMap (binaryVectorOfMask 8 217)) -
      rowAction (orbitRows_code_217 2) (sectionMap (binaryVectorOfMask 8 217)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_217 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_217 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_217 i) (sectionMap (binaryVectorOfMask 8 217)) -
      rowAction (orbitRows_code_217 j) (sectionMap (binaryVectorOfMask 8 217)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_217_0_1
  · exact sep_217_0_2
  · exact reverse_sep_217 _ _ sep_217_0_1
  · exact False.elim (hij rfl)
  · exact sep_217_1_2
  · exact reverse_sep_217 _ _ sep_217_0_2
  · exact reverse_sep_217 _ _ sep_217_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_217 (i : Fin 3) :
    topPermutation (orbitRows_code_217 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_217 (i : Fin 3) :
    destinationOffset (orbitRows_code_217 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_218 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_218_0_1 :
    rowAction (orbitRows_code_218 0) (sectionMap (binaryVectorOfMask 8 218)) -
      rowAction (orbitRows_code_218 1) (sectionMap (binaryVectorOfMask 8 218)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_218_0_2 :
    rowAction (orbitRows_code_218 0) (sectionMap (binaryVectorOfMask 8 218)) -
      rowAction (orbitRows_code_218 2) (sectionMap (binaryVectorOfMask 8 218)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_218_1_2 :
    rowAction (orbitRows_code_218 1) (sectionMap (binaryVectorOfMask 8 218)) -
      rowAction (orbitRows_code_218 2) (sectionMap (binaryVectorOfMask 8 218)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_218 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_218 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_218 i) (sectionMap (binaryVectorOfMask 8 218)) -
      rowAction (orbitRows_code_218 j) (sectionMap (binaryVectorOfMask 8 218)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_218_0_1
  · exact sep_218_0_2
  · exact reverse_sep_218 _ _ sep_218_0_1
  · exact False.elim (hij rfl)
  · exact sep_218_1_2
  · exact reverse_sep_218 _ _ sep_218_0_2
  · exact reverse_sep_218 _ _ sep_218_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_218 (i : Fin 3) :
    topPermutation (orbitRows_code_218 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_218 (i : Fin 3) :
    destinationOffset (orbitRows_code_218 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_219 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_219_0_1 :
    rowAction (orbitRows_code_219 0) (sectionMap (binaryVectorOfMask 8 219)) -
      rowAction (orbitRows_code_219 1) (sectionMap (binaryVectorOfMask 8 219)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_219_0_2 :
    rowAction (orbitRows_code_219 0) (sectionMap (binaryVectorOfMask 8 219)) -
      rowAction (orbitRows_code_219 2) (sectionMap (binaryVectorOfMask 8 219)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_219_1_2 :
    rowAction (orbitRows_code_219 1) (sectionMap (binaryVectorOfMask 8 219)) -
      rowAction (orbitRows_code_219 2) (sectionMap (binaryVectorOfMask 8 219)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_219 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_219 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_219 i) (sectionMap (binaryVectorOfMask 8 219)) -
      rowAction (orbitRows_code_219 j) (sectionMap (binaryVectorOfMask 8 219)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_219_0_1
  · exact sep_219_0_2
  · exact reverse_sep_219 _ _ sep_219_0_1
  · exact False.elim (hij rfl)
  · exact sep_219_1_2
  · exact reverse_sep_219 _ _ sep_219_0_2
  · exact reverse_sep_219 _ _ sep_219_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_219 (i : Fin 3) :
    topPermutation (orbitRows_code_219 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_219 (i : Fin 3) :
    destinationOffset (orbitRows_code_219 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_220 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_220_0_1 :
    rowAction (orbitRows_code_220 0) (sectionMap (binaryVectorOfMask 8 220)) -
      rowAction (orbitRows_code_220 1) (sectionMap (binaryVectorOfMask 8 220)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_220_0_2 :
    rowAction (orbitRows_code_220 0) (sectionMap (binaryVectorOfMask 8 220)) -
      rowAction (orbitRows_code_220 2) (sectionMap (binaryVectorOfMask 8 220)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_220_1_2 :
    rowAction (orbitRows_code_220 1) (sectionMap (binaryVectorOfMask 8 220)) -
      rowAction (orbitRows_code_220 2) (sectionMap (binaryVectorOfMask 8 220)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_220 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_220 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_220 i) (sectionMap (binaryVectorOfMask 8 220)) -
      rowAction (orbitRows_code_220 j) (sectionMap (binaryVectorOfMask 8 220)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_220_0_1
  · exact sep_220_0_2
  · exact reverse_sep_220 _ _ sep_220_0_1
  · exact False.elim (hij rfl)
  · exact sep_220_1_2
  · exact reverse_sep_220 _ _ sep_220_0_2
  · exact reverse_sep_220 _ _ sep_220_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_220 (i : Fin 3) :
    topPermutation (orbitRows_code_220 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_220 (i : Fin 3) :
    destinationOffset (orbitRows_code_220 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_221 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_221_0_1 :
    rowAction (orbitRows_code_221 0) (sectionMap (binaryVectorOfMask 8 221)) -
      rowAction (orbitRows_code_221 1) (sectionMap (binaryVectorOfMask 8 221)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_221_0_2 :
    rowAction (orbitRows_code_221 0) (sectionMap (binaryVectorOfMask 8 221)) -
      rowAction (orbitRows_code_221 2) (sectionMap (binaryVectorOfMask 8 221)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_221_1_2 :
    rowAction (orbitRows_code_221 1) (sectionMap (binaryVectorOfMask 8 221)) -
      rowAction (orbitRows_code_221 2) (sectionMap (binaryVectorOfMask 8 221)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_221 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_221 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_221 i) (sectionMap (binaryVectorOfMask 8 221)) -
      rowAction (orbitRows_code_221 j) (sectionMap (binaryVectorOfMask 8 221)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_221_0_1
  · exact sep_221_0_2
  · exact reverse_sep_221 _ _ sep_221_0_1
  · exact False.elim (hij rfl)
  · exact sep_221_1_2
  · exact reverse_sep_221 _ _ sep_221_0_2
  · exact reverse_sep_221 _ _ sep_221_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_221 (i : Fin 3) :
    topPermutation (orbitRows_code_221 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_221 (i : Fin 3) :
    destinationOffset (orbitRows_code_221 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_222 : Fin 3 → Fin 128 := ![0,1,8]

private theorem sep_222_0_1 :
    rowAction (orbitRows_code_222 0) (sectionMap (binaryVectorOfMask 8 222)) -
      rowAction (orbitRows_code_222 1) (sectionMap (binaryVectorOfMask 8 222)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_222_0_2 :
    rowAction (orbitRows_code_222 0) (sectionMap (binaryVectorOfMask 8 222)) -
      rowAction (orbitRows_code_222 2) (sectionMap (binaryVectorOfMask 8 222)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_222_1_2 :
    rowAction (orbitRows_code_222 1) (sectionMap (binaryVectorOfMask 8 222)) -
      rowAction (orbitRows_code_222 2) (sectionMap (binaryVectorOfMask 8 222)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_222 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_222 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_222 i) (sectionMap (binaryVectorOfMask 8 222)) -
      rowAction (orbitRows_code_222 j) (sectionMap (binaryVectorOfMask 8 222)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_222_0_1
  · exact sep_222_0_2
  · exact reverse_sep_222 _ _ sep_222_0_1
  · exact False.elim (hij rfl)
  · exact sep_222_1_2
  · exact reverse_sep_222 _ _ sep_222_0_2
  · exact reverse_sep_222 _ _ sep_222_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_222 (i : Fin 3) :
    topPermutation (orbitRows_code_222 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_222 (i : Fin 3) :
    destinationOffset (orbitRows_code_222 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_223 : Fin 3 → Fin 128 := ![0,1,8]

private theorem sep_223_0_1 :
    rowAction (orbitRows_code_223 0) (sectionMap (binaryVectorOfMask 8 223)) -
      rowAction (orbitRows_code_223 1) (sectionMap (binaryVectorOfMask 8 223)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_223_0_2 :
    rowAction (orbitRows_code_223 0) (sectionMap (binaryVectorOfMask 8 223)) -
      rowAction (orbitRows_code_223 2) (sectionMap (binaryVectorOfMask 8 223)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_223_1_2 :
    rowAction (orbitRows_code_223 1) (sectionMap (binaryVectorOfMask 8 223)) -
      rowAction (orbitRows_code_223 2) (sectionMap (binaryVectorOfMask 8 223)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_223 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_223 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_223 i) (sectionMap (binaryVectorOfMask 8 223)) -
      rowAction (orbitRows_code_223 j) (sectionMap (binaryVectorOfMask 8 223)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_223_0_1
  · exact sep_223_0_2
  · exact reverse_sep_223 _ _ sep_223_0_1
  · exact False.elim (hij rfl)
  · exact sep_223_1_2
  · exact reverse_sep_223 _ _ sep_223_0_2
  · exact reverse_sep_223 _ _ sep_223_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_223 (i : Fin 3) :
    topPermutation (orbitRows_code_223 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_223 (i : Fin 3) :
    destinationOffset (orbitRows_code_223 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_224 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_224_0_1 :
    rowAction (orbitRows_code_224 0) (sectionMap (binaryVectorOfMask 8 224)) -
      rowAction (orbitRows_code_224 1) (sectionMap (binaryVectorOfMask 8 224)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_224_0_2 :
    rowAction (orbitRows_code_224 0) (sectionMap (binaryVectorOfMask 8 224)) -
      rowAction (orbitRows_code_224 2) (sectionMap (binaryVectorOfMask 8 224)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_224_1_2 :
    rowAction (orbitRows_code_224 1) (sectionMap (binaryVectorOfMask 8 224)) -
      rowAction (orbitRows_code_224 2) (sectionMap (binaryVectorOfMask 8 224)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_224 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_224 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_224 i) (sectionMap (binaryVectorOfMask 8 224)) -
      rowAction (orbitRows_code_224 j) (sectionMap (binaryVectorOfMask 8 224)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_224_0_1
  · exact sep_224_0_2
  · exact reverse_sep_224 _ _ sep_224_0_1
  · exact False.elim (hij rfl)
  · exact sep_224_1_2
  · exact reverse_sep_224 _ _ sep_224_0_2
  · exact reverse_sep_224 _ _ sep_224_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_224 (i : Fin 3) :
    topPermutation (orbitRows_code_224 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_224 (i : Fin 3) :
    destinationOffset (orbitRows_code_224 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_225 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_225_0_1 :
    rowAction (orbitRows_code_225 0) (sectionMap (binaryVectorOfMask 8 225)) -
      rowAction (orbitRows_code_225 1) (sectionMap (binaryVectorOfMask 8 225)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_225_0_2 :
    rowAction (orbitRows_code_225 0) (sectionMap (binaryVectorOfMask 8 225)) -
      rowAction (orbitRows_code_225 2) (sectionMap (binaryVectorOfMask 8 225)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_225_1_2 :
    rowAction (orbitRows_code_225 1) (sectionMap (binaryVectorOfMask 8 225)) -
      rowAction (orbitRows_code_225 2) (sectionMap (binaryVectorOfMask 8 225)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_225 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_225 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_225 i) (sectionMap (binaryVectorOfMask 8 225)) -
      rowAction (orbitRows_code_225 j) (sectionMap (binaryVectorOfMask 8 225)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_225_0_1
  · exact sep_225_0_2
  · exact reverse_sep_225 _ _ sep_225_0_1
  · exact False.elim (hij rfl)
  · exact sep_225_1_2
  · exact reverse_sep_225 _ _ sep_225_0_2
  · exact reverse_sep_225 _ _ sep_225_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_225 (i : Fin 3) :
    topPermutation (orbitRows_code_225 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_225 (i : Fin 3) :
    destinationOffset (orbitRows_code_225 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_226 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_226_0_1 :
    rowAction (orbitRows_code_226 0) (sectionMap (binaryVectorOfMask 8 226)) -
      rowAction (orbitRows_code_226 1) (sectionMap (binaryVectorOfMask 8 226)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_226_0_2 :
    rowAction (orbitRows_code_226 0) (sectionMap (binaryVectorOfMask 8 226)) -
      rowAction (orbitRows_code_226 2) (sectionMap (binaryVectorOfMask 8 226)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_226_1_2 :
    rowAction (orbitRows_code_226 1) (sectionMap (binaryVectorOfMask 8 226)) -
      rowAction (orbitRows_code_226 2) (sectionMap (binaryVectorOfMask 8 226)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_226 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_226 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_226 i) (sectionMap (binaryVectorOfMask 8 226)) -
      rowAction (orbitRows_code_226 j) (sectionMap (binaryVectorOfMask 8 226)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_226_0_1
  · exact sep_226_0_2
  · exact reverse_sep_226 _ _ sep_226_0_1
  · exact False.elim (hij rfl)
  · exact sep_226_1_2
  · exact reverse_sep_226 _ _ sep_226_0_2
  · exact reverse_sep_226 _ _ sep_226_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_226 (i : Fin 3) :
    topPermutation (orbitRows_code_226 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_226 (i : Fin 3) :
    destinationOffset (orbitRows_code_226 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_227 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_227_0_1 :
    rowAction (orbitRows_code_227 0) (sectionMap (binaryVectorOfMask 8 227)) -
      rowAction (orbitRows_code_227 1) (sectionMap (binaryVectorOfMask 8 227)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_227_0_2 :
    rowAction (orbitRows_code_227 0) (sectionMap (binaryVectorOfMask 8 227)) -
      rowAction (orbitRows_code_227 2) (sectionMap (binaryVectorOfMask 8 227)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_227_1_2 :
    rowAction (orbitRows_code_227 1) (sectionMap (binaryVectorOfMask 8 227)) -
      rowAction (orbitRows_code_227 2) (sectionMap (binaryVectorOfMask 8 227)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_227 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_227 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_227 i) (sectionMap (binaryVectorOfMask 8 227)) -
      rowAction (orbitRows_code_227 j) (sectionMap (binaryVectorOfMask 8 227)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_227_0_1
  · exact sep_227_0_2
  · exact reverse_sep_227 _ _ sep_227_0_1
  · exact False.elim (hij rfl)
  · exact sep_227_1_2
  · exact reverse_sep_227 _ _ sep_227_0_2
  · exact reverse_sep_227 _ _ sep_227_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_227 (i : Fin 3) :
    topPermutation (orbitRows_code_227 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_227 (i : Fin 3) :
    destinationOffset (orbitRows_code_227 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_228 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_228_0_1 :
    rowAction (orbitRows_code_228 0) (sectionMap (binaryVectorOfMask 8 228)) -
      rowAction (orbitRows_code_228 1) (sectionMap (binaryVectorOfMask 8 228)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_228_0_2 :
    rowAction (orbitRows_code_228 0) (sectionMap (binaryVectorOfMask 8 228)) -
      rowAction (orbitRows_code_228 2) (sectionMap (binaryVectorOfMask 8 228)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_228_1_2 :
    rowAction (orbitRows_code_228 1) (sectionMap (binaryVectorOfMask 8 228)) -
      rowAction (orbitRows_code_228 2) (sectionMap (binaryVectorOfMask 8 228)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_228 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_228 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_228 i) (sectionMap (binaryVectorOfMask 8 228)) -
      rowAction (orbitRows_code_228 j) (sectionMap (binaryVectorOfMask 8 228)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_228_0_1
  · exact sep_228_0_2
  · exact reverse_sep_228 _ _ sep_228_0_1
  · exact False.elim (hij rfl)
  · exact sep_228_1_2
  · exact reverse_sep_228 _ _ sep_228_0_2
  · exact reverse_sep_228 _ _ sep_228_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_228 (i : Fin 3) :
    topPermutation (orbitRows_code_228 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_228 (i : Fin 3) :
    destinationOffset (orbitRows_code_228 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_229 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_229_0_1 :
    rowAction (orbitRows_code_229 0) (sectionMap (binaryVectorOfMask 8 229)) -
      rowAction (orbitRows_code_229 1) (sectionMap (binaryVectorOfMask 8 229)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_229_0_2 :
    rowAction (orbitRows_code_229 0) (sectionMap (binaryVectorOfMask 8 229)) -
      rowAction (orbitRows_code_229 2) (sectionMap (binaryVectorOfMask 8 229)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_229_1_2 :
    rowAction (orbitRows_code_229 1) (sectionMap (binaryVectorOfMask 8 229)) -
      rowAction (orbitRows_code_229 2) (sectionMap (binaryVectorOfMask 8 229)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_229 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_229 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_229 i) (sectionMap (binaryVectorOfMask 8 229)) -
      rowAction (orbitRows_code_229 j) (sectionMap (binaryVectorOfMask 8 229)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_229_0_1
  · exact sep_229_0_2
  · exact reverse_sep_229 _ _ sep_229_0_1
  · exact False.elim (hij rfl)
  · exact sep_229_1_2
  · exact reverse_sep_229 _ _ sep_229_0_2
  · exact reverse_sep_229 _ _ sep_229_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_229 (i : Fin 3) :
    topPermutation (orbitRows_code_229 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_229 (i : Fin 3) :
    destinationOffset (orbitRows_code_229 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_230 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_230_0_1 :
    rowAction (orbitRows_code_230 0) (sectionMap (binaryVectorOfMask 8 230)) -
      rowAction (orbitRows_code_230 1) (sectionMap (binaryVectorOfMask 8 230)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_230_0_2 :
    rowAction (orbitRows_code_230 0) (sectionMap (binaryVectorOfMask 8 230)) -
      rowAction (orbitRows_code_230 2) (sectionMap (binaryVectorOfMask 8 230)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_230_1_2 :
    rowAction (orbitRows_code_230 1) (sectionMap (binaryVectorOfMask 8 230)) -
      rowAction (orbitRows_code_230 2) (sectionMap (binaryVectorOfMask 8 230)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_230 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_230 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_230 i) (sectionMap (binaryVectorOfMask 8 230)) -
      rowAction (orbitRows_code_230 j) (sectionMap (binaryVectorOfMask 8 230)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_230_0_1
  · exact sep_230_0_2
  · exact reverse_sep_230 _ _ sep_230_0_1
  · exact False.elim (hij rfl)
  · exact sep_230_1_2
  · exact reverse_sep_230 _ _ sep_230_0_2
  · exact reverse_sep_230 _ _ sep_230_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_230 (i : Fin 3) :
    topPermutation (orbitRows_code_230 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_230 (i : Fin 3) :
    destinationOffset (orbitRows_code_230 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_231 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_231_0_1 :
    rowAction (orbitRows_code_231 0) (sectionMap (binaryVectorOfMask 8 231)) -
      rowAction (orbitRows_code_231 1) (sectionMap (binaryVectorOfMask 8 231)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_231_0_2 :
    rowAction (orbitRows_code_231 0) (sectionMap (binaryVectorOfMask 8 231)) -
      rowAction (orbitRows_code_231 2) (sectionMap (binaryVectorOfMask 8 231)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_231_1_2 :
    rowAction (orbitRows_code_231 1) (sectionMap (binaryVectorOfMask 8 231)) -
      rowAction (orbitRows_code_231 2) (sectionMap (binaryVectorOfMask 8 231)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_231 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_231 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_231 i) (sectionMap (binaryVectorOfMask 8 231)) -
      rowAction (orbitRows_code_231 j) (sectionMap (binaryVectorOfMask 8 231)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_231_0_1
  · exact sep_231_0_2
  · exact reverse_sep_231 _ _ sep_231_0_1
  · exact False.elim (hij rfl)
  · exact sep_231_1_2
  · exact reverse_sep_231 _ _ sep_231_0_2
  · exact reverse_sep_231 _ _ sep_231_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_231 (i : Fin 3) :
    topPermutation (orbitRows_code_231 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_231 (i : Fin 3) :
    destinationOffset (orbitRows_code_231 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_232 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_232_0_1 :
    rowAction (orbitRows_code_232 0) (sectionMap (binaryVectorOfMask 8 232)) -
      rowAction (orbitRows_code_232 1) (sectionMap (binaryVectorOfMask 8 232)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_232_0_2 :
    rowAction (orbitRows_code_232 0) (sectionMap (binaryVectorOfMask 8 232)) -
      rowAction (orbitRows_code_232 2) (sectionMap (binaryVectorOfMask 8 232)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_232_1_2 :
    rowAction (orbitRows_code_232 1) (sectionMap (binaryVectorOfMask 8 232)) -
      rowAction (orbitRows_code_232 2) (sectionMap (binaryVectorOfMask 8 232)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_232 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_232 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_232 i) (sectionMap (binaryVectorOfMask 8 232)) -
      rowAction (orbitRows_code_232 j) (sectionMap (binaryVectorOfMask 8 232)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_232_0_1
  · exact sep_232_0_2
  · exact reverse_sep_232 _ _ sep_232_0_1
  · exact False.elim (hij rfl)
  · exact sep_232_1_2
  · exact reverse_sep_232 _ _ sep_232_0_2
  · exact reverse_sep_232 _ _ sep_232_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_232 (i : Fin 3) :
    topPermutation (orbitRows_code_232 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_232 (i : Fin 3) :
    destinationOffset (orbitRows_code_232 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_233 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_233_0_1 :
    rowAction (orbitRows_code_233 0) (sectionMap (binaryVectorOfMask 8 233)) -
      rowAction (orbitRows_code_233 1) (sectionMap (binaryVectorOfMask 8 233)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_233_0_2 :
    rowAction (orbitRows_code_233 0) (sectionMap (binaryVectorOfMask 8 233)) -
      rowAction (orbitRows_code_233 2) (sectionMap (binaryVectorOfMask 8 233)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_233_1_2 :
    rowAction (orbitRows_code_233 1) (sectionMap (binaryVectorOfMask 8 233)) -
      rowAction (orbitRows_code_233 2) (sectionMap (binaryVectorOfMask 8 233)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_233 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_233 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_233 i) (sectionMap (binaryVectorOfMask 8 233)) -
      rowAction (orbitRows_code_233 j) (sectionMap (binaryVectorOfMask 8 233)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_233_0_1
  · exact sep_233_0_2
  · exact reverse_sep_233 _ _ sep_233_0_1
  · exact False.elim (hij rfl)
  · exact sep_233_1_2
  · exact reverse_sep_233 _ _ sep_233_0_2
  · exact reverse_sep_233 _ _ sep_233_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_233 (i : Fin 3) :
    topPermutation (orbitRows_code_233 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_233 (i : Fin 3) :
    destinationOffset (orbitRows_code_233 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_234 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_234_0_1 :
    rowAction (orbitRows_code_234 0) (sectionMap (binaryVectorOfMask 8 234)) -
      rowAction (orbitRows_code_234 1) (sectionMap (binaryVectorOfMask 8 234)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_234_0_2 :
    rowAction (orbitRows_code_234 0) (sectionMap (binaryVectorOfMask 8 234)) -
      rowAction (orbitRows_code_234 2) (sectionMap (binaryVectorOfMask 8 234)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_234_1_2 :
    rowAction (orbitRows_code_234 1) (sectionMap (binaryVectorOfMask 8 234)) -
      rowAction (orbitRows_code_234 2) (sectionMap (binaryVectorOfMask 8 234)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_234 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_234 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_234 i) (sectionMap (binaryVectorOfMask 8 234)) -
      rowAction (orbitRows_code_234 j) (sectionMap (binaryVectorOfMask 8 234)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_234_0_1
  · exact sep_234_0_2
  · exact reverse_sep_234 _ _ sep_234_0_1
  · exact False.elim (hij rfl)
  · exact sep_234_1_2
  · exact reverse_sep_234 _ _ sep_234_0_2
  · exact reverse_sep_234 _ _ sep_234_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_234 (i : Fin 3) :
    topPermutation (orbitRows_code_234 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_234 (i : Fin 3) :
    destinationOffset (orbitRows_code_234 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_235 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_235_0_1 :
    rowAction (orbitRows_code_235 0) (sectionMap (binaryVectorOfMask 8 235)) -
      rowAction (orbitRows_code_235 1) (sectionMap (binaryVectorOfMask 8 235)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_235_0_2 :
    rowAction (orbitRows_code_235 0) (sectionMap (binaryVectorOfMask 8 235)) -
      rowAction (orbitRows_code_235 2) (sectionMap (binaryVectorOfMask 8 235)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_235_1_2 :
    rowAction (orbitRows_code_235 1) (sectionMap (binaryVectorOfMask 8 235)) -
      rowAction (orbitRows_code_235 2) (sectionMap (binaryVectorOfMask 8 235)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_235 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_235 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_235 i) (sectionMap (binaryVectorOfMask 8 235)) -
      rowAction (orbitRows_code_235 j) (sectionMap (binaryVectorOfMask 8 235)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_235_0_1
  · exact sep_235_0_2
  · exact reverse_sep_235 _ _ sep_235_0_1
  · exact False.elim (hij rfl)
  · exact sep_235_1_2
  · exact reverse_sep_235 _ _ sep_235_0_2
  · exact reverse_sep_235 _ _ sep_235_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_235 (i : Fin 3) :
    topPermutation (orbitRows_code_235 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_235 (i : Fin 3) :
    destinationOffset (orbitRows_code_235 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_236 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_236_0_1 :
    rowAction (orbitRows_code_236 0) (sectionMap (binaryVectorOfMask 8 236)) -
      rowAction (orbitRows_code_236 1) (sectionMap (binaryVectorOfMask 8 236)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_236_0_2 :
    rowAction (orbitRows_code_236 0) (sectionMap (binaryVectorOfMask 8 236)) -
      rowAction (orbitRows_code_236 2) (sectionMap (binaryVectorOfMask 8 236)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_236_1_2 :
    rowAction (orbitRows_code_236 1) (sectionMap (binaryVectorOfMask 8 236)) -
      rowAction (orbitRows_code_236 2) (sectionMap (binaryVectorOfMask 8 236)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_236 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_236 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_236 i) (sectionMap (binaryVectorOfMask 8 236)) -
      rowAction (orbitRows_code_236 j) (sectionMap (binaryVectorOfMask 8 236)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_236_0_1
  · exact sep_236_0_2
  · exact reverse_sep_236 _ _ sep_236_0_1
  · exact False.elim (hij rfl)
  · exact sep_236_1_2
  · exact reverse_sep_236 _ _ sep_236_0_2
  · exact reverse_sep_236 _ _ sep_236_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_236 (i : Fin 3) :
    topPermutation (orbitRows_code_236 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_236 (i : Fin 3) :
    destinationOffset (orbitRows_code_236 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_237 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_237_0_1 :
    rowAction (orbitRows_code_237 0) (sectionMap (binaryVectorOfMask 8 237)) -
      rowAction (orbitRows_code_237 1) (sectionMap (binaryVectorOfMask 8 237)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_237_0_2 :
    rowAction (orbitRows_code_237 0) (sectionMap (binaryVectorOfMask 8 237)) -
      rowAction (orbitRows_code_237 2) (sectionMap (binaryVectorOfMask 8 237)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_237_1_2 :
    rowAction (orbitRows_code_237 1) (sectionMap (binaryVectorOfMask 8 237)) -
      rowAction (orbitRows_code_237 2) (sectionMap (binaryVectorOfMask 8 237)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_237 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_237 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_237 i) (sectionMap (binaryVectorOfMask 8 237)) -
      rowAction (orbitRows_code_237 j) (sectionMap (binaryVectorOfMask 8 237)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_237_0_1
  · exact sep_237_0_2
  · exact reverse_sep_237 _ _ sep_237_0_1
  · exact False.elim (hij rfl)
  · exact sep_237_1_2
  · exact reverse_sep_237 _ _ sep_237_0_2
  · exact reverse_sep_237 _ _ sep_237_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_237 (i : Fin 3) :
    topPermutation (orbitRows_code_237 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_237 (i : Fin 3) :
    destinationOffset (orbitRows_code_237 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_238 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_238_0_1 :
    rowAction (orbitRows_code_238 0) (sectionMap (binaryVectorOfMask 8 238)) -
      rowAction (orbitRows_code_238 1) (sectionMap (binaryVectorOfMask 8 238)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_238_0_2 :
    rowAction (orbitRows_code_238 0) (sectionMap (binaryVectorOfMask 8 238)) -
      rowAction (orbitRows_code_238 2) (sectionMap (binaryVectorOfMask 8 238)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_238_1_2 :
    rowAction (orbitRows_code_238 1) (sectionMap (binaryVectorOfMask 8 238)) -
      rowAction (orbitRows_code_238 2) (sectionMap (binaryVectorOfMask 8 238)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_238 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_238 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_238 i) (sectionMap (binaryVectorOfMask 8 238)) -
      rowAction (orbitRows_code_238 j) (sectionMap (binaryVectorOfMask 8 238)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_238_0_1
  · exact sep_238_0_2
  · exact reverse_sep_238 _ _ sep_238_0_1
  · exact False.elim (hij rfl)
  · exact sep_238_1_2
  · exact reverse_sep_238 _ _ sep_238_0_2
  · exact reverse_sep_238 _ _ sep_238_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_238 (i : Fin 3) :
    topPermutation (orbitRows_code_238 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_238 (i : Fin 3) :
    destinationOffset (orbitRows_code_238 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_239 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_239_0_1 :
    rowAction (orbitRows_code_239 0) (sectionMap (binaryVectorOfMask 8 239)) -
      rowAction (orbitRows_code_239 1) (sectionMap (binaryVectorOfMask 8 239)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_239_0_2 :
    rowAction (orbitRows_code_239 0) (sectionMap (binaryVectorOfMask 8 239)) -
      rowAction (orbitRows_code_239 2) (sectionMap (binaryVectorOfMask 8 239)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_239_1_2 :
    rowAction (orbitRows_code_239 1) (sectionMap (binaryVectorOfMask 8 239)) -
      rowAction (orbitRows_code_239 2) (sectionMap (binaryVectorOfMask 8 239)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_239 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_239 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_239 i) (sectionMap (binaryVectorOfMask 8 239)) -
      rowAction (orbitRows_code_239 j) (sectionMap (binaryVectorOfMask 8 239)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_239_0_1
  · exact sep_239_0_2
  · exact reverse_sep_239 _ _ sep_239_0_1
  · exact False.elim (hij rfl)
  · exact sep_239_1_2
  · exact reverse_sep_239 _ _ sep_239_0_2
  · exact reverse_sep_239 _ _ sep_239_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_239 (i : Fin 3) :
    topPermutation (orbitRows_code_239 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_239 (i : Fin 3) :
    destinationOffset (orbitRows_code_239 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_240 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_240_0_1 :
    rowAction (orbitRows_code_240 0) (sectionMap (binaryVectorOfMask 8 240)) -
      rowAction (orbitRows_code_240 1) (sectionMap (binaryVectorOfMask 8 240)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_240_0_2 :
    rowAction (orbitRows_code_240 0) (sectionMap (binaryVectorOfMask 8 240)) -
      rowAction (orbitRows_code_240 2) (sectionMap (binaryVectorOfMask 8 240)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_240_1_2 :
    rowAction (orbitRows_code_240 1) (sectionMap (binaryVectorOfMask 8 240)) -
      rowAction (orbitRows_code_240 2) (sectionMap (binaryVectorOfMask 8 240)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_240 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_240 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_240 i) (sectionMap (binaryVectorOfMask 8 240)) -
      rowAction (orbitRows_code_240 j) (sectionMap (binaryVectorOfMask 8 240)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_240_0_1
  · exact sep_240_0_2
  · exact reverse_sep_240 _ _ sep_240_0_1
  · exact False.elim (hij rfl)
  · exact sep_240_1_2
  · exact reverse_sep_240 _ _ sep_240_0_2
  · exact reverse_sep_240 _ _ sep_240_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_240 (i : Fin 3) :
    topPermutation (orbitRows_code_240 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_240 (i : Fin 3) :
    destinationOffset (orbitRows_code_240 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_241 : Fin 3 → Fin 128 := ![0,2,4]

private theorem sep_241_0_1 :
    rowAction (orbitRows_code_241 0) (sectionMap (binaryVectorOfMask 8 241)) -
      rowAction (orbitRows_code_241 1) (sectionMap (binaryVectorOfMask 8 241)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_241_0_2 :
    rowAction (orbitRows_code_241 0) (sectionMap (binaryVectorOfMask 8 241)) -
      rowAction (orbitRows_code_241 2) (sectionMap (binaryVectorOfMask 8 241)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_241_1_2 :
    rowAction (orbitRows_code_241 1) (sectionMap (binaryVectorOfMask 8 241)) -
      rowAction (orbitRows_code_241 2) (sectionMap (binaryVectorOfMask 8 241)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_241 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_241 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_241 i) (sectionMap (binaryVectorOfMask 8 241)) -
      rowAction (orbitRows_code_241 j) (sectionMap (binaryVectorOfMask 8 241)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_241_0_1
  · exact sep_241_0_2
  · exact reverse_sep_241 _ _ sep_241_0_1
  · exact False.elim (hij rfl)
  · exact sep_241_1_2
  · exact reverse_sep_241 _ _ sep_241_0_2
  · exact reverse_sep_241 _ _ sep_241_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_241 (i : Fin 3) :
    topPermutation (orbitRows_code_241 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_241 (i : Fin 3) :
    destinationOffset (orbitRows_code_241 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_242 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_242_0_1 :
    rowAction (orbitRows_code_242 0) (sectionMap (binaryVectorOfMask 8 242)) -
      rowAction (orbitRows_code_242 1) (sectionMap (binaryVectorOfMask 8 242)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_242_0_2 :
    rowAction (orbitRows_code_242 0) (sectionMap (binaryVectorOfMask 8 242)) -
      rowAction (orbitRows_code_242 2) (sectionMap (binaryVectorOfMask 8 242)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_242_1_2 :
    rowAction (orbitRows_code_242 1) (sectionMap (binaryVectorOfMask 8 242)) -
      rowAction (orbitRows_code_242 2) (sectionMap (binaryVectorOfMask 8 242)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_242 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_242 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_242 i) (sectionMap (binaryVectorOfMask 8 242)) -
      rowAction (orbitRows_code_242 j) (sectionMap (binaryVectorOfMask 8 242)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_242_0_1
  · exact sep_242_0_2
  · exact reverse_sep_242 _ _ sep_242_0_1
  · exact False.elim (hij rfl)
  · exact sep_242_1_2
  · exact reverse_sep_242 _ _ sep_242_0_2
  · exact reverse_sep_242 _ _ sep_242_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_242 (i : Fin 3) :
    topPermutation (orbitRows_code_242 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_242 (i : Fin 3) :
    destinationOffset (orbitRows_code_242 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_243 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_243_0_1 :
    rowAction (orbitRows_code_243 0) (sectionMap (binaryVectorOfMask 8 243)) -
      rowAction (orbitRows_code_243 1) (sectionMap (binaryVectorOfMask 8 243)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_243_0_2 :
    rowAction (orbitRows_code_243 0) (sectionMap (binaryVectorOfMask 8 243)) -
      rowAction (orbitRows_code_243 2) (sectionMap (binaryVectorOfMask 8 243)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_243_1_2 :
    rowAction (orbitRows_code_243 1) (sectionMap (binaryVectorOfMask 8 243)) -
      rowAction (orbitRows_code_243 2) (sectionMap (binaryVectorOfMask 8 243)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_243 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_243 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_243 i) (sectionMap (binaryVectorOfMask 8 243)) -
      rowAction (orbitRows_code_243 j) (sectionMap (binaryVectorOfMask 8 243)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_243_0_1
  · exact sep_243_0_2
  · exact reverse_sep_243 _ _ sep_243_0_1
  · exact False.elim (hij rfl)
  · exact sep_243_1_2
  · exact reverse_sep_243 _ _ sep_243_0_2
  · exact reverse_sep_243 _ _ sep_243_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_243 (i : Fin 3) :
    topPermutation (orbitRows_code_243 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_243 (i : Fin 3) :
    destinationOffset (orbitRows_code_243 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_244 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_244_0_1 :
    rowAction (orbitRows_code_244 0) (sectionMap (binaryVectorOfMask 8 244)) -
      rowAction (orbitRows_code_244 1) (sectionMap (binaryVectorOfMask 8 244)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_244_0_2 :
    rowAction (orbitRows_code_244 0) (sectionMap (binaryVectorOfMask 8 244)) -
      rowAction (orbitRows_code_244 2) (sectionMap (binaryVectorOfMask 8 244)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_244_1_2 :
    rowAction (orbitRows_code_244 1) (sectionMap (binaryVectorOfMask 8 244)) -
      rowAction (orbitRows_code_244 2) (sectionMap (binaryVectorOfMask 8 244)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_244 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_244 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_244 i) (sectionMap (binaryVectorOfMask 8 244)) -
      rowAction (orbitRows_code_244 j) (sectionMap (binaryVectorOfMask 8 244)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_244_0_1
  · exact sep_244_0_2
  · exact reverse_sep_244 _ _ sep_244_0_1
  · exact False.elim (hij rfl)
  · exact sep_244_1_2
  · exact reverse_sep_244 _ _ sep_244_0_2
  · exact reverse_sep_244 _ _ sep_244_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_244 (i : Fin 3) :
    topPermutation (orbitRows_code_244 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_244 (i : Fin 3) :
    destinationOffset (orbitRows_code_244 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_245 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_245_0_1 :
    rowAction (orbitRows_code_245 0) (sectionMap (binaryVectorOfMask 8 245)) -
      rowAction (orbitRows_code_245 1) (sectionMap (binaryVectorOfMask 8 245)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_245_0_2 :
    rowAction (orbitRows_code_245 0) (sectionMap (binaryVectorOfMask 8 245)) -
      rowAction (orbitRows_code_245 2) (sectionMap (binaryVectorOfMask 8 245)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_245_1_2 :
    rowAction (orbitRows_code_245 1) (sectionMap (binaryVectorOfMask 8 245)) -
      rowAction (orbitRows_code_245 2) (sectionMap (binaryVectorOfMask 8 245)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_245 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_245 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_245 i) (sectionMap (binaryVectorOfMask 8 245)) -
      rowAction (orbitRows_code_245 j) (sectionMap (binaryVectorOfMask 8 245)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_245_0_1
  · exact sep_245_0_2
  · exact reverse_sep_245 _ _ sep_245_0_1
  · exact False.elim (hij rfl)
  · exact sep_245_1_2
  · exact reverse_sep_245 _ _ sep_245_0_2
  · exact reverse_sep_245 _ _ sep_245_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_245 (i : Fin 3) :
    topPermutation (orbitRows_code_245 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_245 (i : Fin 3) :
    destinationOffset (orbitRows_code_245 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_246 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_246_0_1 :
    rowAction (orbitRows_code_246 0) (sectionMap (binaryVectorOfMask 8 246)) -
      rowAction (orbitRows_code_246 1) (sectionMap (binaryVectorOfMask 8 246)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_246_0_2 :
    rowAction (orbitRows_code_246 0) (sectionMap (binaryVectorOfMask 8 246)) -
      rowAction (orbitRows_code_246 2) (sectionMap (binaryVectorOfMask 8 246)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_246_1_2 :
    rowAction (orbitRows_code_246 1) (sectionMap (binaryVectorOfMask 8 246)) -
      rowAction (orbitRows_code_246 2) (sectionMap (binaryVectorOfMask 8 246)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_246 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_246 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_246 i) (sectionMap (binaryVectorOfMask 8 246)) -
      rowAction (orbitRows_code_246 j) (sectionMap (binaryVectorOfMask 8 246)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_246_0_1
  · exact sep_246_0_2
  · exact reverse_sep_246 _ _ sep_246_0_1
  · exact False.elim (hij rfl)
  · exact sep_246_1_2
  · exact reverse_sep_246 _ _ sep_246_0_2
  · exact reverse_sep_246 _ _ sep_246_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_246 (i : Fin 3) :
    topPermutation (orbitRows_code_246 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_246 (i : Fin 3) :
    destinationOffset (orbitRows_code_246 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_247 : Fin 3 → Fin 128 := ![0,1,4]

private theorem sep_247_0_1 :
    rowAction (orbitRows_code_247 0) (sectionMap (binaryVectorOfMask 8 247)) -
      rowAction (orbitRows_code_247 1) (sectionMap (binaryVectorOfMask 8 247)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_247_0_2 :
    rowAction (orbitRows_code_247 0) (sectionMap (binaryVectorOfMask 8 247)) -
      rowAction (orbitRows_code_247 2) (sectionMap (binaryVectorOfMask 8 247)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_247_1_2 :
    rowAction (orbitRows_code_247 1) (sectionMap (binaryVectorOfMask 8 247)) -
      rowAction (orbitRows_code_247 2) (sectionMap (binaryVectorOfMask 8 247)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_247 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_247 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_247 i) (sectionMap (binaryVectorOfMask 8 247)) -
      rowAction (orbitRows_code_247 j) (sectionMap (binaryVectorOfMask 8 247)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_247_0_1
  · exact sep_247_0_2
  · exact reverse_sep_247 _ _ sep_247_0_1
  · exact False.elim (hij rfl)
  · exact sep_247_1_2
  · exact reverse_sep_247 _ _ sep_247_0_2
  · exact reverse_sep_247 _ _ sep_247_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_247 (i : Fin 3) :
    topPermutation (orbitRows_code_247 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_247 (i : Fin 3) :
    destinationOffset (orbitRows_code_247 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_248 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_248_0_1 :
    rowAction (orbitRows_code_248 0) (sectionMap (binaryVectorOfMask 8 248)) -
      rowAction (orbitRows_code_248 1) (sectionMap (binaryVectorOfMask 8 248)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_248_0_2 :
    rowAction (orbitRows_code_248 0) (sectionMap (binaryVectorOfMask 8 248)) -
      rowAction (orbitRows_code_248 2) (sectionMap (binaryVectorOfMask 8 248)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_248_1_2 :
    rowAction (orbitRows_code_248 1) (sectionMap (binaryVectorOfMask 8 248)) -
      rowAction (orbitRows_code_248 2) (sectionMap (binaryVectorOfMask 8 248)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_248 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_248 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_248 i) (sectionMap (binaryVectorOfMask 8 248)) -
      rowAction (orbitRows_code_248 j) (sectionMap (binaryVectorOfMask 8 248)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_248_0_1
  · exact sep_248_0_2
  · exact reverse_sep_248 _ _ sep_248_0_1
  · exact False.elim (hij rfl)
  · exact sep_248_1_2
  · exact reverse_sep_248 _ _ sep_248_0_2
  · exact reverse_sep_248 _ _ sep_248_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_248 (i : Fin 3) :
    topPermutation (orbitRows_code_248 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_248 (i : Fin 3) :
    destinationOffset (orbitRows_code_248 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_249 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_249_0_1 :
    rowAction (orbitRows_code_249 0) (sectionMap (binaryVectorOfMask 8 249)) -
      rowAction (orbitRows_code_249 1) (sectionMap (binaryVectorOfMask 8 249)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_249_0_2 :
    rowAction (orbitRows_code_249 0) (sectionMap (binaryVectorOfMask 8 249)) -
      rowAction (orbitRows_code_249 2) (sectionMap (binaryVectorOfMask 8 249)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_249_1_2 :
    rowAction (orbitRows_code_249 1) (sectionMap (binaryVectorOfMask 8 249)) -
      rowAction (orbitRows_code_249 2) (sectionMap (binaryVectorOfMask 8 249)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_249 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_249 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_249 i) (sectionMap (binaryVectorOfMask 8 249)) -
      rowAction (orbitRows_code_249 j) (sectionMap (binaryVectorOfMask 8 249)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_249_0_1
  · exact sep_249_0_2
  · exact reverse_sep_249 _ _ sep_249_0_1
  · exact False.elim (hij rfl)
  · exact sep_249_1_2
  · exact reverse_sep_249 _ _ sep_249_0_2
  · exact reverse_sep_249 _ _ sep_249_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_249 (i : Fin 3) :
    topPermutation (orbitRows_code_249 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_249 (i : Fin 3) :
    destinationOffset (orbitRows_code_249 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_250 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_250_0_1 :
    rowAction (orbitRows_code_250 0) (sectionMap (binaryVectorOfMask 8 250)) -
      rowAction (orbitRows_code_250 1) (sectionMap (binaryVectorOfMask 8 250)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_250_0_2 :
    rowAction (orbitRows_code_250 0) (sectionMap (binaryVectorOfMask 8 250)) -
      rowAction (orbitRows_code_250 2) (sectionMap (binaryVectorOfMask 8 250)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_250_1_2 :
    rowAction (orbitRows_code_250 1) (sectionMap (binaryVectorOfMask 8 250)) -
      rowAction (orbitRows_code_250 2) (sectionMap (binaryVectorOfMask 8 250)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_250 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_250 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_250 i) (sectionMap (binaryVectorOfMask 8 250)) -
      rowAction (orbitRows_code_250 j) (sectionMap (binaryVectorOfMask 8 250)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_250_0_1
  · exact sep_250_0_2
  · exact reverse_sep_250 _ _ sep_250_0_1
  · exact False.elim (hij rfl)
  · exact sep_250_1_2
  · exact reverse_sep_250 _ _ sep_250_0_2
  · exact reverse_sep_250 _ _ sep_250_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_250 (i : Fin 3) :
    topPermutation (orbitRows_code_250 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_250 (i : Fin 3) :
    destinationOffset (orbitRows_code_250 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_251 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_251_0_1 :
    rowAction (orbitRows_code_251 0) (sectionMap (binaryVectorOfMask 8 251)) -
      rowAction (orbitRows_code_251 1) (sectionMap (binaryVectorOfMask 8 251)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_251_0_2 :
    rowAction (orbitRows_code_251 0) (sectionMap (binaryVectorOfMask 8 251)) -
      rowAction (orbitRows_code_251 2) (sectionMap (binaryVectorOfMask 8 251)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_251_1_2 :
    rowAction (orbitRows_code_251 1) (sectionMap (binaryVectorOfMask 8 251)) -
      rowAction (orbitRows_code_251 2) (sectionMap (binaryVectorOfMask 8 251)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_251 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_251 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_251 i) (sectionMap (binaryVectorOfMask 8 251)) -
      rowAction (orbitRows_code_251 j) (sectionMap (binaryVectorOfMask 8 251)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_251_0_1
  · exact sep_251_0_2
  · exact reverse_sep_251 _ _ sep_251_0_1
  · exact False.elim (hij rfl)
  · exact sep_251_1_2
  · exact reverse_sep_251 _ _ sep_251_0_2
  · exact reverse_sep_251 _ _ sep_251_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_251 (i : Fin 3) :
    topPermutation (orbitRows_code_251 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_251 (i : Fin 3) :
    destinationOffset (orbitRows_code_251 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_252 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_252_0_1 :
    rowAction (orbitRows_code_252 0) (sectionMap (binaryVectorOfMask 8 252)) -
      rowAction (orbitRows_code_252 1) (sectionMap (binaryVectorOfMask 8 252)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_252_0_2 :
    rowAction (orbitRows_code_252 0) (sectionMap (binaryVectorOfMask 8 252)) -
      rowAction (orbitRows_code_252 2) (sectionMap (binaryVectorOfMask 8 252)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_252_1_2 :
    rowAction (orbitRows_code_252 1) (sectionMap (binaryVectorOfMask 8 252)) -
      rowAction (orbitRows_code_252 2) (sectionMap (binaryVectorOfMask 8 252)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_252 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_252 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_252 i) (sectionMap (binaryVectorOfMask 8 252)) -
      rowAction (orbitRows_code_252 j) (sectionMap (binaryVectorOfMask 8 252)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_252_0_1
  · exact sep_252_0_2
  · exact reverse_sep_252 _ _ sep_252_0_1
  · exact False.elim (hij rfl)
  · exact sep_252_1_2
  · exact reverse_sep_252 _ _ sep_252_0_2
  · exact reverse_sep_252 _ _ sep_252_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_252 (i : Fin 3) :
    topPermutation (orbitRows_code_252 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_252 (i : Fin 3) :
    destinationOffset (orbitRows_code_252 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_253 : Fin 3 → Fin 128 := ![0,1,2]

private theorem sep_253_0_1 :
    rowAction (orbitRows_code_253 0) (sectionMap (binaryVectorOfMask 8 253)) -
      rowAction (orbitRows_code_253 1) (sectionMap (binaryVectorOfMask 8 253)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_253_0_2 :
    rowAction (orbitRows_code_253 0) (sectionMap (binaryVectorOfMask 8 253)) -
      rowAction (orbitRows_code_253 2) (sectionMap (binaryVectorOfMask 8 253)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_253_1_2 :
    rowAction (orbitRows_code_253 1) (sectionMap (binaryVectorOfMask 8 253)) -
      rowAction (orbitRows_code_253 2) (sectionMap (binaryVectorOfMask 8 253)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_253 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_253 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_253 i) (sectionMap (binaryVectorOfMask 8 253)) -
      rowAction (orbitRows_code_253 j) (sectionMap (binaryVectorOfMask 8 253)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_253_0_1
  · exact sep_253_0_2
  · exact reverse_sep_253 _ _ sep_253_0_1
  · exact False.elim (hij rfl)
  · exact sep_253_1_2
  · exact reverse_sep_253 _ _ sep_253_0_2
  · exact reverse_sep_253 _ _ sep_253_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_253 (i : Fin 3) :
    topPermutation (orbitRows_code_253 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_253 (i : Fin 3) :
    destinationOffset (orbitRows_code_253 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_254 : Fin 3 → Fin 128 := ![0,1,16]

private theorem sep_254_0_1 :
    rowAction (orbitRows_code_254 0) (sectionMap (binaryVectorOfMask 8 254)) -
      rowAction (orbitRows_code_254 1) (sectionMap (binaryVectorOfMask 8 254)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_254_0_2 :
    rowAction (orbitRows_code_254 0) (sectionMap (binaryVectorOfMask 8 254)) -
      rowAction (orbitRows_code_254 2) (sectionMap (binaryVectorOfMask 8 254)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_254_1_2 :
    rowAction (orbitRows_code_254 1) (sectionMap (binaryVectorOfMask 8 254)) -
      rowAction (orbitRows_code_254 2) (sectionMap (binaryVectorOfMask 8 254)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_254 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_254 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_254 i) (sectionMap (binaryVectorOfMask 8 254)) -
      rowAction (orbitRows_code_254 j) (sectionMap (binaryVectorOfMask 8 254)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_254_0_1
  · exact sep_254_0_2
  · exact reverse_sep_254 _ _ sep_254_0_1
  · exact False.elim (hij rfl)
  · exact sep_254_1_2
  · exact reverse_sep_254 _ _ sep_254_0_2
  · exact reverse_sep_254 _ _ sep_254_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_254 (i : Fin 3) :
    topPermutation (orbitRows_code_254 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_254 (i : Fin 3) :
    destinationOffset (orbitRows_code_254 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

def orbitRows_code_255 : Fin 3 → Fin 128 := ![0,1,16]

private theorem sep_255_0_1 :
    rowAction (orbitRows_code_255 0) (sectionMap (binaryVectorOfMask 8 255)) -
      rowAction (orbitRows_code_255 1) (sectionMap (binaryVectorOfMask 8 255)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_255_0_2 :
    rowAction (orbitRows_code_255 0) (sectionMap (binaryVectorOfMask 8 255)) -
      rowAction (orbitRows_code_255 2) (sectionMap (binaryVectorOfMask 8 255)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_255_1_2 :
    rowAction (orbitRows_code_255 1) (sectionMap (binaryVectorOfMask 8 255)) -
      rowAction (orbitRows_code_255 2) (sectionMap (binaryVectorOfMask 8 255)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_255 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_255 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_255 i) (sectionMap (binaryVectorOfMask 8 255)) -
      rowAction (orbitRows_code_255 j) (sectionMap (binaryVectorOfMask 8 255)) ∉ radical.space := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sep_255_0_1
  · exact sep_255_0_2
  · exact reverse_sep_255 _ _ sep_255_0_1
  · exact False.elim (hij rfl)
  · exact sep_255_1_2
  · exact reverse_sep_255 _ _ sep_255_0_2
  · exact reverse_sep_255 _ _ sep_255_1_2
  · exact False.elim (hij rfl)

theorem top_mem_code_255 (i : Fin 3) :
    topPermutation (orbitRows_code_255 i) ∈ BinaryEightOriginalRowActions.regularH :=
  BinarySplitRegular46FullConstantOriginalRows.top_mem _

theorem offset_mem_code_255 (i : Fin 3) :
    destinationOffset (orbitRows_code_255 i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space :=
  BinarySplitRegular46FullConstantOriginalRows.offset_mem _

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

end

end
