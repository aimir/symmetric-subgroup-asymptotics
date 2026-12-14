import SymmetricSubgroupAsymptotics.Binary.BinarySplitHeisenberg14PhiZeroStabilizerCountData
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightOriginalRowActions
import SymmetricSubgroupAsymptotics.Binary.Heisenberg.BinaryHeisenbergEightNaturalHeads
import SymmetricSubgroupAsymptotics.Binary.BinarySplitHeisenberg14PhiZeroStabilizerCode1OrbitWitness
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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_1 : Fin 3 → Fin 256 := fun i =>
  code1OrbitRows ⟨i.val, by have hi := i.isLt; omega⟩

theorem orbit_separated_code_1 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_1 i) (sectionMap (binaryVectorOfMask 6 1)) -
      rowAction (orbitRows_code_1 j) (sectionMap (binaryVectorOfMask 6 1)) ∉ radical.space := by
  intro i j hij
  apply code1_orbit_images_separated
  intro he
  have heval : i.val = j.val := congrArg (fun x : Fin 4 => x.val) he
  exact hij (Fin.ext heval)

private theorem top_original_code_1 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_1 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_1 (i : Fin 3) :
    topPermutation (orbitRows_code_1 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_1 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_1 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_1 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_2 : Fin 3 → Fin 256 := ![0,1,32]

private theorem sep_2_0_1 :
    rowAction (orbitRows_code_2 0) (sectionMap (binaryVectorOfMask 6 2)) -
      rowAction (orbitRows_code_2 1) (sectionMap (binaryVectorOfMask 6 2)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_2_0_2 :
    rowAction (orbitRows_code_2 0) (sectionMap (binaryVectorOfMask 6 2)) -
      rowAction (orbitRows_code_2 2) (sectionMap (binaryVectorOfMask 6 2)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_2_1_2 :
    rowAction (orbitRows_code_2 1) (sectionMap (binaryVectorOfMask 6 2)) -
      rowAction (orbitRows_code_2 2) (sectionMap (binaryVectorOfMask 6 2)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_2 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_2 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_2 i) (sectionMap (binaryVectorOfMask 6 2)) -
      rowAction (orbitRows_code_2 j) (sectionMap (binaryVectorOfMask 6 2)) ∉ radical.space := by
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

private theorem top_original_code_2 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_2 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_2 (i : Fin 3) :
    topPermutation (orbitRows_code_2 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_2 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_2 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_2 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_3 : Fin 3 → Fin 256 := ![0,1,32]

private theorem sep_3_0_1 :
    rowAction (orbitRows_code_3 0) (sectionMap (binaryVectorOfMask 6 3)) -
      rowAction (orbitRows_code_3 1) (sectionMap (binaryVectorOfMask 6 3)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_3_0_2 :
    rowAction (orbitRows_code_3 0) (sectionMap (binaryVectorOfMask 6 3)) -
      rowAction (orbitRows_code_3 2) (sectionMap (binaryVectorOfMask 6 3)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_3_1_2 :
    rowAction (orbitRows_code_3 1) (sectionMap (binaryVectorOfMask 6 3)) -
      rowAction (orbitRows_code_3 2) (sectionMap (binaryVectorOfMask 6 3)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_3 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_3 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_3 i) (sectionMap (binaryVectorOfMask 6 3)) -
      rowAction (orbitRows_code_3 j) (sectionMap (binaryVectorOfMask 6 3)) ∉ radical.space := by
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

private theorem top_original_code_3 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_3 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_3 (i : Fin 3) :
    topPermutation (orbitRows_code_3 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_3 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_3 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_3 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_4 : Fin 3 → Fin 256 := ![0,1,16]

private theorem sep_4_0_1 :
    rowAction (orbitRows_code_4 0) (sectionMap (binaryVectorOfMask 6 4)) -
      rowAction (orbitRows_code_4 1) (sectionMap (binaryVectorOfMask 6 4)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_4_0_2 :
    rowAction (orbitRows_code_4 0) (sectionMap (binaryVectorOfMask 6 4)) -
      rowAction (orbitRows_code_4 2) (sectionMap (binaryVectorOfMask 6 4)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_4_1_2 :
    rowAction (orbitRows_code_4 1) (sectionMap (binaryVectorOfMask 6 4)) -
      rowAction (orbitRows_code_4 2) (sectionMap (binaryVectorOfMask 6 4)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_4 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_4 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_4 i) (sectionMap (binaryVectorOfMask 6 4)) -
      rowAction (orbitRows_code_4 j) (sectionMap (binaryVectorOfMask 6 4)) ∉ radical.space := by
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

private theorem top_original_code_4 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_4 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_4 (i : Fin 3) :
    topPermutation (orbitRows_code_4 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_4 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_4 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_4 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_5 : Fin 3 → Fin 256 := ![0,1,16]

private theorem sep_5_0_1 :
    rowAction (orbitRows_code_5 0) (sectionMap (binaryVectorOfMask 6 5)) -
      rowAction (orbitRows_code_5 1) (sectionMap (binaryVectorOfMask 6 5)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_5_0_2 :
    rowAction (orbitRows_code_5 0) (sectionMap (binaryVectorOfMask 6 5)) -
      rowAction (orbitRows_code_5 2) (sectionMap (binaryVectorOfMask 6 5)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_5_1_2 :
    rowAction (orbitRows_code_5 1) (sectionMap (binaryVectorOfMask 6 5)) -
      rowAction (orbitRows_code_5 2) (sectionMap (binaryVectorOfMask 6 5)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_5 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_5 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_5 i) (sectionMap (binaryVectorOfMask 6 5)) -
      rowAction (orbitRows_code_5 j) (sectionMap (binaryVectorOfMask 6 5)) ∉ radical.space := by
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

private theorem top_original_code_5 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_5 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_5 (i : Fin 3) :
    topPermutation (orbitRows_code_5 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_5 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_5 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_5 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_6 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_6_0_1 :
    rowAction (orbitRows_code_6 0) (sectionMap (binaryVectorOfMask 6 6)) -
      rowAction (orbitRows_code_6 1) (sectionMap (binaryVectorOfMask 6 6)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_6_0_2 :
    rowAction (orbitRows_code_6 0) (sectionMap (binaryVectorOfMask 6 6)) -
      rowAction (orbitRows_code_6 2) (sectionMap (binaryVectorOfMask 6 6)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_6_1_2 :
    rowAction (orbitRows_code_6 1) (sectionMap (binaryVectorOfMask 6 6)) -
      rowAction (orbitRows_code_6 2) (sectionMap (binaryVectorOfMask 6 6)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_6 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_6 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_6 i) (sectionMap (binaryVectorOfMask 6 6)) -
      rowAction (orbitRows_code_6 j) (sectionMap (binaryVectorOfMask 6 6)) ∉ radical.space := by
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

private theorem top_original_code_6 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_6 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_6 (i : Fin 3) :
    topPermutation (orbitRows_code_6 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_6 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_6 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_6 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_7 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_7_0_1 :
    rowAction (orbitRows_code_7 0) (sectionMap (binaryVectorOfMask 6 7)) -
      rowAction (orbitRows_code_7 1) (sectionMap (binaryVectorOfMask 6 7)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_7_0_2 :
    rowAction (orbitRows_code_7 0) (sectionMap (binaryVectorOfMask 6 7)) -
      rowAction (orbitRows_code_7 2) (sectionMap (binaryVectorOfMask 6 7)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_7_1_2 :
    rowAction (orbitRows_code_7 1) (sectionMap (binaryVectorOfMask 6 7)) -
      rowAction (orbitRows_code_7 2) (sectionMap (binaryVectorOfMask 6 7)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_7 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_7 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_7 i) (sectionMap (binaryVectorOfMask 6 7)) -
      rowAction (orbitRows_code_7 j) (sectionMap (binaryVectorOfMask 6 7)) ∉ radical.space := by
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

private theorem top_original_code_7 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_7 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_7 (i : Fin 3) :
    topPermutation (orbitRows_code_7 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_7 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_7 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_7 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_8 : Fin 3 → Fin 256 := ![0,1,16]

private theorem sep_8_0_1 :
    rowAction (orbitRows_code_8 0) (sectionMap (binaryVectorOfMask 6 8)) -
      rowAction (orbitRows_code_8 1) (sectionMap (binaryVectorOfMask 6 8)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_8_0_2 :
    rowAction (orbitRows_code_8 0) (sectionMap (binaryVectorOfMask 6 8)) -
      rowAction (orbitRows_code_8 2) (sectionMap (binaryVectorOfMask 6 8)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_8_1_2 :
    rowAction (orbitRows_code_8 1) (sectionMap (binaryVectorOfMask 6 8)) -
      rowAction (orbitRows_code_8 2) (sectionMap (binaryVectorOfMask 6 8)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_8 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_8 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_8 i) (sectionMap (binaryVectorOfMask 6 8)) -
      rowAction (orbitRows_code_8 j) (sectionMap (binaryVectorOfMask 6 8)) ∉ radical.space := by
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

private theorem top_original_code_8 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_8 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_8 (i : Fin 3) :
    topPermutation (orbitRows_code_8 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_8 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_8 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_8 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_9 : Fin 3 → Fin 256 := ![0,1,16]

private theorem sep_9_0_1 :
    rowAction (orbitRows_code_9 0) (sectionMap (binaryVectorOfMask 6 9)) -
      rowAction (orbitRows_code_9 1) (sectionMap (binaryVectorOfMask 6 9)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_9_0_2 :
    rowAction (orbitRows_code_9 0) (sectionMap (binaryVectorOfMask 6 9)) -
      rowAction (orbitRows_code_9 2) (sectionMap (binaryVectorOfMask 6 9)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_9_1_2 :
    rowAction (orbitRows_code_9 1) (sectionMap (binaryVectorOfMask 6 9)) -
      rowAction (orbitRows_code_9 2) (sectionMap (binaryVectorOfMask 6 9)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_9 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_9 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_9 i) (sectionMap (binaryVectorOfMask 6 9)) -
      rowAction (orbitRows_code_9 j) (sectionMap (binaryVectorOfMask 6 9)) ∉ radical.space := by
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

private theorem top_original_code_9 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_9 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_9 (i : Fin 3) :
    topPermutation (orbitRows_code_9 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_9 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_9 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_9 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_10 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_10_0_1 :
    rowAction (orbitRows_code_10 0) (sectionMap (binaryVectorOfMask 6 10)) -
      rowAction (orbitRows_code_10 1) (sectionMap (binaryVectorOfMask 6 10)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_10_0_2 :
    rowAction (orbitRows_code_10 0) (sectionMap (binaryVectorOfMask 6 10)) -
      rowAction (orbitRows_code_10 2) (sectionMap (binaryVectorOfMask 6 10)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_10_1_2 :
    rowAction (orbitRows_code_10 1) (sectionMap (binaryVectorOfMask 6 10)) -
      rowAction (orbitRows_code_10 2) (sectionMap (binaryVectorOfMask 6 10)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_10 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_10 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_10 i) (sectionMap (binaryVectorOfMask 6 10)) -
      rowAction (orbitRows_code_10 j) (sectionMap (binaryVectorOfMask 6 10)) ∉ radical.space := by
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

private theorem top_original_code_10 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_10 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_10 (i : Fin 3) :
    topPermutation (orbitRows_code_10 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_10 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_10 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_10 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_11 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_11_0_1 :
    rowAction (orbitRows_code_11 0) (sectionMap (binaryVectorOfMask 6 11)) -
      rowAction (orbitRows_code_11 1) (sectionMap (binaryVectorOfMask 6 11)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_11_0_2 :
    rowAction (orbitRows_code_11 0) (sectionMap (binaryVectorOfMask 6 11)) -
      rowAction (orbitRows_code_11 2) (sectionMap (binaryVectorOfMask 6 11)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_11_1_2 :
    rowAction (orbitRows_code_11 1) (sectionMap (binaryVectorOfMask 6 11)) -
      rowAction (orbitRows_code_11 2) (sectionMap (binaryVectorOfMask 6 11)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_11 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_11 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_11 i) (sectionMap (binaryVectorOfMask 6 11)) -
      rowAction (orbitRows_code_11 j) (sectionMap (binaryVectorOfMask 6 11)) ∉ radical.space := by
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

private theorem top_original_code_11 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_11 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_11 (i : Fin 3) :
    topPermutation (orbitRows_code_11 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_11 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_11 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_11 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_12 : Fin 3 → Fin 256 := ![0,32,96]

private theorem sep_12_0_1 :
    rowAction (orbitRows_code_12 0) (sectionMap (binaryVectorOfMask 6 12)) -
      rowAction (orbitRows_code_12 1) (sectionMap (binaryVectorOfMask 6 12)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_12_0_2 :
    rowAction (orbitRows_code_12 0) (sectionMap (binaryVectorOfMask 6 12)) -
      rowAction (orbitRows_code_12 2) (sectionMap (binaryVectorOfMask 6 12)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_12_1_2 :
    rowAction (orbitRows_code_12 1) (sectionMap (binaryVectorOfMask 6 12)) -
      rowAction (orbitRows_code_12 2) (sectionMap (binaryVectorOfMask 6 12)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_12 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_12 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_12 i) (sectionMap (binaryVectorOfMask 6 12)) -
      rowAction (orbitRows_code_12 j) (sectionMap (binaryVectorOfMask 6 12)) ∉ radical.space := by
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

private theorem top_original_code_12 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_12 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_12 (i : Fin 3) :
    topPermutation (orbitRows_code_12 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_12 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_12 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_12 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_13 : Fin 3 → Fin 256 := ![0,32,96]

private theorem sep_13_0_1 :
    rowAction (orbitRows_code_13 0) (sectionMap (binaryVectorOfMask 6 13)) -
      rowAction (orbitRows_code_13 1) (sectionMap (binaryVectorOfMask 6 13)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_13_0_2 :
    rowAction (orbitRows_code_13 0) (sectionMap (binaryVectorOfMask 6 13)) -
      rowAction (orbitRows_code_13 2) (sectionMap (binaryVectorOfMask 6 13)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_13_1_2 :
    rowAction (orbitRows_code_13 1) (sectionMap (binaryVectorOfMask 6 13)) -
      rowAction (orbitRows_code_13 2) (sectionMap (binaryVectorOfMask 6 13)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_13 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_13 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_13 i) (sectionMap (binaryVectorOfMask 6 13)) -
      rowAction (orbitRows_code_13 j) (sectionMap (binaryVectorOfMask 6 13)) ∉ radical.space := by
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

private theorem top_original_code_13 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_13 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_13 (i : Fin 3) :
    topPermutation (orbitRows_code_13 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_13 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_13 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_13 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_14 : Fin 3 → Fin 256 := ![0,1,32]

private theorem sep_14_0_1 :
    rowAction (orbitRows_code_14 0) (sectionMap (binaryVectorOfMask 6 14)) -
      rowAction (orbitRows_code_14 1) (sectionMap (binaryVectorOfMask 6 14)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_14_0_2 :
    rowAction (orbitRows_code_14 0) (sectionMap (binaryVectorOfMask 6 14)) -
      rowAction (orbitRows_code_14 2) (sectionMap (binaryVectorOfMask 6 14)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_14_1_2 :
    rowAction (orbitRows_code_14 1) (sectionMap (binaryVectorOfMask 6 14)) -
      rowAction (orbitRows_code_14 2) (sectionMap (binaryVectorOfMask 6 14)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_14 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_14 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_14 i) (sectionMap (binaryVectorOfMask 6 14)) -
      rowAction (orbitRows_code_14 j) (sectionMap (binaryVectorOfMask 6 14)) ∉ radical.space := by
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

private theorem top_original_code_14 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_14 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_14 (i : Fin 3) :
    topPermutation (orbitRows_code_14 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_14 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_14 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_14 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_15 : Fin 3 → Fin 256 := ![0,1,32]

private theorem sep_15_0_1 :
    rowAction (orbitRows_code_15 0) (sectionMap (binaryVectorOfMask 6 15)) -
      rowAction (orbitRows_code_15 1) (sectionMap (binaryVectorOfMask 6 15)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_15_0_2 :
    rowAction (orbitRows_code_15 0) (sectionMap (binaryVectorOfMask 6 15)) -
      rowAction (orbitRows_code_15 2) (sectionMap (binaryVectorOfMask 6 15)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_15_1_2 :
    rowAction (orbitRows_code_15 1) (sectionMap (binaryVectorOfMask 6 15)) -
      rowAction (orbitRows_code_15 2) (sectionMap (binaryVectorOfMask 6 15)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_15 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_15 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_15 i) (sectionMap (binaryVectorOfMask 6 15)) -
      rowAction (orbitRows_code_15 j) (sectionMap (binaryVectorOfMask 6 15)) ∉ radical.space := by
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

private theorem top_original_code_15 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_15 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_15 (i : Fin 3) :
    topPermutation (orbitRows_code_15 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_15 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_15 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_15 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_16 : Fin 3 → Fin 256 := ![0,4,8]

private theorem sep_16_0_1 :
    rowAction (orbitRows_code_16 0) (sectionMap (binaryVectorOfMask 6 16)) -
      rowAction (orbitRows_code_16 1) (sectionMap (binaryVectorOfMask 6 16)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_16_0_2 :
    rowAction (orbitRows_code_16 0) (sectionMap (binaryVectorOfMask 6 16)) -
      rowAction (orbitRows_code_16 2) (sectionMap (binaryVectorOfMask 6 16)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_16_1_2 :
    rowAction (orbitRows_code_16 1) (sectionMap (binaryVectorOfMask 6 16)) -
      rowAction (orbitRows_code_16 2) (sectionMap (binaryVectorOfMask 6 16)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_16 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_16 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_16 i) (sectionMap (binaryVectorOfMask 6 16)) -
      rowAction (orbitRows_code_16 j) (sectionMap (binaryVectorOfMask 6 16)) ∉ radical.space := by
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

private theorem top_original_code_16 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_16 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_16 (i : Fin 3) :
    topPermutation (orbitRows_code_16 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_16 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_16 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_16 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_17 : Fin 3 → Fin 256 := ![0,4,8]

private theorem sep_17_0_1 :
    rowAction (orbitRows_code_17 0) (sectionMap (binaryVectorOfMask 6 17)) -
      rowAction (orbitRows_code_17 1) (sectionMap (binaryVectorOfMask 6 17)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_17_0_2 :
    rowAction (orbitRows_code_17 0) (sectionMap (binaryVectorOfMask 6 17)) -
      rowAction (orbitRows_code_17 2) (sectionMap (binaryVectorOfMask 6 17)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_17_1_2 :
    rowAction (orbitRows_code_17 1) (sectionMap (binaryVectorOfMask 6 17)) -
      rowAction (orbitRows_code_17 2) (sectionMap (binaryVectorOfMask 6 17)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_17 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_17 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_17 i) (sectionMap (binaryVectorOfMask 6 17)) -
      rowAction (orbitRows_code_17 j) (sectionMap (binaryVectorOfMask 6 17)) ∉ radical.space := by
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

private theorem top_original_code_17 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_17 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_17 (i : Fin 3) :
    topPermutation (orbitRows_code_17 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_17 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_17 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_17 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_18 : Fin 3 → Fin 256 := ![0,1,4]

private theorem sep_18_0_1 :
    rowAction (orbitRows_code_18 0) (sectionMap (binaryVectorOfMask 6 18)) -
      rowAction (orbitRows_code_18 1) (sectionMap (binaryVectorOfMask 6 18)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_18_0_2 :
    rowAction (orbitRows_code_18 0) (sectionMap (binaryVectorOfMask 6 18)) -
      rowAction (orbitRows_code_18 2) (sectionMap (binaryVectorOfMask 6 18)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_18_1_2 :
    rowAction (orbitRows_code_18 1) (sectionMap (binaryVectorOfMask 6 18)) -
      rowAction (orbitRows_code_18 2) (sectionMap (binaryVectorOfMask 6 18)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_18 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_18 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_18 i) (sectionMap (binaryVectorOfMask 6 18)) -
      rowAction (orbitRows_code_18 j) (sectionMap (binaryVectorOfMask 6 18)) ∉ radical.space := by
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

private theorem top_original_code_18 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_18 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_18 (i : Fin 3) :
    topPermutation (orbitRows_code_18 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_18 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_18 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_18 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_19 : Fin 3 → Fin 256 := ![0,1,4]

private theorem sep_19_0_1 :
    rowAction (orbitRows_code_19 0) (sectionMap (binaryVectorOfMask 6 19)) -
      rowAction (orbitRows_code_19 1) (sectionMap (binaryVectorOfMask 6 19)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_19_0_2 :
    rowAction (orbitRows_code_19 0) (sectionMap (binaryVectorOfMask 6 19)) -
      rowAction (orbitRows_code_19 2) (sectionMap (binaryVectorOfMask 6 19)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_19_1_2 :
    rowAction (orbitRows_code_19 1) (sectionMap (binaryVectorOfMask 6 19)) -
      rowAction (orbitRows_code_19 2) (sectionMap (binaryVectorOfMask 6 19)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_19 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_19 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_19 i) (sectionMap (binaryVectorOfMask 6 19)) -
      rowAction (orbitRows_code_19 j) (sectionMap (binaryVectorOfMask 6 19)) ∉ radical.space := by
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

private theorem top_original_code_19 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_19 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_19 (i : Fin 3) :
    topPermutation (orbitRows_code_19 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_19 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_19 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_19 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_20 : Fin 3 → Fin 256 := ![0,1,4]

private theorem sep_20_0_1 :
    rowAction (orbitRows_code_20 0) (sectionMap (binaryVectorOfMask 6 20)) -
      rowAction (orbitRows_code_20 1) (sectionMap (binaryVectorOfMask 6 20)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_20_0_2 :
    rowAction (orbitRows_code_20 0) (sectionMap (binaryVectorOfMask 6 20)) -
      rowAction (orbitRows_code_20 2) (sectionMap (binaryVectorOfMask 6 20)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_20_1_2 :
    rowAction (orbitRows_code_20 1) (sectionMap (binaryVectorOfMask 6 20)) -
      rowAction (orbitRows_code_20 2) (sectionMap (binaryVectorOfMask 6 20)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_20 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_20 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_20 i) (sectionMap (binaryVectorOfMask 6 20)) -
      rowAction (orbitRows_code_20 j) (sectionMap (binaryVectorOfMask 6 20)) ∉ radical.space := by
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

private theorem top_original_code_20 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_20 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_20 (i : Fin 3) :
    topPermutation (orbitRows_code_20 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_20 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_20 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_20 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_21 : Fin 3 → Fin 256 := ![0,1,4]

private theorem sep_21_0_1 :
    rowAction (orbitRows_code_21 0) (sectionMap (binaryVectorOfMask 6 21)) -
      rowAction (orbitRows_code_21 1) (sectionMap (binaryVectorOfMask 6 21)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_21_0_2 :
    rowAction (orbitRows_code_21 0) (sectionMap (binaryVectorOfMask 6 21)) -
      rowAction (orbitRows_code_21 2) (sectionMap (binaryVectorOfMask 6 21)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_21_1_2 :
    rowAction (orbitRows_code_21 1) (sectionMap (binaryVectorOfMask 6 21)) -
      rowAction (orbitRows_code_21 2) (sectionMap (binaryVectorOfMask 6 21)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_21 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_21 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_21 i) (sectionMap (binaryVectorOfMask 6 21)) -
      rowAction (orbitRows_code_21 j) (sectionMap (binaryVectorOfMask 6 21)) ∉ radical.space := by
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

private theorem top_original_code_21 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_21 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_21 (i : Fin 3) :
    topPermutation (orbitRows_code_21 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_21 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_21 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_21 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_22 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_22_0_1 :
    rowAction (orbitRows_code_22 0) (sectionMap (binaryVectorOfMask 6 22)) -
      rowAction (orbitRows_code_22 1) (sectionMap (binaryVectorOfMask 6 22)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_22_0_2 :
    rowAction (orbitRows_code_22 0) (sectionMap (binaryVectorOfMask 6 22)) -
      rowAction (orbitRows_code_22 2) (sectionMap (binaryVectorOfMask 6 22)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_22_1_2 :
    rowAction (orbitRows_code_22 1) (sectionMap (binaryVectorOfMask 6 22)) -
      rowAction (orbitRows_code_22 2) (sectionMap (binaryVectorOfMask 6 22)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_22 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_22 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_22 i) (sectionMap (binaryVectorOfMask 6 22)) -
      rowAction (orbitRows_code_22 j) (sectionMap (binaryVectorOfMask 6 22)) ∉ radical.space := by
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

private theorem top_original_code_22 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_22 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_22 (i : Fin 3) :
    topPermutation (orbitRows_code_22 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_22 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_22 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_22 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_23 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_23_0_1 :
    rowAction (orbitRows_code_23 0) (sectionMap (binaryVectorOfMask 6 23)) -
      rowAction (orbitRows_code_23 1) (sectionMap (binaryVectorOfMask 6 23)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_23_0_2 :
    rowAction (orbitRows_code_23 0) (sectionMap (binaryVectorOfMask 6 23)) -
      rowAction (orbitRows_code_23 2) (sectionMap (binaryVectorOfMask 6 23)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_23_1_2 :
    rowAction (orbitRows_code_23 1) (sectionMap (binaryVectorOfMask 6 23)) -
      rowAction (orbitRows_code_23 2) (sectionMap (binaryVectorOfMask 6 23)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_23 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_23 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_23 i) (sectionMap (binaryVectorOfMask 6 23)) -
      rowAction (orbitRows_code_23 j) (sectionMap (binaryVectorOfMask 6 23)) ∉ radical.space := by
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

private theorem top_original_code_23 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_23 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_23 (i : Fin 3) :
    topPermutation (orbitRows_code_23 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_23 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_23 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_23 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_24 : Fin 3 → Fin 256 := ![0,1,4]

private theorem sep_24_0_1 :
    rowAction (orbitRows_code_24 0) (sectionMap (binaryVectorOfMask 6 24)) -
      rowAction (orbitRows_code_24 1) (sectionMap (binaryVectorOfMask 6 24)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_24_0_2 :
    rowAction (orbitRows_code_24 0) (sectionMap (binaryVectorOfMask 6 24)) -
      rowAction (orbitRows_code_24 2) (sectionMap (binaryVectorOfMask 6 24)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_24_1_2 :
    rowAction (orbitRows_code_24 1) (sectionMap (binaryVectorOfMask 6 24)) -
      rowAction (orbitRows_code_24 2) (sectionMap (binaryVectorOfMask 6 24)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_24 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_24 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_24 i) (sectionMap (binaryVectorOfMask 6 24)) -
      rowAction (orbitRows_code_24 j) (sectionMap (binaryVectorOfMask 6 24)) ∉ radical.space := by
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

private theorem top_original_code_24 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_24 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_24 (i : Fin 3) :
    topPermutation (orbitRows_code_24 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_24 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_24 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_24 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_25 : Fin 3 → Fin 256 := ![0,1,4]

private theorem sep_25_0_1 :
    rowAction (orbitRows_code_25 0) (sectionMap (binaryVectorOfMask 6 25)) -
      rowAction (orbitRows_code_25 1) (sectionMap (binaryVectorOfMask 6 25)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_25_0_2 :
    rowAction (orbitRows_code_25 0) (sectionMap (binaryVectorOfMask 6 25)) -
      rowAction (orbitRows_code_25 2) (sectionMap (binaryVectorOfMask 6 25)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_25_1_2 :
    rowAction (orbitRows_code_25 1) (sectionMap (binaryVectorOfMask 6 25)) -
      rowAction (orbitRows_code_25 2) (sectionMap (binaryVectorOfMask 6 25)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_25 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_25 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_25 i) (sectionMap (binaryVectorOfMask 6 25)) -
      rowAction (orbitRows_code_25 j) (sectionMap (binaryVectorOfMask 6 25)) ∉ radical.space := by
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

private theorem top_original_code_25 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_25 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_25 (i : Fin 3) :
    topPermutation (orbitRows_code_25 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_25 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_25 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_25 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_26 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_26_0_1 :
    rowAction (orbitRows_code_26 0) (sectionMap (binaryVectorOfMask 6 26)) -
      rowAction (orbitRows_code_26 1) (sectionMap (binaryVectorOfMask 6 26)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_26_0_2 :
    rowAction (orbitRows_code_26 0) (sectionMap (binaryVectorOfMask 6 26)) -
      rowAction (orbitRows_code_26 2) (sectionMap (binaryVectorOfMask 6 26)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_26_1_2 :
    rowAction (orbitRows_code_26 1) (sectionMap (binaryVectorOfMask 6 26)) -
      rowAction (orbitRows_code_26 2) (sectionMap (binaryVectorOfMask 6 26)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_26 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_26 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_26 i) (sectionMap (binaryVectorOfMask 6 26)) -
      rowAction (orbitRows_code_26 j) (sectionMap (binaryVectorOfMask 6 26)) ∉ radical.space := by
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

private theorem top_original_code_26 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_26 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_26 (i : Fin 3) :
    topPermutation (orbitRows_code_26 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_26 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_26 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_26 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_27 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_27_0_1 :
    rowAction (orbitRows_code_27 0) (sectionMap (binaryVectorOfMask 6 27)) -
      rowAction (orbitRows_code_27 1) (sectionMap (binaryVectorOfMask 6 27)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_27_0_2 :
    rowAction (orbitRows_code_27 0) (sectionMap (binaryVectorOfMask 6 27)) -
      rowAction (orbitRows_code_27 2) (sectionMap (binaryVectorOfMask 6 27)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_27_1_2 :
    rowAction (orbitRows_code_27 1) (sectionMap (binaryVectorOfMask 6 27)) -
      rowAction (orbitRows_code_27 2) (sectionMap (binaryVectorOfMask 6 27)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_27 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_27 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_27 i) (sectionMap (binaryVectorOfMask 6 27)) -
      rowAction (orbitRows_code_27 j) (sectionMap (binaryVectorOfMask 6 27)) ∉ radical.space := by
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

private theorem top_original_code_27 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_27 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_27 (i : Fin 3) :
    topPermutation (orbitRows_code_27 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_27 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_27 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_27 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_28 : Fin 3 → Fin 256 := ![0,4,8]

private theorem sep_28_0_1 :
    rowAction (orbitRows_code_28 0) (sectionMap (binaryVectorOfMask 6 28)) -
      rowAction (orbitRows_code_28 1) (sectionMap (binaryVectorOfMask 6 28)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_28_0_2 :
    rowAction (orbitRows_code_28 0) (sectionMap (binaryVectorOfMask 6 28)) -
      rowAction (orbitRows_code_28 2) (sectionMap (binaryVectorOfMask 6 28)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_28_1_2 :
    rowAction (orbitRows_code_28 1) (sectionMap (binaryVectorOfMask 6 28)) -
      rowAction (orbitRows_code_28 2) (sectionMap (binaryVectorOfMask 6 28)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_28 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_28 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_28 i) (sectionMap (binaryVectorOfMask 6 28)) -
      rowAction (orbitRows_code_28 j) (sectionMap (binaryVectorOfMask 6 28)) ∉ radical.space := by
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

private theorem top_original_code_28 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_28 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_28 (i : Fin 3) :
    topPermutation (orbitRows_code_28 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_28 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_28 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_28 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_29 : Fin 3 → Fin 256 := ![0,4,8]

private theorem sep_29_0_1 :
    rowAction (orbitRows_code_29 0) (sectionMap (binaryVectorOfMask 6 29)) -
      rowAction (orbitRows_code_29 1) (sectionMap (binaryVectorOfMask 6 29)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_29_0_2 :
    rowAction (orbitRows_code_29 0) (sectionMap (binaryVectorOfMask 6 29)) -
      rowAction (orbitRows_code_29 2) (sectionMap (binaryVectorOfMask 6 29)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_29_1_2 :
    rowAction (orbitRows_code_29 1) (sectionMap (binaryVectorOfMask 6 29)) -
      rowAction (orbitRows_code_29 2) (sectionMap (binaryVectorOfMask 6 29)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_29 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_29 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_29 i) (sectionMap (binaryVectorOfMask 6 29)) -
      rowAction (orbitRows_code_29 j) (sectionMap (binaryVectorOfMask 6 29)) ∉ radical.space := by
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

private theorem top_original_code_29 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_29 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_29 (i : Fin 3) :
    topPermutation (orbitRows_code_29 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_29 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_29 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_29 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_30 : Fin 3 → Fin 256 := ![0,1,4]

private theorem sep_30_0_1 :
    rowAction (orbitRows_code_30 0) (sectionMap (binaryVectorOfMask 6 30)) -
      rowAction (orbitRows_code_30 1) (sectionMap (binaryVectorOfMask 6 30)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_30_0_2 :
    rowAction (orbitRows_code_30 0) (sectionMap (binaryVectorOfMask 6 30)) -
      rowAction (orbitRows_code_30 2) (sectionMap (binaryVectorOfMask 6 30)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_30_1_2 :
    rowAction (orbitRows_code_30 1) (sectionMap (binaryVectorOfMask 6 30)) -
      rowAction (orbitRows_code_30 2) (sectionMap (binaryVectorOfMask 6 30)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_30 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_30 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_30 i) (sectionMap (binaryVectorOfMask 6 30)) -
      rowAction (orbitRows_code_30 j) (sectionMap (binaryVectorOfMask 6 30)) ∉ radical.space := by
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

private theorem top_original_code_30 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_30 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_30 (i : Fin 3) :
    topPermutation (orbitRows_code_30 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_30 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_30 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_30 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_31 : Fin 3 → Fin 256 := ![0,1,4]

private theorem sep_31_0_1 :
    rowAction (orbitRows_code_31 0) (sectionMap (binaryVectorOfMask 6 31)) -
      rowAction (orbitRows_code_31 1) (sectionMap (binaryVectorOfMask 6 31)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_31_0_2 :
    rowAction (orbitRows_code_31 0) (sectionMap (binaryVectorOfMask 6 31)) -
      rowAction (orbitRows_code_31 2) (sectionMap (binaryVectorOfMask 6 31)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_31_1_2 :
    rowAction (orbitRows_code_31 1) (sectionMap (binaryVectorOfMask 6 31)) -
      rowAction (orbitRows_code_31 2) (sectionMap (binaryVectorOfMask 6 31)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_31 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_31 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_31 i) (sectionMap (binaryVectorOfMask 6 31)) -
      rowAction (orbitRows_code_31 j) (sectionMap (binaryVectorOfMask 6 31)) ∉ radical.space := by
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

private theorem top_original_code_31 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_31 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_31 (i : Fin 3) :
    topPermutation (orbitRows_code_31 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_31 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_31 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_31 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_32 : Fin 3 → Fin 256 := ![0,2,8]

private theorem sep_32_0_1 :
    rowAction (orbitRows_code_32 0) (sectionMap (binaryVectorOfMask 6 32)) -
      rowAction (orbitRows_code_32 1) (sectionMap (binaryVectorOfMask 6 32)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_32_0_2 :
    rowAction (orbitRows_code_32 0) (sectionMap (binaryVectorOfMask 6 32)) -
      rowAction (orbitRows_code_32 2) (sectionMap (binaryVectorOfMask 6 32)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_32_1_2 :
    rowAction (orbitRows_code_32 1) (sectionMap (binaryVectorOfMask 6 32)) -
      rowAction (orbitRows_code_32 2) (sectionMap (binaryVectorOfMask 6 32)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_32 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_32 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_32 i) (sectionMap (binaryVectorOfMask 6 32)) -
      rowAction (orbitRows_code_32 j) (sectionMap (binaryVectorOfMask 6 32)) ∉ radical.space := by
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

private theorem top_original_code_32 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_32 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_32 (i : Fin 3) :
    topPermutation (orbitRows_code_32 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_32 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_32 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_32 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_33 : Fin 3 → Fin 256 := ![0,2,8]

private theorem sep_33_0_1 :
    rowAction (orbitRows_code_33 0) (sectionMap (binaryVectorOfMask 6 33)) -
      rowAction (orbitRows_code_33 1) (sectionMap (binaryVectorOfMask 6 33)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_33_0_2 :
    rowAction (orbitRows_code_33 0) (sectionMap (binaryVectorOfMask 6 33)) -
      rowAction (orbitRows_code_33 2) (sectionMap (binaryVectorOfMask 6 33)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_33_1_2 :
    rowAction (orbitRows_code_33 1) (sectionMap (binaryVectorOfMask 6 33)) -
      rowAction (orbitRows_code_33 2) (sectionMap (binaryVectorOfMask 6 33)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_33 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_33 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_33 i) (sectionMap (binaryVectorOfMask 6 33)) -
      rowAction (orbitRows_code_33 j) (sectionMap (binaryVectorOfMask 6 33)) ∉ radical.space := by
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

private theorem top_original_code_33 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_33 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_33 (i : Fin 3) :
    topPermutation (orbitRows_code_33 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_33 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_33 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_33 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_34 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_34_0_1 :
    rowAction (orbitRows_code_34 0) (sectionMap (binaryVectorOfMask 6 34)) -
      rowAction (orbitRows_code_34 1) (sectionMap (binaryVectorOfMask 6 34)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_34_0_2 :
    rowAction (orbitRows_code_34 0) (sectionMap (binaryVectorOfMask 6 34)) -
      rowAction (orbitRows_code_34 2) (sectionMap (binaryVectorOfMask 6 34)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_34_1_2 :
    rowAction (orbitRows_code_34 1) (sectionMap (binaryVectorOfMask 6 34)) -
      rowAction (orbitRows_code_34 2) (sectionMap (binaryVectorOfMask 6 34)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_34 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_34 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_34 i) (sectionMap (binaryVectorOfMask 6 34)) -
      rowAction (orbitRows_code_34 j) (sectionMap (binaryVectorOfMask 6 34)) ∉ radical.space := by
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

private theorem top_original_code_34 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_34 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_34 (i : Fin 3) :
    topPermutation (orbitRows_code_34 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_34 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_34 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_34 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_35 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_35_0_1 :
    rowAction (orbitRows_code_35 0) (sectionMap (binaryVectorOfMask 6 35)) -
      rowAction (orbitRows_code_35 1) (sectionMap (binaryVectorOfMask 6 35)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_35_0_2 :
    rowAction (orbitRows_code_35 0) (sectionMap (binaryVectorOfMask 6 35)) -
      rowAction (orbitRows_code_35 2) (sectionMap (binaryVectorOfMask 6 35)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_35_1_2 :
    rowAction (orbitRows_code_35 1) (sectionMap (binaryVectorOfMask 6 35)) -
      rowAction (orbitRows_code_35 2) (sectionMap (binaryVectorOfMask 6 35)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_35 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_35 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_35 i) (sectionMap (binaryVectorOfMask 6 35)) -
      rowAction (orbitRows_code_35 j) (sectionMap (binaryVectorOfMask 6 35)) ∉ radical.space := by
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

private theorem top_original_code_35 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_35 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_35 (i : Fin 3) :
    topPermutation (orbitRows_code_35 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_35 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_35 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_35 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_36 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_36_0_1 :
    rowAction (orbitRows_code_36 0) (sectionMap (binaryVectorOfMask 6 36)) -
      rowAction (orbitRows_code_36 1) (sectionMap (binaryVectorOfMask 6 36)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_36_0_2 :
    rowAction (orbitRows_code_36 0) (sectionMap (binaryVectorOfMask 6 36)) -
      rowAction (orbitRows_code_36 2) (sectionMap (binaryVectorOfMask 6 36)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_36_1_2 :
    rowAction (orbitRows_code_36 1) (sectionMap (binaryVectorOfMask 6 36)) -
      rowAction (orbitRows_code_36 2) (sectionMap (binaryVectorOfMask 6 36)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_36 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_36 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_36 i) (sectionMap (binaryVectorOfMask 6 36)) -
      rowAction (orbitRows_code_36 j) (sectionMap (binaryVectorOfMask 6 36)) ∉ radical.space := by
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

private theorem top_original_code_36 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_36 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_36 (i : Fin 3) :
    topPermutation (orbitRows_code_36 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_36 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_36 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_36 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_37 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_37_0_1 :
    rowAction (orbitRows_code_37 0) (sectionMap (binaryVectorOfMask 6 37)) -
      rowAction (orbitRows_code_37 1) (sectionMap (binaryVectorOfMask 6 37)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_37_0_2 :
    rowAction (orbitRows_code_37 0) (sectionMap (binaryVectorOfMask 6 37)) -
      rowAction (orbitRows_code_37 2) (sectionMap (binaryVectorOfMask 6 37)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_37_1_2 :
    rowAction (orbitRows_code_37 1) (sectionMap (binaryVectorOfMask 6 37)) -
      rowAction (orbitRows_code_37 2) (sectionMap (binaryVectorOfMask 6 37)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_37 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_37 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_37 i) (sectionMap (binaryVectorOfMask 6 37)) -
      rowAction (orbitRows_code_37 j) (sectionMap (binaryVectorOfMask 6 37)) ∉ radical.space := by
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

private theorem top_original_code_37 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_37 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_37 (i : Fin 3) :
    topPermutation (orbitRows_code_37 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_37 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_37 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_37 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_38 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_38_0_1 :
    rowAction (orbitRows_code_38 0) (sectionMap (binaryVectorOfMask 6 38)) -
      rowAction (orbitRows_code_38 1) (sectionMap (binaryVectorOfMask 6 38)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_38_0_2 :
    rowAction (orbitRows_code_38 0) (sectionMap (binaryVectorOfMask 6 38)) -
      rowAction (orbitRows_code_38 2) (sectionMap (binaryVectorOfMask 6 38)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_38_1_2 :
    rowAction (orbitRows_code_38 1) (sectionMap (binaryVectorOfMask 6 38)) -
      rowAction (orbitRows_code_38 2) (sectionMap (binaryVectorOfMask 6 38)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_38 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_38 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_38 i) (sectionMap (binaryVectorOfMask 6 38)) -
      rowAction (orbitRows_code_38 j) (sectionMap (binaryVectorOfMask 6 38)) ∉ radical.space := by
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

private theorem top_original_code_38 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_38 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_38 (i : Fin 3) :
    topPermutation (orbitRows_code_38 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_38 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_38 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_38 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_39 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_39_0_1 :
    rowAction (orbitRows_code_39 0) (sectionMap (binaryVectorOfMask 6 39)) -
      rowAction (orbitRows_code_39 1) (sectionMap (binaryVectorOfMask 6 39)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_39_0_2 :
    rowAction (orbitRows_code_39 0) (sectionMap (binaryVectorOfMask 6 39)) -
      rowAction (orbitRows_code_39 2) (sectionMap (binaryVectorOfMask 6 39)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_39_1_2 :
    rowAction (orbitRows_code_39 1) (sectionMap (binaryVectorOfMask 6 39)) -
      rowAction (orbitRows_code_39 2) (sectionMap (binaryVectorOfMask 6 39)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_39 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_39 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_39 i) (sectionMap (binaryVectorOfMask 6 39)) -
      rowAction (orbitRows_code_39 j) (sectionMap (binaryVectorOfMask 6 39)) ∉ radical.space := by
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

private theorem top_original_code_39 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_39 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_39 (i : Fin 3) :
    topPermutation (orbitRows_code_39 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_39 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_39 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_39 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_40 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_40_0_1 :
    rowAction (orbitRows_code_40 0) (sectionMap (binaryVectorOfMask 6 40)) -
      rowAction (orbitRows_code_40 1) (sectionMap (binaryVectorOfMask 6 40)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_40_0_2 :
    rowAction (orbitRows_code_40 0) (sectionMap (binaryVectorOfMask 6 40)) -
      rowAction (orbitRows_code_40 2) (sectionMap (binaryVectorOfMask 6 40)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_40_1_2 :
    rowAction (orbitRows_code_40 1) (sectionMap (binaryVectorOfMask 6 40)) -
      rowAction (orbitRows_code_40 2) (sectionMap (binaryVectorOfMask 6 40)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_40 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_40 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_40 i) (sectionMap (binaryVectorOfMask 6 40)) -
      rowAction (orbitRows_code_40 j) (sectionMap (binaryVectorOfMask 6 40)) ∉ radical.space := by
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

private theorem top_original_code_40 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_40 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_40 (i : Fin 3) :
    topPermutation (orbitRows_code_40 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_40 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_40 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_40 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_41 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_41_0_1 :
    rowAction (orbitRows_code_41 0) (sectionMap (binaryVectorOfMask 6 41)) -
      rowAction (orbitRows_code_41 1) (sectionMap (binaryVectorOfMask 6 41)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_41_0_2 :
    rowAction (orbitRows_code_41 0) (sectionMap (binaryVectorOfMask 6 41)) -
      rowAction (orbitRows_code_41 2) (sectionMap (binaryVectorOfMask 6 41)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_41_1_2 :
    rowAction (orbitRows_code_41 1) (sectionMap (binaryVectorOfMask 6 41)) -
      rowAction (orbitRows_code_41 2) (sectionMap (binaryVectorOfMask 6 41)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_41 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_41 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_41 i) (sectionMap (binaryVectorOfMask 6 41)) -
      rowAction (orbitRows_code_41 j) (sectionMap (binaryVectorOfMask 6 41)) ∉ radical.space := by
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

private theorem top_original_code_41 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_41 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_41 (i : Fin 3) :
    topPermutation (orbitRows_code_41 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_41 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_41 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_41 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_42 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_42_0_1 :
    rowAction (orbitRows_code_42 0) (sectionMap (binaryVectorOfMask 6 42)) -
      rowAction (orbitRows_code_42 1) (sectionMap (binaryVectorOfMask 6 42)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_42_0_2 :
    rowAction (orbitRows_code_42 0) (sectionMap (binaryVectorOfMask 6 42)) -
      rowAction (orbitRows_code_42 2) (sectionMap (binaryVectorOfMask 6 42)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_42_1_2 :
    rowAction (orbitRows_code_42 1) (sectionMap (binaryVectorOfMask 6 42)) -
      rowAction (orbitRows_code_42 2) (sectionMap (binaryVectorOfMask 6 42)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_42 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_42 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_42 i) (sectionMap (binaryVectorOfMask 6 42)) -
      rowAction (orbitRows_code_42 j) (sectionMap (binaryVectorOfMask 6 42)) ∉ radical.space := by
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

private theorem top_original_code_42 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_42 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_42 (i : Fin 3) :
    topPermutation (orbitRows_code_42 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_42 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_42 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_42 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_43 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_43_0_1 :
    rowAction (orbitRows_code_43 0) (sectionMap (binaryVectorOfMask 6 43)) -
      rowAction (orbitRows_code_43 1) (sectionMap (binaryVectorOfMask 6 43)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_43_0_2 :
    rowAction (orbitRows_code_43 0) (sectionMap (binaryVectorOfMask 6 43)) -
      rowAction (orbitRows_code_43 2) (sectionMap (binaryVectorOfMask 6 43)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_43_1_2 :
    rowAction (orbitRows_code_43 1) (sectionMap (binaryVectorOfMask 6 43)) -
      rowAction (orbitRows_code_43 2) (sectionMap (binaryVectorOfMask 6 43)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_43 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_43 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_43 i) (sectionMap (binaryVectorOfMask 6 43)) -
      rowAction (orbitRows_code_43 j) (sectionMap (binaryVectorOfMask 6 43)) ∉ radical.space := by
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

private theorem top_original_code_43 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_43 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_43 (i : Fin 3) :
    topPermutation (orbitRows_code_43 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_43 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_43 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_43 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_44 : Fin 3 → Fin 256 := ![0,2,8]

private theorem sep_44_0_1 :
    rowAction (orbitRows_code_44 0) (sectionMap (binaryVectorOfMask 6 44)) -
      rowAction (orbitRows_code_44 1) (sectionMap (binaryVectorOfMask 6 44)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_44_0_2 :
    rowAction (orbitRows_code_44 0) (sectionMap (binaryVectorOfMask 6 44)) -
      rowAction (orbitRows_code_44 2) (sectionMap (binaryVectorOfMask 6 44)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_44_1_2 :
    rowAction (orbitRows_code_44 1) (sectionMap (binaryVectorOfMask 6 44)) -
      rowAction (orbitRows_code_44 2) (sectionMap (binaryVectorOfMask 6 44)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_44 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_44 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_44 i) (sectionMap (binaryVectorOfMask 6 44)) -
      rowAction (orbitRows_code_44 j) (sectionMap (binaryVectorOfMask 6 44)) ∉ radical.space := by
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

private theorem top_original_code_44 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_44 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_44 (i : Fin 3) :
    topPermutation (orbitRows_code_44 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_44 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_44 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_44 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_45 : Fin 3 → Fin 256 := ![0,2,8]

private theorem sep_45_0_1 :
    rowAction (orbitRows_code_45 0) (sectionMap (binaryVectorOfMask 6 45)) -
      rowAction (orbitRows_code_45 1) (sectionMap (binaryVectorOfMask 6 45)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_45_0_2 :
    rowAction (orbitRows_code_45 0) (sectionMap (binaryVectorOfMask 6 45)) -
      rowAction (orbitRows_code_45 2) (sectionMap (binaryVectorOfMask 6 45)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_45_1_2 :
    rowAction (orbitRows_code_45 1) (sectionMap (binaryVectorOfMask 6 45)) -
      rowAction (orbitRows_code_45 2) (sectionMap (binaryVectorOfMask 6 45)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_45 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_45 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_45 i) (sectionMap (binaryVectorOfMask 6 45)) -
      rowAction (orbitRows_code_45 j) (sectionMap (binaryVectorOfMask 6 45)) ∉ radical.space := by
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

private theorem top_original_code_45 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_45 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_45 (i : Fin 3) :
    topPermutation (orbitRows_code_45 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_45 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_45 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_45 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_46 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_46_0_1 :
    rowAction (orbitRows_code_46 0) (sectionMap (binaryVectorOfMask 6 46)) -
      rowAction (orbitRows_code_46 1) (sectionMap (binaryVectorOfMask 6 46)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_46_0_2 :
    rowAction (orbitRows_code_46 0) (sectionMap (binaryVectorOfMask 6 46)) -
      rowAction (orbitRows_code_46 2) (sectionMap (binaryVectorOfMask 6 46)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_46_1_2 :
    rowAction (orbitRows_code_46 1) (sectionMap (binaryVectorOfMask 6 46)) -
      rowAction (orbitRows_code_46 2) (sectionMap (binaryVectorOfMask 6 46)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_46 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_46 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_46 i) (sectionMap (binaryVectorOfMask 6 46)) -
      rowAction (orbitRows_code_46 j) (sectionMap (binaryVectorOfMask 6 46)) ∉ radical.space := by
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

private theorem top_original_code_46 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_46 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_46 (i : Fin 3) :
    topPermutation (orbitRows_code_46 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_46 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_46 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_46 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_47 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_47_0_1 :
    rowAction (orbitRows_code_47 0) (sectionMap (binaryVectorOfMask 6 47)) -
      rowAction (orbitRows_code_47 1) (sectionMap (binaryVectorOfMask 6 47)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_47_0_2 :
    rowAction (orbitRows_code_47 0) (sectionMap (binaryVectorOfMask 6 47)) -
      rowAction (orbitRows_code_47 2) (sectionMap (binaryVectorOfMask 6 47)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_47_1_2 :
    rowAction (orbitRows_code_47 1) (sectionMap (binaryVectorOfMask 6 47)) -
      rowAction (orbitRows_code_47 2) (sectionMap (binaryVectorOfMask 6 47)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_47 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_47 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_47 i) (sectionMap (binaryVectorOfMask 6 47)) -
      rowAction (orbitRows_code_47 j) (sectionMap (binaryVectorOfMask 6 47)) ∉ radical.space := by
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

private theorem top_original_code_47 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_47 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_47 (i : Fin 3) :
    topPermutation (orbitRows_code_47 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_47 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_47 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_47 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_48 : Fin 3 → Fin 256 := ![0,2,4]

private theorem sep_48_0_1 :
    rowAction (orbitRows_code_48 0) (sectionMap (binaryVectorOfMask 6 48)) -
      rowAction (orbitRows_code_48 1) (sectionMap (binaryVectorOfMask 6 48)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_48_0_2 :
    rowAction (orbitRows_code_48 0) (sectionMap (binaryVectorOfMask 6 48)) -
      rowAction (orbitRows_code_48 2) (sectionMap (binaryVectorOfMask 6 48)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_48_1_2 :
    rowAction (orbitRows_code_48 1) (sectionMap (binaryVectorOfMask 6 48)) -
      rowAction (orbitRows_code_48 2) (sectionMap (binaryVectorOfMask 6 48)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_48 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_48 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_48 i) (sectionMap (binaryVectorOfMask 6 48)) -
      rowAction (orbitRows_code_48 j) (sectionMap (binaryVectorOfMask 6 48)) ∉ radical.space := by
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

private theorem top_original_code_48 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_48 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_48 (i : Fin 3) :
    topPermutation (orbitRows_code_48 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_48 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_48 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_48 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_49 : Fin 3 → Fin 256 := ![0,2,4]

private theorem sep_49_0_1 :
    rowAction (orbitRows_code_49 0) (sectionMap (binaryVectorOfMask 6 49)) -
      rowAction (orbitRows_code_49 1) (sectionMap (binaryVectorOfMask 6 49)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_49_0_2 :
    rowAction (orbitRows_code_49 0) (sectionMap (binaryVectorOfMask 6 49)) -
      rowAction (orbitRows_code_49 2) (sectionMap (binaryVectorOfMask 6 49)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_49_1_2 :
    rowAction (orbitRows_code_49 1) (sectionMap (binaryVectorOfMask 6 49)) -
      rowAction (orbitRows_code_49 2) (sectionMap (binaryVectorOfMask 6 49)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_49 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_49 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_49 i) (sectionMap (binaryVectorOfMask 6 49)) -
      rowAction (orbitRows_code_49 j) (sectionMap (binaryVectorOfMask 6 49)) ∉ radical.space := by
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

private theorem top_original_code_49 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_49 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_49 (i : Fin 3) :
    topPermutation (orbitRows_code_49 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_49 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_49 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_49 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_50 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_50_0_1 :
    rowAction (orbitRows_code_50 0) (sectionMap (binaryVectorOfMask 6 50)) -
      rowAction (orbitRows_code_50 1) (sectionMap (binaryVectorOfMask 6 50)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_50_0_2 :
    rowAction (orbitRows_code_50 0) (sectionMap (binaryVectorOfMask 6 50)) -
      rowAction (orbitRows_code_50 2) (sectionMap (binaryVectorOfMask 6 50)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_50_1_2 :
    rowAction (orbitRows_code_50 1) (sectionMap (binaryVectorOfMask 6 50)) -
      rowAction (orbitRows_code_50 2) (sectionMap (binaryVectorOfMask 6 50)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_50 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_50 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_50 i) (sectionMap (binaryVectorOfMask 6 50)) -
      rowAction (orbitRows_code_50 j) (sectionMap (binaryVectorOfMask 6 50)) ∉ radical.space := by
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

private theorem top_original_code_50 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_50 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_50 (i : Fin 3) :
    topPermutation (orbitRows_code_50 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_50 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_50 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_50 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_51 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_51_0_1 :
    rowAction (orbitRows_code_51 0) (sectionMap (binaryVectorOfMask 6 51)) -
      rowAction (orbitRows_code_51 1) (sectionMap (binaryVectorOfMask 6 51)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_51_0_2 :
    rowAction (orbitRows_code_51 0) (sectionMap (binaryVectorOfMask 6 51)) -
      rowAction (orbitRows_code_51 2) (sectionMap (binaryVectorOfMask 6 51)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_51_1_2 :
    rowAction (orbitRows_code_51 1) (sectionMap (binaryVectorOfMask 6 51)) -
      rowAction (orbitRows_code_51 2) (sectionMap (binaryVectorOfMask 6 51)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_51 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_51 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_51 i) (sectionMap (binaryVectorOfMask 6 51)) -
      rowAction (orbitRows_code_51 j) (sectionMap (binaryVectorOfMask 6 51)) ∉ radical.space := by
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

private theorem top_original_code_51 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_51 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_51 (i : Fin 3) :
    topPermutation (orbitRows_code_51 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_51 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_51 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_51 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_52 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_52_0_1 :
    rowAction (orbitRows_code_52 0) (sectionMap (binaryVectorOfMask 6 52)) -
      rowAction (orbitRows_code_52 1) (sectionMap (binaryVectorOfMask 6 52)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_52_0_2 :
    rowAction (orbitRows_code_52 0) (sectionMap (binaryVectorOfMask 6 52)) -
      rowAction (orbitRows_code_52 2) (sectionMap (binaryVectorOfMask 6 52)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_52_1_2 :
    rowAction (orbitRows_code_52 1) (sectionMap (binaryVectorOfMask 6 52)) -
      rowAction (orbitRows_code_52 2) (sectionMap (binaryVectorOfMask 6 52)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_52 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_52 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_52 i) (sectionMap (binaryVectorOfMask 6 52)) -
      rowAction (orbitRows_code_52 j) (sectionMap (binaryVectorOfMask 6 52)) ∉ radical.space := by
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

private theorem top_original_code_52 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_52 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_52 (i : Fin 3) :
    topPermutation (orbitRows_code_52 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_52 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_52 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_52 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_53 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_53_0_1 :
    rowAction (orbitRows_code_53 0) (sectionMap (binaryVectorOfMask 6 53)) -
      rowAction (orbitRows_code_53 1) (sectionMap (binaryVectorOfMask 6 53)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_53_0_2 :
    rowAction (orbitRows_code_53 0) (sectionMap (binaryVectorOfMask 6 53)) -
      rowAction (orbitRows_code_53 2) (sectionMap (binaryVectorOfMask 6 53)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_53_1_2 :
    rowAction (orbitRows_code_53 1) (sectionMap (binaryVectorOfMask 6 53)) -
      rowAction (orbitRows_code_53 2) (sectionMap (binaryVectorOfMask 6 53)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_53 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_53 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_53 i) (sectionMap (binaryVectorOfMask 6 53)) -
      rowAction (orbitRows_code_53 j) (sectionMap (binaryVectorOfMask 6 53)) ∉ radical.space := by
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

private theorem top_original_code_53 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_53 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_53 (i : Fin 3) :
    topPermutation (orbitRows_code_53 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_53 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_53 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_53 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_54 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_54_0_1 :
    rowAction (orbitRows_code_54 0) (sectionMap (binaryVectorOfMask 6 54)) -
      rowAction (orbitRows_code_54 1) (sectionMap (binaryVectorOfMask 6 54)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_54_0_2 :
    rowAction (orbitRows_code_54 0) (sectionMap (binaryVectorOfMask 6 54)) -
      rowAction (orbitRows_code_54 2) (sectionMap (binaryVectorOfMask 6 54)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_54_1_2 :
    rowAction (orbitRows_code_54 1) (sectionMap (binaryVectorOfMask 6 54)) -
      rowAction (orbitRows_code_54 2) (sectionMap (binaryVectorOfMask 6 54)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_54 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_54 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_54 i) (sectionMap (binaryVectorOfMask 6 54)) -
      rowAction (orbitRows_code_54 j) (sectionMap (binaryVectorOfMask 6 54)) ∉ radical.space := by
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

private theorem top_original_code_54 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_54 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_54 (i : Fin 3) :
    topPermutation (orbitRows_code_54 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_54 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_54 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_54 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_55 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_55_0_1 :
    rowAction (orbitRows_code_55 0) (sectionMap (binaryVectorOfMask 6 55)) -
      rowAction (orbitRows_code_55 1) (sectionMap (binaryVectorOfMask 6 55)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_55_0_2 :
    rowAction (orbitRows_code_55 0) (sectionMap (binaryVectorOfMask 6 55)) -
      rowAction (orbitRows_code_55 2) (sectionMap (binaryVectorOfMask 6 55)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_55_1_2 :
    rowAction (orbitRows_code_55 1) (sectionMap (binaryVectorOfMask 6 55)) -
      rowAction (orbitRows_code_55 2) (sectionMap (binaryVectorOfMask 6 55)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_55 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_55 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_55 i) (sectionMap (binaryVectorOfMask 6 55)) -
      rowAction (orbitRows_code_55 j) (sectionMap (binaryVectorOfMask 6 55)) ∉ radical.space := by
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

private theorem top_original_code_55 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_55 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_55 (i : Fin 3) :
    topPermutation (orbitRows_code_55 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_55 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_55 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_55 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_56 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_56_0_1 :
    rowAction (orbitRows_code_56 0) (sectionMap (binaryVectorOfMask 6 56)) -
      rowAction (orbitRows_code_56 1) (sectionMap (binaryVectorOfMask 6 56)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_56_0_2 :
    rowAction (orbitRows_code_56 0) (sectionMap (binaryVectorOfMask 6 56)) -
      rowAction (orbitRows_code_56 2) (sectionMap (binaryVectorOfMask 6 56)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_56_1_2 :
    rowAction (orbitRows_code_56 1) (sectionMap (binaryVectorOfMask 6 56)) -
      rowAction (orbitRows_code_56 2) (sectionMap (binaryVectorOfMask 6 56)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_56 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_56 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_56 i) (sectionMap (binaryVectorOfMask 6 56)) -
      rowAction (orbitRows_code_56 j) (sectionMap (binaryVectorOfMask 6 56)) ∉ radical.space := by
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

private theorem top_original_code_56 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_56 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_56 (i : Fin 3) :
    topPermutation (orbitRows_code_56 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_56 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_56 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_56 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_57 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_57_0_1 :
    rowAction (orbitRows_code_57 0) (sectionMap (binaryVectorOfMask 6 57)) -
      rowAction (orbitRows_code_57 1) (sectionMap (binaryVectorOfMask 6 57)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_57_0_2 :
    rowAction (orbitRows_code_57 0) (sectionMap (binaryVectorOfMask 6 57)) -
      rowAction (orbitRows_code_57 2) (sectionMap (binaryVectorOfMask 6 57)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_57_1_2 :
    rowAction (orbitRows_code_57 1) (sectionMap (binaryVectorOfMask 6 57)) -
      rowAction (orbitRows_code_57 2) (sectionMap (binaryVectorOfMask 6 57)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_57 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_57 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_57 i) (sectionMap (binaryVectorOfMask 6 57)) -
      rowAction (orbitRows_code_57 j) (sectionMap (binaryVectorOfMask 6 57)) ∉ radical.space := by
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

private theorem top_original_code_57 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_57 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_57 (i : Fin 3) :
    topPermutation (orbitRows_code_57 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_57 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_57 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_57 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_58 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_58_0_1 :
    rowAction (orbitRows_code_58 0) (sectionMap (binaryVectorOfMask 6 58)) -
      rowAction (orbitRows_code_58 1) (sectionMap (binaryVectorOfMask 6 58)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_58_0_2 :
    rowAction (orbitRows_code_58 0) (sectionMap (binaryVectorOfMask 6 58)) -
      rowAction (orbitRows_code_58 2) (sectionMap (binaryVectorOfMask 6 58)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_58_1_2 :
    rowAction (orbitRows_code_58 1) (sectionMap (binaryVectorOfMask 6 58)) -
      rowAction (orbitRows_code_58 2) (sectionMap (binaryVectorOfMask 6 58)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_58 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_58 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_58 i) (sectionMap (binaryVectorOfMask 6 58)) -
      rowAction (orbitRows_code_58 j) (sectionMap (binaryVectorOfMask 6 58)) ∉ radical.space := by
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

private theorem top_original_code_58 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_58 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_58 (i : Fin 3) :
    topPermutation (orbitRows_code_58 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_58 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_58 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_58 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_59 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_59_0_1 :
    rowAction (orbitRows_code_59 0) (sectionMap (binaryVectorOfMask 6 59)) -
      rowAction (orbitRows_code_59 1) (sectionMap (binaryVectorOfMask 6 59)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_59_0_2 :
    rowAction (orbitRows_code_59 0) (sectionMap (binaryVectorOfMask 6 59)) -
      rowAction (orbitRows_code_59 2) (sectionMap (binaryVectorOfMask 6 59)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_59_1_2 :
    rowAction (orbitRows_code_59 1) (sectionMap (binaryVectorOfMask 6 59)) -
      rowAction (orbitRows_code_59 2) (sectionMap (binaryVectorOfMask 6 59)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_59 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_59 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_59 i) (sectionMap (binaryVectorOfMask 6 59)) -
      rowAction (orbitRows_code_59 j) (sectionMap (binaryVectorOfMask 6 59)) ∉ radical.space := by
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

private theorem top_original_code_59 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_59 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_59 (i : Fin 3) :
    topPermutation (orbitRows_code_59 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_59 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_59 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_59 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_60 : Fin 3 → Fin 256 := ![0,2,4]

private theorem sep_60_0_1 :
    rowAction (orbitRows_code_60 0) (sectionMap (binaryVectorOfMask 6 60)) -
      rowAction (orbitRows_code_60 1) (sectionMap (binaryVectorOfMask 6 60)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_60_0_2 :
    rowAction (orbitRows_code_60 0) (sectionMap (binaryVectorOfMask 6 60)) -
      rowAction (orbitRows_code_60 2) (sectionMap (binaryVectorOfMask 6 60)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_60_1_2 :
    rowAction (orbitRows_code_60 1) (sectionMap (binaryVectorOfMask 6 60)) -
      rowAction (orbitRows_code_60 2) (sectionMap (binaryVectorOfMask 6 60)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_60 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_60 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_60 i) (sectionMap (binaryVectorOfMask 6 60)) -
      rowAction (orbitRows_code_60 j) (sectionMap (binaryVectorOfMask 6 60)) ∉ radical.space := by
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

private theorem top_original_code_60 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_60 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_60 (i : Fin 3) :
    topPermutation (orbitRows_code_60 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_60 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_60 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_60 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_61 : Fin 3 → Fin 256 := ![0,2,4]

private theorem sep_61_0_1 :
    rowAction (orbitRows_code_61 0) (sectionMap (binaryVectorOfMask 6 61)) -
      rowAction (orbitRows_code_61 1) (sectionMap (binaryVectorOfMask 6 61)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_61_0_2 :
    rowAction (orbitRows_code_61 0) (sectionMap (binaryVectorOfMask 6 61)) -
      rowAction (orbitRows_code_61 2) (sectionMap (binaryVectorOfMask 6 61)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_61_1_2 :
    rowAction (orbitRows_code_61 1) (sectionMap (binaryVectorOfMask 6 61)) -
      rowAction (orbitRows_code_61 2) (sectionMap (binaryVectorOfMask 6 61)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_61 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_61 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_61 i) (sectionMap (binaryVectorOfMask 6 61)) -
      rowAction (orbitRows_code_61 j) (sectionMap (binaryVectorOfMask 6 61)) ∉ radical.space := by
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

private theorem top_original_code_61 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_61 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_61 (i : Fin 3) :
    topPermutation (orbitRows_code_61 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_61 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_61 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_61 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_62 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_62_0_1 :
    rowAction (orbitRows_code_62 0) (sectionMap (binaryVectorOfMask 6 62)) -
      rowAction (orbitRows_code_62 1) (sectionMap (binaryVectorOfMask 6 62)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_62_0_2 :
    rowAction (orbitRows_code_62 0) (sectionMap (binaryVectorOfMask 6 62)) -
      rowAction (orbitRows_code_62 2) (sectionMap (binaryVectorOfMask 6 62)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_62_1_2 :
    rowAction (orbitRows_code_62 1) (sectionMap (binaryVectorOfMask 6 62)) -
      rowAction (orbitRows_code_62 2) (sectionMap (binaryVectorOfMask 6 62)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_62 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_62 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_62 i) (sectionMap (binaryVectorOfMask 6 62)) -
      rowAction (orbitRows_code_62 j) (sectionMap (binaryVectorOfMask 6 62)) ∉ radical.space := by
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

private theorem top_original_code_62 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_62 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_62 (i : Fin 3) :
    topPermutation (orbitRows_code_62 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_62 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_62 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_62 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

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
namespace SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

def orbitRows_code_63 : Fin 3 → Fin 256 := ![0,1,2]

private theorem sep_63_0_1 :
    rowAction (orbitRows_code_63 0) (sectionMap (binaryVectorOfMask 6 63)) -
      rowAction (orbitRows_code_63 1) (sectionMap (binaryVectorOfMask 6 63)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_63_0_2 :
    rowAction (orbitRows_code_63 0) (sectionMap (binaryVectorOfMask 6 63)) -
      rowAction (orbitRows_code_63 2) (sectionMap (binaryVectorOfMask 6 63)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem sep_63_1_2 :
    rowAction (orbitRows_code_63 1) (sectionMap (binaryVectorOfMask 6 63)) -
      rowAction (orbitRows_code_63 2) (sectionMap (binaryVectorOfMask 6 63)) ∉ radical.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

private theorem reverse_sep_63 (x y : V) (h : x-y ∉ radical.space) :
    y-x ∉ radical.space := by
  intro hr
  apply h
  convert radical.space.neg_mem hr using 1 <;> abel

theorem orbit_separated_code_63 : ∀ i j : Fin 3, i ≠ j →
    rowAction (orbitRows_code_63 i) (sectionMap (binaryVectorOfMask 6 63)) -
      rowAction (orbitRows_code_63 j) (sectionMap (binaryVectorOfMask 6 63)) ∉ radical.space := by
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

private theorem top_original_code_63 : ∀ i : Fin 3, ∃ j : Fin 32,
    topPermutation (orbitRows_code_63 i) = (BinaryEightOriginalRowActions.heisenbergRow j).val := by
  decide +kernel

theorem top_mem_code_63 (i : Fin 3) :
    topPermutation (orbitRows_code_63 i) ∈ BinaryEightOriginalRowActions.heisenbergH := by
  obtain ⟨j,hj⟩ := top_original_code_63 i
  rw [hj]
  exact (BinaryEightOriginalRowActions.heisenbergRow j).property

theorem offset_mem_code_63 : ∀ i : Fin 3,
    destinationOffset (orbitRows_code_63 i) ∈ (BinaryHeisenbergEightNaturalHeads.charts 14).2.space := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel

end SymmetricSubgroupAsymptotics.BinarySplitHeisenberg14PhiZeroStabilizer

end

end
