import SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizerCountData
import SymmetricSubgroupAsymptotics.BinaryEightOriginalRowActions
import SymmetricSubgroupAsymptotics.BinarySplitRegular46FullConstantOriginalRows
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega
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
