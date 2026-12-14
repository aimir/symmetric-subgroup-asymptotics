import SymmetricSubgroupAsymptotics.Binary.Heisenberg.BinaryHeisenbergCoordinateTemplate
import SymmetricSubgroupAsymptotics.Binary.BinaryCoordinateFixedTopCardBounds
section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis1
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart1 chart45)
def fixed : BinaryCoordinateSpace 8 8 :=
  binaryCoordinateSpaceOfMasks 8 8 (![1,2,4,8,16,32,64,128]) (![1,2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart1.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart1 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart1.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart1.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart1.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart1 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart1 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart1 2 central_top_count
  have hi : chart45.space ≤ chart1.space := chart45.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart45.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart1.card]; decide)
  · exact Or.inl (chart45.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis1

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis2
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart24 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 7 :=
  binaryCoordinateSpaceOfMasks 8 7 (![3,5,9,17,33,65,129]) (![2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![524288,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart24.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart24 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart24.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart24.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart24.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart24 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart24 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart24 2 central_top_count
  have hi : chart24.space ≤ chart45.space := chart24.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart24.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart24.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart24.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis2

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis3
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart4 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![532480,2097152,0,8192,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart4.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart4 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart4.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart4.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart4.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart4 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart4 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart4 2 central_top_count
  have hi : chart4.space ≤ chart45.space := chart4.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart4.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart4.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart4.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis3

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis4
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart31 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 7 :=
  binaryCoordinateSpaceOfMasks 8 7 (![3,5,9,17,33,65,129]) (![2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![512,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart31.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart31 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart31.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart31.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart31.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart31 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart31 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart31 2 central_top_count
  have hi : chart31.space ≤ chart45.space := chart31.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart31.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart31.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart31.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis4

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis5
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart32 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 7 :=
  binaryCoordinateSpaceOfMasks 8 7 (![3,5,9,17,33,65,129]) (![2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![131072,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart32.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart32 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart32.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart32.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart32.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart32 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart32 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart32 2 central_top_count
  have hi : chart32.space ≤ chart45.space := chart32.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart32.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart32.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart32.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis5

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17247502336,71303168,17251172352,17246978048,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart13.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart13 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart13 1 central_top_count
  have hi : chart13.space ≤ chart45.space := chart13.le_of_basis_mem _ (by decide +kernel)
  refine ⟨5, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart13.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart13.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis6

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis7
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart15 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![67633152,17179869184,0,17246978048,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart15.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart15 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart15.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart15.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart15.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart15 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart15 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart15 1 central_top_count
  have hi : chart15.space ≤ chart45.space := chart15.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart15.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart15.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart15.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis7

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis8
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart46 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![67633152,17179869184,0,17246978048,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart46.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart46 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart46.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart46.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart46.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart46 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart46 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart46 1 central_top_count
  have hi : chart46.space ≤ chart45.space := chart46.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart46.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart46.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart46.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis8

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![269484032,4096,67112960,268435456,0,17246978048,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart21.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart21 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart21 1 central_top_count
  have hi : chart21.space ≤ chart45.space := chart21.le_of_basis_mem _ (by decide +kernel)
  refine ⟨5, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart21.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart21.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis9

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![270008320,17448828928,268959744,268435456,0,68719476736,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart22.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart22 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart22 1 central_top_count
  have hi : chart22.space ≤ chart45.space := chart22.le_of_basis_mem _ (by decide +kernel)
  refine ⟨5, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart22.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart22.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis10

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis12
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart45 chart1)
def fixed : BinaryCoordinateSpace 8 8 :=
  binaryCoordinateSpaceOfMasks 8 8 (![1,2,4,8,16,32,64,128]) (![1,2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart45.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart45 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart45.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart45.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart45.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart45 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart45 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart45 2 central_top_count
  have hi : chart45.space ≤ chart45.space := chart45.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart45.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart45.card]; decide)
  · exact Or.inl (chart45.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis12

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis13
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart33 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 7 :=
  binaryCoordinateSpaceOfMasks 8 7 (![3,5,9,17,33,65,129]) (![2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![524288,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart33.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart33 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart33.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart33.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart33.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart33 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart33 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart33 2 central_top_count
  have hi : chart33.space ≤ chart45.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart33.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart33.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis13

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart1 chart45)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17247502336,17179869184,0,17246978048,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart1.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart1 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 8,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
      chart1.inclusion (Pi.single j 1) ∈ chart40.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 8,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart1.inclusion (Pi.single j 1)) -
        chart1.inclusion (Pi.single j 1) ∈ chart40.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart1.space chart45.space chart40.space 128 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart1 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart1 chart40 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart1 chart40 1 central_top_count
  have hi : chart40.space ≤ chart45.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨4, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inr ⟨1, (Nat.mul_le_mul hf ht).trans (by rw [chart40.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg1FixedAxis14

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart24 chart33)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17179869184,32768,17179901952,8388608,274886295552,292062003200,17184096256,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart0.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart0 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart0 1 central_top_count
  have hi : chart0.space ≤ chart33.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨5, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis0

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis2
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart24 chart33)
def fixed : BinaryCoordinateSpace 8 6 :=
  binaryCoordinateSpaceOfMasks 8 6 (![3,5,24,40,72,129]) (![2,4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart24.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart24 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart24.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart24.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart24.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart24 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart24 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart24 2 central_top_count
  have hi : chart33.space ≤ chart24.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart24.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis2

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis3
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart4 chart24 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2097152,2097152,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart4.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart4 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart4.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart4.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart4.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart4 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart4 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart4 2 central_top_count
  have hi : chart4.space ≤ chart33.space := chart4.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart4.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart4.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart4.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis3

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart24 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17179869184,292061970432,274882101248,274877906944,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart13.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart13 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart13 1 central_top_count
  have hi : chart13.space ≤ chart33.space := chart13.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart13.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart13.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis6

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis7
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart15 chart24 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17179869184,17179869184,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart15.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart15 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart15.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart15.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart15.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart15 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart15 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart15 2 central_top_count
  have hi : chart15.space ≤ chart33.space := chart15.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart15.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart15.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart15.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis7

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis8
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart46 chart24 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17179869184,17179869184,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart46.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart46 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart46.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart46.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart46.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart46 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart46 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart46 2 central_top_count
  have hi : chart46.space ≤ chart33.space := chart46.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart46.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart46.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart46.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis8

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart24 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17448304640,4096,17448308736,268435456,0,268435456,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart21.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart21 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart21 1 central_top_count
  have hi : chart21.space ≤ chart33.space := chart21.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart21.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart21.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis9

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart24 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17179869184,1048576,17180917760,68719476736,0,68719476736,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart22.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart22.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart22.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart22 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart22 2 central_top_count
  have hi : chart22.space ≤ chart33.space := chart22.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart22.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart22.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis10

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart24 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17179869184,292061970432,274882101248,274877906944,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart23.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart23 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart23 1 central_top_count
  have hi : chart23.space ≤ chart33.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨4, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inr ⟨1, (Nat.mul_le_mul hf ht).trans (by rw [chart23.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis11

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis13
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart33 chart24)
def fixed : BinaryCoordinateSpace 8 6 :=
  binaryCoordinateSpaceOfMasks 8 6 (![3,5,24,40,72,129]) (![2,4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart33.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart33 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart33.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart33.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart33.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart33 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart33 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart33 2 central_top_count
  have hi : chart33.space ≤ chart33.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart33.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis13

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart24 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17179869184,17179869184,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart40.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart24.inclusion (Pi.single j 1)) -
        chart24.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart24.space chart33.space chart40.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart24 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart24 chart40 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart24 chart40 2 central_top_count
  have hi : chart40.space ≤ chart33.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart40.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2FixedAxis14

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart4 chart40)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,32768,32768,8388608,8388608,4227072,4227072,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart4.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart4 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
      chart4.inclusion (Pi.single j 1) ∈ chart0.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
        chart4.inclusion (Pi.single j 1) ∈ chart0.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart4.space chart40.space chart0.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart4 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart4 chart0 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart4 chart0 2 central_top_count
  have hi : chart0.space ≤ chart40.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis0

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis3
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart4 chart40)
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4 (![6,24,96,129]) (![4,16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart4.space ∧ ∀ j, rho (generators j) v - v ∈ chart4.space := by
  apply binaryCoordinate_fixed_of_factor chart4 chart4 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
      chart4.inclusion (Pi.single j 1) ∈ chart4.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
        chart4.inclusion (Pi.single j 1) ∈ chart4.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart4.space chart40.space chart4.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart4 chart4 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart4 chart4 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart4 chart4 2 central_top_count
  have hi : chart40.space ≤ chart4.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart4.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis3

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart4 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4194304,4194304,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart4.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart4 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
      chart4.inclusion (Pi.single j 1) ∈ chart13.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
        chart4.inclusion (Pi.single j 1) ∈ chart13.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart4.space chart40.space chart13.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart4 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart4 chart13 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart4 chart13 2 central_top_count
  have hi : chart13.space ≤ chart40.space := chart13.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart13.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart13.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis6

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart4 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4096,4096,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart4.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart4 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
      chart4.inclusion (Pi.single j 1) ∈ chart21.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
        chart4.inclusion (Pi.single j 1) ∈ chart21.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart4.space chart40.space chart21.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart4 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart4 chart21 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart4 chart21 2 central_top_count
  have hi : chart21.space ≤ chart40.space := chart21.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart21.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart21.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis9

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart4 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,1048576,1048576,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart4.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart4 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
      chart4.inclusion (Pi.single j 1) ∈ chart22.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
        chart4.inclusion (Pi.single j 1) ∈ chart22.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart4.space chart40.space chart22.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart4 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart4 chart22 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart4 chart22 2 central_top_count
  have hi : chart22.space ≤ chart40.space := chart22.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart22.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart22.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis10

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart4 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4194304,4194304,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart4.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart4 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
      chart4.inclusion (Pi.single j 1) ∈ chart23.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
        chart4.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart4.space chart40.space chart23.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart4 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart4 chart23 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart4 chart23 2 central_top_count
  have hi : chart23.space ≤ chart40.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart23.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis11

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart4)
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4 (![6,24,96,129]) (![4,16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart4.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart4 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
      chart4.inclusion (Pi.single j 1) ∈ chart40.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart4.inclusion (Pi.single j 1)) -
        chart4.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart4.space chart40.space chart40.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart4 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart4 chart40 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart4 chart40 2 central_top_count
  have hi : chart40.space ≤ chart40.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg3FixedAxis14

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart31 chart33)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![268435456,32768,274877939712,8388608,276824064,4227072,274882134016,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart0.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart0 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart0 1 central_top_count
  have hi : chart0.space ≤ chart33.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨5, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis0

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis3
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart4 chart31 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![8192,0,0,8192,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart4.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart4 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart4.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart4.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart4.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart4 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart4 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart4 2 central_top_count
  have hi : chart4.space ≤ chart33.space := chart4.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart4.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart4.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart4.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis3

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis4
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart31 chart33)
def fixed : BinaryCoordinateSpace 8 6 :=
  binaryCoordinateSpaceOfMasks 8 6 (![6,9,17,34,66,129]) (![4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart31.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart31 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart31.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart31.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart31.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart31 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart31 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart31 2 central_top_count
  have hi : chart33.space ≤ chart31.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart31.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis4

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart31 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274945015808,71303168,274949210112,274945015808,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart13.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart13 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart13 1 central_top_count
  have hi : chart13.space ≤ chart33.space := chart13.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart13.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart13.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis6

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis7
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart15 chart31 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![67108864,0,0,67108864,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart15.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart15 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart15.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart15.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart15.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart15 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart15 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart15 2 central_top_count
  have hi : chart15.space ≤ chart33.space := chart15.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart15.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart15.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart15.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis7

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis8
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart46 chart31 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![67108864,0,0,67108864,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart46.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart46 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart46.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart46.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart46.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart46 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart46 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart46 2 central_top_count
  have hi : chart46.space ≤ chart33.space := chart46.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart46.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart46.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart46.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis8

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart31 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![268435456,4096,67112960,268435456,0,67108864,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart21.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart21.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart21.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart21 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart21 2 central_top_count
  have hi : chart21.space ≤ chart33.space := chart21.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart21.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart21.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis9

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart31 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![268435456,68988960768,269484032,268435456,0,68719476736,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart22.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart22 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart22 1 central_top_count
  have hi : chart22.space ≤ chart33.space := chart22.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart22.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart22.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis10

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart31 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![268435456,275150536704,272629760,268435456,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart23.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart23 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart23 1 central_top_count
  have hi : chart23.space ≤ chart33.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨4, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inr ⟨1, (Nat.mul_le_mul hf ht).trans (by rw [chart23.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis11

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis13
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart33 chart31)
def fixed : BinaryCoordinateSpace 8 6 :=
  binaryCoordinateSpaceOfMasks 8 6 (![6,9,17,34,66,129]) (![4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart33.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart33 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart33.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart33.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart33.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart33 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart33 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart33 2 central_top_count
  have hi : chart33.space ≤ chart33.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart33.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis13

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart31 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![67108864,0,0,67108864,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart40.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart31.inclusion (Pi.single j 1)) -
        chart31.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart31.space chart33.space chart40.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart31 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart31 chart40 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart31 chart40 2 central_top_count
  have hi : chart40.space ≤ chart33.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart40.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4FixedAxis14

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart32 chart33)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,32768,17179901952,8388608,17188257792,292062003200,17184096256,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart0.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart0 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart0 1 central_top_count
  have hi : chart0.space ≤ chart33.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨5, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis0

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis3
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart4 chart32 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,2097152,0,2097152,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart4.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart4 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart4.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart4.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart4.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart4 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart4 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart4 2 central_top_count
  have hi : chart4.space ≤ chart33.space := chart4.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart4.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart4.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart4.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis3

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis5
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart32 chart33)
def fixed : BinaryCoordinateSpace 8 6 :=
  binaryCoordinateSpaceOfMasks 8 6 (![6,10,18,33,65,129]) (![4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart32.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart32 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart32.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart32.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart32.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart32 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart32 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart32 2 central_top_count
  have hi : chart33.space ≤ chart32.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart32.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis5

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart32 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,4194304,17184063488,17179869184,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart13.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart13.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart13.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart13 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart13 2 central_top_count
  have hi : chart13.space ≤ chart33.space := chart13.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart13.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart13.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis6

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis7
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart15 chart32 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,17179869184,0,17179869184,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart15.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart15 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart15.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart15.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart15.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart15 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart15 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart15 2 central_top_count
  have hi : chart15.space ≤ chart33.space := chart15.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart15.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart15.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart15.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis7

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis8
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart46 chart32 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,17179869184,0,17179869184,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart46.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart46 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart46.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart46.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart46.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart46 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart46 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart46 2 central_top_count
  have hi : chart46.space ≤ chart33.space := chart46.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart46.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart46.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart46.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis8

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart32 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17448304640,4096,268439552,268435456,0,17448304640,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart21.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart21 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart21 1 central_top_count
  have hi : chart21.space ≤ chart33.space := chart21.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart21.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart21.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis9

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart32 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![68719476736,85900394496,68720525312,17179869184,0,68719476736,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart22.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart22 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart22 1 central_top_count
  have hi : chart22.space ≤ chart33.space := chart22.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart22.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart22.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis10

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart32 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,4194304,17184063488,17179869184,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart23.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart23 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart23 1 central_top_count
  have hi : chart23.space ≤ chart33.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨4, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inr ⟨1, (Nat.mul_le_mul hf ht).trans (by rw [chart23.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis11

end

end

section

/-! Selected K13 zero-axis sparse pilot. No original lift choice is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis13
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart33 chart32)
def fixed : BinaryCoordinateSpace 8 6 :=
  binaryCoordinateSpaceOfMasks 8 6 (![6,10,18,33,65,129]) (![4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart33.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart33 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart33.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart33.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart33.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart33 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart33 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart33 2 central_top_count
  have hi : chart33.space ≤ chart33.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart33.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis13

end

end
