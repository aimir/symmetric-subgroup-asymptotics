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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart32 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,17179869184,0,17179869184,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 6,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart40.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 6,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart32.inclusion (Pi.single j 1)) -
        chart32.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart32.space chart33.space chart40.space 32 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart32 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart32 chart40 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart32 chart40 2 central_top_count
  have hi : chart40.space ≤ chart33.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart40.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5FixedAxis14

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg6FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart13 chart23)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,8388608,8388608,8388608,8388608,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart13.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart13 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 2,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart13.inclusion (Pi.single j 1)) -
      chart13.inclusion (Pi.single j 1) ∈ chart0.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 2,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart13.inclusion (Pi.single j 1)) -
        chart13.inclusion (Pi.single j 1) ∈ chart0.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart13.space chart23.space chart0.space 2 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart13 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart13 chart0 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart13 chart0 2 central_top_count
  have hi : chart0.space ≤ chart23.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg6FixedAxis0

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg6FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart23)
def fixed : BinaryCoordinateSpace 8 2 :=
  binaryCoordinateSpaceOfMasks 8 2 (![30,225]) (![16,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart13.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart13 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 2,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart13.inclusion (Pi.single j 1)) -
      chart13.inclusion (Pi.single j 1) ∈ chart13.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 2,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart13.inclusion (Pi.single j 1)) -
        chart13.inclusion (Pi.single j 1) ∈ chart13.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart13.space chart23.space chart13.space 2 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart13 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart13 chart13 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart13 chart13 2 central_top_count
  have hi : chart23.space ≤ chart13.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg6FixedAxis6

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg6FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart13)
def fixed : BinaryCoordinateSpace 8 2 :=
  binaryCoordinateSpaceOfMasks 8 2 (![30,225]) (![16,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart13.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart13 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 2,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart13.inclusion (Pi.single j 1)) -
      chart13.inclusion (Pi.single j 1) ∈ chart23.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 2,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart13.inclusion (Pi.single j 1)) -
        chart13.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart13.space chart23.space chart23.space 2 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart13 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart13 chart23 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart13 chart23 2 central_top_count
  have hi : chart23.space ≤ chart23.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg6FixedAxis11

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart15 chart40)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,32768,274877939712,8388608,274886295552,274886328320,8421376,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart15.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart15 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
      chart15.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
        chart15.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart15.space chart40.space chart0.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart15 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart15 chart0 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart15 chart0 1 central_top_count
  have hi : chart0.space ≤ chart40.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis0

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart15 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,274877906944,0,274877906944,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart15.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart15 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
      chart15.inclusion (Pi.single j 1) ∈ chart13.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
        chart15.inclusion (Pi.single j 1) ∈ chart13.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart15.space chart40.space chart13.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart15 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart15 chart13 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart15 chart13 2 central_top_count
  have hi : chart13.space ≤ chart40.space := chart13.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart13.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart13.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis6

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis7
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart15 chart40)
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4 (![30,43,77,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart15.space ∧ ∀ j, rho (generators j) v - v ∈ chart15.space := by
  apply binaryCoordinate_fixed_of_factor chart15 chart15 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
      chart15.inclusion (Pi.single j 1) ∈ chart15.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
        chart15.inclusion (Pi.single j 1) ∈ chart15.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart15.space chart40.space chart15.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart15 chart15 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart15 chart15 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart15 chart15 2 central_top_count
  have hi : chart40.space ≤ chart15.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart15.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis7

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart15 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![268435456,268435456,0,268435456,0,268435456,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart15.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart15 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
      chart15.inclusion (Pi.single j 1) ∈ chart21.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
        chart15.inclusion (Pi.single j 1) ∈ chart21.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart15.space chart40.space chart21.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart15 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart15 chart21 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart15 chart21 2 central_top_count
  have hi : chart21.space ≤ chart40.space := chart21.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart21.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart21.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis9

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart15 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![68719476736,68719476736,0,68719476736,0,68719476736,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart15.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart15 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
      chart15.inclusion (Pi.single j 1) ∈ chart22.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
        chart15.inclusion (Pi.single j 1) ∈ chart22.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart15.space chart40.space chart22.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart15 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart15 chart22 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart15 chart22 2 central_top_count
  have hi : chart22.space ≤ chart40.space := chart22.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart22.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart22.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis10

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart15 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,274877906944,0,274877906944,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart15.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart15 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
      chart15.inclusion (Pi.single j 1) ∈ chart23.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
        chart15.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart15.space chart40.space chart23.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart15 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart15 chart23 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart15 chart23 2 central_top_count
  have hi : chart23.space ≤ chart40.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart23.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis11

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart15)
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4 (![30,43,77,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart15.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart15 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
      chart15.inclusion (Pi.single j 1) ∈ chart40.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart15.inclusion (Pi.single j 1)) -
        chart15.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart15.space chart40.space chart40.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart15 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart15 chart40 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart15 chart40 2 central_top_count
  have hi : chart40.space ≤ chart40.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg7FixedAxis14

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart46 chart40)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,32768,274877939712,8388608,274886295552,8421376,274886328320,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart46.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart46 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
      chart46.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
        chart46.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart46.space chart40.space chart0.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart46 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart46 chart0 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart46 chart0 1 central_top_count
  have hi : chart0.space ≤ chart40.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis0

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart46 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,0,274877906944,274877906944,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart46.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart46 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
      chart46.inclusion (Pi.single j 1) ∈ chart13.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
        chart46.inclusion (Pi.single j 1) ∈ chart13.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart46.space chart40.space chart13.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart46 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart46 chart13 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart46 chart13 2 central_top_count
  have hi : chart13.space ≤ chart40.space := chart13.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart13.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart13.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis6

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis8
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart46 chart40)
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4 (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart46.space ∧ ∀ j, rho (generators j) v - v ∈ chart46.space := by
  apply binaryCoordinate_fixed_of_factor chart46 chart46 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
      chart46.inclusion (Pi.single j 1) ∈ chart46.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
        chart46.inclusion (Pi.single j 1) ∈ chart46.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart46.space chart40.space chart46.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart46 chart46 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart46 chart46 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart46 chart46 2 central_top_count
  have hi : chart40.space ≤ chart46.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart46.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis8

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart46 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![268435456,0,268435456,268435456,0,268435456,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart46.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart46 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
      chart46.inclusion (Pi.single j 1) ∈ chart21.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
        chart46.inclusion (Pi.single j 1) ∈ chart21.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart46.space chart40.space chart21.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart46 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart46 chart21 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart46 chart21 2 central_top_count
  have hi : chart21.space ≤ chart40.space := chart21.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart21.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart21.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis9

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart46 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![68719476736,0,68719476736,68719476736,0,68719476736,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart46.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart46 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
      chart46.inclusion (Pi.single j 1) ∈ chart22.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
        chart46.inclusion (Pi.single j 1) ∈ chart22.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart46.space chart40.space chart22.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart46 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart46 chart22 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart46 chart22 2 central_top_count
  have hi : chart22.space ≤ chart40.space := chart22.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart22.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart22.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis10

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart46 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,0,274877906944,274877906944,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart46.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart46 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
      chart46.inclusion (Pi.single j 1) ∈ chart23.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
        chart46.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart46.space chart40.space chart23.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart46 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart46 chart23 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart46 chart23 2 central_top_count
  have hi : chart23.space ≤ chart40.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart23.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis11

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart46)
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4 (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart46.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart46 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 4,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
      chart46.inclusion (Pi.single j 1) ∈ chart40.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 4,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart46.inclusion (Pi.single j 1)) -
        chart46.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart46.space chart40.space chart40.space 8 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart46 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart46 chart40 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart46 chart40 2 central_top_count
  have hi : chart40.space ≤ chart40.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg8FixedAxis14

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg9FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart21 chart23)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,32768,32768,0,0,32768,32768,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart21.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart21 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 2,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart21.inclusion (Pi.single j 1)) -
      chart21.inclusion (Pi.single j 1) ∈ chart0.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 2,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart21.inclusion (Pi.single j 1)) -
        chart21.inclusion (Pi.single j 1) ∈ chart0.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart21.space chart23.space chart0.space 2 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart21 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart21 chart0 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart21 chart0 2 central_top_count
  have hi : chart0.space ≤ chart23.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg9FixedAxis0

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg9FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart23)
def fixed : BinaryCoordinateSpace 8 2 :=
  binaryCoordinateSpaceOfMasks 8 2 (![102,153]) (![64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart21.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart21 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 2,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart21.inclusion (Pi.single j 1)) -
      chart21.inclusion (Pi.single j 1) ∈ chart21.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 2,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart21.inclusion (Pi.single j 1)) -
        chart21.inclusion (Pi.single j 1) ∈ chart21.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart21.space chart23.space chart21.space 2 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart21 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart21 chart21 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart21 chart21 2 central_top_count
  have hi : chart23.space ≤ chart21.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg9FixedAxis9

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg9FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart21)
def fixed : BinaryCoordinateSpace 8 2 :=
  binaryCoordinateSpaceOfMasks 8 2 (![102,153]) (![64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart21.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart21 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 2,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart21.inclusion (Pi.single j 1)) -
      chart21.inclusion (Pi.single j 1) ∈ chart23.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 2,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart21.inclusion (Pi.single j 1)) -
        chart21.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart21.space chart23.space chart23.space 2 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart21 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart21 chart23 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart21 chart23 2 central_top_count
  have hi : chart23.space ≤ chart23.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg9FixedAxis11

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg10FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart22 chart23)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,8388608,8388608,8388608,8388608,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart22.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart22 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 2,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart22.inclusion (Pi.single j 1)) -
      chart22.inclusion (Pi.single j 1) ∈ chart0.space} = 16 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 2,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart22.inclusion (Pi.single j 1)) -
        chart22.inclusion (Pi.single j 1) ∈ chart0.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart22.space chart23.space chart0.space 2 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart22 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart22 chart0 16 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart22 chart0 2 central_top_count
  have hi : chart0.space ≤ chart23.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨4, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg10FixedAxis0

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg10FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart23)
def fixed : BinaryCoordinateSpace 8 2 :=
  binaryCoordinateSpaceOfMasks 8 2 (![120,135]) (![64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart22.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart22 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 2,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart22.inclusion (Pi.single j 1)) -
      chart22.inclusion (Pi.single j 1) ∈ chart22.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 2,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart22.inclusion (Pi.single j 1)) -
        chart22.inclusion (Pi.single j 1) ∈ chart22.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart22.space chart23.space chart22.space 2 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart22 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart22 chart22 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart22 chart22 2 central_top_count
  have hi : chart23.space ≤ chart22.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg10FixedAxis10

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg10FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart22)
def fixed : BinaryCoordinateSpace 8 2 :=
  binaryCoordinateSpaceOfMasks 8 2 (![120,135]) (![64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart22.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart22 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 2,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart22.inclusion (Pi.single j 1)) -
      chart22.inclusion (Pi.single j 1) ∈ chart23.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 2,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart22.inclusion (Pi.single j 1)) -
        chart22.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart22.space chart23.space chart23.space 2 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart22 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart22 chart23 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart22 chart23 2 central_top_count
  have hi : chart23.space ≤ chart23.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg10FixedAxis11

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg11FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart23)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart23.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart23 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 1,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart23.inclusion (Pi.single j 1)) -
      chart23.inclusion (Pi.single j 1) ∈ chart0.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 1,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart23.inclusion (Pi.single j 1)) -
        chart23.inclusion (Pi.single j 1) ∈ chart0.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart23.space chart0.space chart0.space 1 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart23 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart23 chart0 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart23 chart0 2 central_top_count
  have hi : chart0.space ≤ chart0.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inl (chart0.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg11FixedAxis0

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg11FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart0)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart23.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart23 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 1,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart23.inclusion (Pi.single j 1)) -
      chart23.inclusion (Pi.single j 1) ∈ chart23.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 1,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart23.inclusion (Pi.single j 1)) -
        chart23.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart23.space chart0.space chart23.space 1 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart23 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart23 chart23 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart23 chart23 2 central_top_count
  have hi : chart0.space ≤ chart23.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨0, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inl (chart0.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg11FixedAxis11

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![292326211584,32768,17179901952,8388608,276824064,292062003200,17184096256,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart0.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart0 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart0 1 central_top_count
  have hi : chart0.space ≤ chart33.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨6, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis0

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis2
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart24 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 7 :=
  binaryCoordinateSpaceOfMasks 8 7 (![3,5,9,17,33,65,129]) (![2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart24.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart24 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart24.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart24.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart24.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart24 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart24 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart24 2 central_top_count
  have hi : chart33.space ≤ chart24.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart24.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis2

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis3
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart4 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,2097152,0,8192,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart4.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart4 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart4.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart4.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart4.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart4 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart4 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart4 2 central_top_count
  have hi : chart4.space ≤ chart33.space := chart4.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart4.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart4.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart4.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis3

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis4
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart31 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 7 :=
  binaryCoordinateSpaceOfMasks 8 7 (![3,5,9,17,33,65,129]) (![2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart31.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart31 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart31.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart31.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart31.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart31 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart31 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart31 2 central_top_count
  have hi : chart33.space ≤ chart31.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart31.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis4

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis5
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart32 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 7 :=
  binaryCoordinateSpaceOfMasks 8 7 (![3,5,9,17,33,65,129]) (![2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart32.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart32 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart32.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart32.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart32.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart32 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart32 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart32 2 central_top_count
  have hi : chart33.space ≤ chart32.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart32.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis5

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274945015808,71303168,17251172352,17246978048,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart13.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart13 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart13 1 central_top_count
  have hi : chart13.space ≤ chart33.space := chart13.le_of_basis_mem _ (by decide +kernel)
  refine ⟨4, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart13.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart13.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis6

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis7
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart15 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![67108864,17179869184,0,17246978048,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart15.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart15 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart15.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart15.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart15.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart15 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart15 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart15 2 central_top_count
  have hi : chart15.space ≤ chart33.space := chart15.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart15.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart15.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart15.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis7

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis8
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart46 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![67108864,17179869184,0,17246978048,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart46.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart46 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart46.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart46.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart46.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart46 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart46 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart46 2 central_top_count
  have hi : chart46.space ≤ chart33.space := chart46.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart46.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart46.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart46.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis8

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![17448304640,4096,67112960,268435456,0,17246978048,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart21.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart21 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart21 1 central_top_count
  have hi : chart21.space ≤ chart33.space := chart21.le_of_basis_mem _ (by decide +kernel)
  refine ⟨4, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart21.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart21.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis9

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![86167781376,68988960768,86168829952,268435456,0,68719476736,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart22.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart22 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart22 1 central_top_count
  have hi : chart22.space ≤ chart33.space := chart22.le_of_basis_mem _ (by decide +kernel)
  refine ⟨4, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart22.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart22.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis10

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![292326211584,17452498944,272629760,268435456,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart23.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart23 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart23 1 central_top_count
  have hi : chart23.space ≤ chart33.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨5, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inr ⟨1, (Nat.mul_le_mul hf ht).trans (by rw [chart23.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis11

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis12
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart45 chart33)
def fixed : BinaryCoordinateSpace 8 7 :=
  binaryCoordinateSpaceOfMasks 8 7 (![3,5,9,17,33,65,129]) (![2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart45.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart45 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart45.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart45.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart45.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart45 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart45 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart45 2 central_top_count
  have hi : chart33.space ≤ chart45.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart45.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis12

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis13
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart33 chart45)
def fixed : BinaryCoordinateSpace 8 7 :=
  binaryCoordinateSpaceOfMasks 8 7 (![3,5,9,17,33,65,129]) (![2,4,8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart33.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart33 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart33.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart33.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart33.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart33 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart33 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart33 2 central_top_count
  have hi : chart33.space ≤ chart33.space := chart33.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart33.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart33.card]; decide)
  · exact Or.inl (chart33.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis13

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart45 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![67108864,17179869184,0,17246978048,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 7,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 7,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart45.inclusion (Pi.single j 1)) -
        chart45.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart45.space chart33.space chart40.space 64 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart45 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart45 chart40 2 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart45 chart40 2 central_top_count
  have hi : chart40.space ≤ chart33.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inr ⟨2, (Nat.mul_le_mul hf ht).trans (by rw [chart40.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12FixedAxis14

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart33 chart40)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,32768,274877939712,8388608,274886295552,4227072,274882134016,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart0.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart0 1 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart0 1 central_top_count
  have hi : chart0.space ≤ chart40.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨4, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨0, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis0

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis3
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart4 chart33 chart40)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart4.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart4 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart4.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart4.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart4.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart4 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart4 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart4 2 central_top_count
  have hi : chart40.space ≤ chart4.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart4.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis3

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart33 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,4194304,274882101248,274877906944,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart13.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart13.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart13.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart13 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart13 2 central_top_count
  have hi : chart13.space ≤ chart40.space := chart13.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart13.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart13.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis6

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis7
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart15 chart33 chart40)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart15.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart15 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart15.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart15.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart15.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart15 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart15 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart15 2 central_top_count
  have hi : chart40.space ≤ chart15.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart15.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis7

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis8
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart46 chart33 chart40)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart46.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart46 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart46.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart46.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart46.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart46 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart46 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart46 2 central_top_count
  have hi : chart40.space ≤ chart46.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart46.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis8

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart33 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![268435456,4096,268439552,268435456,0,268435456,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart21.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart21.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart21.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart21 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart21 2 central_top_count
  have hi : chart21.space ≤ chart40.space := chart21.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart21.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart21.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis9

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart33 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![68719476736,1048576,68720525312,68719476736,0,68719476736,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart22.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart22.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart22.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart22 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart22 2 central_top_count
  have hi : chart22.space ≤ chart40.space := chart22.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart22.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart22.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis10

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart33 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![274877906944,4194304,274882101248,274877906944,0,274877906944,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart23.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart23 2 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart23 2 central_top_count
  have hi : chart23.space ≤ chart40.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨3, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inr ⟨2, (Nat.mul_le_mul hf ht).trans (by rw [chart23.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis11

end

end
