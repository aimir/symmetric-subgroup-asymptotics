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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis13
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart33 chart40)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart33.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart33 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart33.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart33.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart33.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart33 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart33 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart33 2 central_top_count
  have hi : chart40.space ≤ chart33.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart33.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis13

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart33)
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5 (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 5,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart40.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 5,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart33.inclusion (Pi.single j 1)) -
        chart33.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart33.space chart40.space chart40.space 16 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart33 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart33 chart40 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart33 chart40 2 central_top_count
  have hi : chart40.space ≤ chart40.space := chart40.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart40.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inl (chart40.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13FixedAxis14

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis0
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart0 chart40 chart23)
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1 (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,32768,32768,8388608,8388608,8421376,8421376,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart40.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart40 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 3,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
      chart40.inclusion (Pi.single j 1) ∈ chart0.space} = 8 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 3,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
        chart40.inclusion (Pi.single j 1) ∈ chart0.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart40.space chart23.space chart0.space 4 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart40 chart0 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart40 chart0 8 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart40 chart0 2 central_top_count
  have hi : chart0.space ≤ chart23.space := chart0.le_of_basis_mem _ (by decide +kernel)
  refine ⟨2, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart0.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart0.card]; decide)
  · exact Or.inr ⟨3, (Nat.mul_le_mul hf ht).trans (by rw [chart0.card]; decide), by decide, by decide⟩

end SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis0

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis6
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart13 chart40 chart23)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart40.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart40 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 3,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
      chart40.inclusion (Pi.single j 1) ∈ chart13.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 3,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
        chart40.inclusion (Pi.single j 1) ∈ chart13.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart40.space chart23.space chart13.space 4 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart40 chart13 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart40 chart13 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart40 chart13 2 central_top_count
  have hi : chart23.space ≤ chart13.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart13.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis6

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis9
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart21 chart40 chart23)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart40.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart40 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 3,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
      chart40.inclusion (Pi.single j 1) ∈ chart21.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 3,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
        chart40.inclusion (Pi.single j 1) ∈ chart21.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart40.space chart23.space chart21.space 4 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart40 chart21 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart40 chart21 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart40 chart21 2 central_top_count
  have hi : chart23.space ≤ chart21.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart21.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis9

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis10
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart22 chart40 chart23)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart40.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart40 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 3,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
      chart40.inclusion (Pi.single j 1) ∈ chart22.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 3,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
        chart40.inclusion (Pi.single j 1) ∈ chart22.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart40.space chart23.space chart22.space 4 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart40 chart22 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart40 chart22 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart40 chart22 2 central_top_count
  have hi : chart23.space ≤ chart22.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 2, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart22.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis10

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis11
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart23 chart40)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart40.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart40 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 3,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
      chart40.inclusion (Pi.single j 1) ∈ chart23.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 3,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
        chart40.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart40.space chart23.space chart23.space 4 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart40 chart23 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart40 chart23 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart40 chart23 2 central_top_count
  have hi : chart23.space ≤ chart23.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 3, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_left.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart23.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis11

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
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis14
open BinaryHeisenbergEightNaturalHeads
open BinaryRegularEightNaturalRegistry (chart40 chart23)
def fixed : BinaryCoordinateSpace 8 3 :=
  binaryCoordinateSpaceOfMasks 8 3 (![30,102,135]) (![16,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def factor : (Fin 5 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 5, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }

theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart40.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart40 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem top_count : Fintype.card {i : Fin 32 // ∀ j : Fin 3,
    rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
      chart40.inclusion (Pi.single j 1) ∈ chart40.space} = 32 := by
  decide +kernel

theorem central_top_count : Fintype.card {i : Fin 32 //
    (BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) 1 ∨
     BinaryHeisenbergTopCentralCore.PointEq (BinaryEightOriginalRowActions.heisenbergRow i) BinaryHeisenbergTopCentralCore.z) ∧
    ∀ j : Fin 3,
      rho (BinaryEightOriginalRowActions.heisenbergRow i) (chart40.inclusion (Pi.single j 1)) -
        chart40.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel


theorem coordinate_envelope : BinaryHeisenbergCoordinateTemplate.JointAxisEnvelope
    chart40.space chart23.space chart40.space 4 := by
  have hf := BinaryHeisenbergCoordinateTemplate.fixed_card_le chart40 chart40 fixed complete_fixed
  have ht := BinaryHeisenbergCoordinateTemplate.top_card_le chart40 chart40 32 top_count
  have hz := BinaryHeisenbergCoordinateTemplate.central_top_card_le chart40 chart40 2 central_top_count
  have hi : chart23.space ≤ chart40.space := chart23.le_of_basis_mem _ (by decide +kernel)
  refine ⟨1, 1, ?_, ?_, by decide, by decide, ?_⟩
  · rw [inf_eq_right.mpr hi, chart23.card]
    decide
  · exact (Nat.mul_le_mul hf hz).trans (by rw [chart40.card]; decide)
  · exact Or.inl (chart23.le_of_basis_mem _ (by decide +kernel))

end SymmetricSubgroupAsymptotics.BinaryHeisenberg14FixedAxis14

end

end
