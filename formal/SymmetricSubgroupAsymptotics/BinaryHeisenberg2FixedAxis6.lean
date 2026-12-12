import SymmetricSubgroupAsymptotics.BinaryHeisenbergCoordinateTemplate
import SymmetricSubgroupAsymptotics.BinaryCoordinateFixedTopCardBounds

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
