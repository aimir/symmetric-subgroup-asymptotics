import SymmetricSubgroupAsymptotics.GroupTheory.BlockCosetClassBound
import SymmetricSubgroupAsymptotics.GroupTheory.FourPointPermutationClassBound

/-! The constants for blocks of size two, three and four. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SmallDegreeLocalBounds
open BlockCosetClassBound

theorem localBound_two : LocalBound 2 2 := fun _ _ hY L =>
  SmallPermutationClassBudgets.subgroup_class_card_le_two hY.le L

theorem localBound_three : LocalBound 3 3 := fun _ _ hY L =>
  SmallPermutationClassBudgets.subgroup_class_card_le_three hY.le L

theorem localBound_four : LocalBound 4 5 := fun Y _ hY L =>
  FourPointPermutationClassBound.faithful_action_class_card_le_five L Y hY

theorem centralizerBound_of_fin (a e : ℕ)
    (h : ∀ u : Equiv.Perm (Fin a), u ≠ 1 → Fintype.card {σ : Equiv.Perm (Fin a) // u * σ = σ * u} ≤ e) :
    CentralizerBound a e := by
  intro Y _ hY u hu
  let f : Equiv.Perm Y ≃* Equiv.Perm (Fin a) := (Finite.equivFinOfCardEq hY).permCongrHom
  have hfu : f u ≠ 1 := fun h => hu (f.injective (h.trans f.map_one.symm))
  refine le_trans (le_of_eq ?_) (h (f u) hfu)
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (f.toEquiv.subtypeEquiv fun σ => ?_)
  change u * σ = σ * u ↔ f u * f σ = f σ * f u
  rw [← map_mul, ← map_mul, f.injective.eq_iff]

theorem centralizerBound_two : CentralizerBound 2 2 := centralizerBound_of_fin 2 2 (by decide +kernel)
theorem centralizerBound_three : CentralizerBound 3 3 := centralizerBound_of_fin 3 3 (by decide +kernel)
theorem centralizerBound_four : CentralizerBound 4 8 := centralizerBound_of_fin 4 8 (by decide +kernel)

end SymmetricSubgroupAsymptotics.SmallDegreeLocalBounds
