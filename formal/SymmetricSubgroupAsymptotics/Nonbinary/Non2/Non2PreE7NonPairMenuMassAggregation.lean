module

public import SymmetricSubgroupAsymptotics.GroupTheory.GrowingMenuMassEntryCertificate
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7MenuMassAggregation
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7NonPairPhysicalFrontier

@[expose] public section

/-!
# Original-weight menu aggregation for the non-pair pre-E7 frontier

Restricting the pre-`E7` action index by four further no-frame conditions can
only decrease its cardinality.  Hence the same labelled transitive-action
input turns a uniform one-entry estimate into the complete original-weight
menu mass on the exact non-pair residual.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical Pointwise

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu

open RepeatedMarkerOwnerBound

theorem preE7NonPairActionClass_card_le_preE7 (w : ℕ) :
    Nat.card (PreE7NonPairActionClass w) ≤ Nat.card (PreE7ActionClass w) :=
  Finite.card_subtype_le _

/-- The exact non-pair first-owner index inherits the published
subquadratic action count. -/
theorem preE7NonPairFirstOwnerIndex_subquadratic
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput) (r : ℕ) :
    SubquadraticMenuIndexCount
      (fun w => PreE7NonPairFirstOwnerIndex (r + 1) w) := by
  intro ε hε
  obtain ⟨B, hB, hcount⟩ := hLMM ε hε
  refine ⟨((r + 1 : ℕ) : ℝ) * B, mul_nonneg (by positivity) hB, ?_⟩
  intro w
  have hnonpair : (Nat.card (PreE7NonPairActionClass w) : ℝ) ≤
      (Nat.card (PreE7ActionClass w) : ℝ) := by
    exact_mod_cast preE7NonPairActionClass_card_le_preE7 w
  have hpre : (Nat.card (PreE7ActionClass w) : ℝ) ≤
      (Nat.card (LabelledTransitiveSubgroup w) : ℝ) := by
    exact_mod_cast preE7ActionClass_card_le_labelled w
  calc
    (Nat.card (PreE7NonPairFirstOwnerIndex (r + 1) w) : ℝ) =
        ((r + 1 : ℕ) : ℝ) *
          (Nat.card (PreE7NonPairActionClass w) : ℝ) := by
      simp only [PreE7NonPairFirstOwnerIndex, Nat.card_prod,
        Nat.card_fin, Nat.cast_mul]
    _ ≤ ((r + 1 : ℕ) : ℝ) *
        (Nat.card (LabelledTransitiveSubgroup w) : ℝ) :=
      mul_le_mul_of_nonneg_left (hnonpair.trans hpre) (by positivity)
    _ ≤ ((r + 1 : ℕ) : ℝ) *
        (B * (2 : ℝ) ^ (ε * (w : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hcount w) (by positivity)
    _ = (((r + 1 : ℕ) : ℝ) * B) *
        (2 : ℝ) ^ (ε * (w : ℝ) ^ 2) := by ring

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
