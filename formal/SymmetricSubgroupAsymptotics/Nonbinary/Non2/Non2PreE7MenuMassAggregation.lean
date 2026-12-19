module

public import SymmetricSubgroupAsymptotics.GroupTheory.GrowingMenuMassEntryCertificate
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7PhysicalFrontier
public import SymmetricSubgroupAsymptotics.Capacity.FusionCarrierIncidence

@[expose] public section

/-!
# Complete original-weight menu aggregation for the pre-E7 frontier

The published labelled transitive-subgroup count controls the number of
restricted pre-E7 action classes.  A fixed first-owner menu changes that
count by only a fixed factor.  Combining this fact with a uniform bound for
one complete axis-envelope entry proves the exact original-normalizer-weighted
mass required by `PreE7NumericalCertificate`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical Pointwise

namespace SymmetricSubgroupAsymptotics

/-- Literal labelled transitive subgroups of the symmetric group on `w`
points.  No quotient by conjugacy is taken in this published counting input. -/
abbrev LabelledTransitiveSubgroup (w : ℕ) :=
  {U : Subgroup (Equiv.Perm (Fin w)) //
    MulAction.IsPretransitive U (Fin w)}

/-- **Published input LIT-TRANSITIVE-COUNT.** Lucchini--Menegazzo--Morigi,
*Asymptotic results for transitive permutation groups*, Bull. London Math.
Soc. 32 (2000), 191--195.  The labelled consequence is stated explicitly in
Roney-Dougal--Tracey (2025), version 1, introduction, p. 2: the number is at
most `2^(b*w^2/sqrt(log w))` for an absolute constant `b`.  We record exactly
the weaker subquadratic consequence used by the menu aggregation. -/
def LucchiniMenegazzoMorigiTransitiveCountInput : Prop :=
  SubquadraticMenuIndexCount LabelledTransitiveSubgroup

namespace Non2UnipotentPrefixFiniteMenu

open RepeatedMarkerOwnerBound

private def non2ActionToLabelled (w : ℕ) :
    Non2TransitiveAction (Fin w) → LabelledTransitiveSubgroup w :=
  fun U => ⟨U.1, U.2.2⟩

private theorem non2ActionToLabelled_injective (w : ℕ) :
    Function.Injective (non2ActionToLabelled w) := by
  intro U V h
  exact Subtype.ext
    (congrArg (fun X : LabelledTransitiveSubgroup w => X.1) h)

/-- Restricting to non-2 actions, quotienting by original ambient conjugacy,
and finally imposing the pre-E7 no-frame predicate can only decrease the
labelled transitive-subgroup count. -/
theorem preE7ActionClass_card_le_labelled (w : ℕ) :
    Nat.card (PreE7ActionClass w) ≤
      Nat.card (LabelledTransitiveSubgroup w) := by
  calc
    Nat.card (PreE7ActionClass w) ≤
        Nat.card (Non2TransitiveActionClass (Fin w)) :=
      Finite.card_subtype_le _
    _ ≤ Nat.card (Non2TransitiveAction (Fin w)) := by
      exact Nat.card_le_card_of_surjective
        (fun U : Non2TransitiveAction (Fin w) =>
          Quotient.mk (non2TransitiveActionSetoid (Fin w)) U)
        Quotient.mk_surjective
    _ ≤ Nat.card (LabelledTransitiveSubgroup w) :=
      Nat.card_le_card_of_injective
        (non2ActionToLabelled w) (non2ActionToLabelled_injective w)

/-- The fixed first-owner label adds only the factor `r+1`; hence the exact
pre-E7 owner/action index inherits the published subquadratic count. -/
theorem preE7FirstOwnerIndex_subquadratic
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput) (r : ℕ) :
    SubquadraticMenuIndexCount
      (fun w => PreE7FirstOwnerIndex (r + 1) w) := by
  intro ε hε
  obtain ⟨B, hB, hcount⟩ := hLMM ε hε
  refine ⟨((r + 1 : ℕ) : ℝ) * B, mul_nonneg (by positivity) hB, ?_⟩
  intro w
  have hpre : (Nat.card (PreE7ActionClass w) : ℝ) ≤
      (Nat.card (LabelledTransitiveSubgroup w) : ℝ) := by
    exact_mod_cast preE7ActionClass_card_le_labelled w
  calc
    (Nat.card (PreE7FirstOwnerIndex (r + 1) w) : ℝ) =
        ((r + 1 : ℕ) : ℝ) * (Nat.card (PreE7ActionClass w) : ℝ) := by
      simp only [PreE7FirstOwnerIndex, Nat.card_prod, Nat.card_fin,
        Nat.cast_mul]
    _ ≤ ((r + 1 : ℕ) : ℝ) *
        (Nat.card (LabelledTransitiveSubgroup w) : ℝ) :=
      mul_le_mul_of_nonneg_left hpre (by positivity)
    _ ≤ ((r + 1 : ℕ) : ℝ) *
        (B * (2 : ℝ) ^ (ε * (w : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hcount w) (by positivity)
    _ = (((r + 1 : ℕ) : ℝ) * B) *
        (2 : ℝ) ^ (ε * (w : ℝ) ^ 2) := by ring

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
