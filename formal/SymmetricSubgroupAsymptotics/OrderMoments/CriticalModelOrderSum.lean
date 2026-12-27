module

public import SymmetricSubgroupAsymptotics.Counting.CriticalModelOrders
public import SymmetricSubgroupAsymptotics.OrderMoments.NoncanonicalOrderSum

@[expose] public section

/-!
# The model subgroups of a critical profile, weighted by their order

Let `p` be a critical profile of rank `R`, and put `t = d8 + e8`. The product quotient of `p`
has a kernel of order `2^t`. So the canonical model subgroups give
`∑ |H|^s = 2^{st} G_R(s) (1 + O(R² 2^{-R/2}))`, and the noncanonical ones give
`O(2^{st} G_R(s) 2^{-(c2/2 + v4 + e8)})` (`criticalModelOrderSum_relative_error`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- A surjection onto `𝔽₂^r` from a group of order `2^{r+t}` has a kernel of order `2^t`. -/
theorem card_ker_of_card_eq {G : Type*} [Group G] {r t : ℕ}
    {π : G →* Multiplicative (Fin r → ZMod 2)} (hπ : Function.Surjective π)
    (hG : Nat.card G = 2 ^ (r + t)) : Nat.card π.ker = 2 ^ t := by
  have h := Subgroup.card_ker_mul_card_of_surjective hπ
  rw [card_multiplicative_binary, hG, pow_add, mul_comm (2 ^ r)] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

theorem criticalOccurrenceProductQuotient_ker_card (p : CriticalProfile) :
    Nat.card (criticalOccurrenceProductQuotient p).ker = 2 ^ p.kernelRank :=
  card_ker_of_card_eq
    (productBinaryQuotient_surjective _ _ _ _ (criticalOccurrenceQuotient_surjective p))
    (criticalOccurrenceProduct_card p)

theorem criticalProfileCoordinateGroup_card (p : CriticalProfile) :
    Nat.card (CriticalProfileCoordinateGroup p) = 2 ^ (p.rank + p.kernelRank) := by
  rw [← criticalOccurrenceProduct_card p]
  exact (Nat.card_congr (criticalProfileProductEquiv p).toEquiv).symm.trans
    (Nat.card_congr (criticalProfileOccurrenceEquiv p).toEquiv)

theorem criticalProductQuotient_ker_card (p : CriticalProfile) :
    Nat.card (criticalProductQuotient p.abelianRank (criticalProfileNonabelianChoice p)).ker =
      2 ^ p.kernelRank := by
  apply card_ker_of_card_eq (criticalProductQuotient_surjective _ _)
  rw [criticalProfile_product_rank]
  exact criticalProfileCoordinateGroup_card p

/-- Transport to the coordinate product keeps the order of a model subgroup. -/
theorem criticalModelSubgroupsEquivCoordinates_card (p : CriticalProfile)
    (K : CriticalModelSubgroups p) :
    Nat.card (criticalModelSubgroupsEquivCoordinates p K).1 = Nat.card K.1 := by
  rw [← criticalModelSubgroupsEquivOccurrences_card p K]
  change Nat.card (((criticalModelSubgroupsEquivProduct p K).1).map
      (criticalProfileProductEquiv p).toMonoidHom) =
    Nat.card (((criticalModelSubgroupsEquivProduct p K).1).map
      (criticalProfileOccurrenceEquiv p).toMonoidHom)
  rw [Subgroup.card_map_of_injective (criticalProfileProductEquiv p).injective,
    Subgroup.card_map_of_injective (criticalProfileOccurrenceEquiv p).injective]

private theorem two_pow_kernel (s t : ℕ) : ((2 ^ t : ℕ) : ℝ) ^ s = (2 : ℝ) ^ (s * t) := by
  push_cast
  rw [← pow_mul, mul_comm]

/-- The canonical model subgroups, weighted by `|H|^s`. -/
theorem criticalCanonicalModel_orderSum_relative_error (s : ℕ) (p : CriticalProfile)
    (hp : 1 ≤ p.rank) :
    |(∑ᶠ K : CriticalCanonicalModelSubgroups p, (Nat.card K.1.1 : ℝ) ^ s) /
        ((2 : ℝ) ^ (s * p.kernelRank) * weightedGaussianSum s p.rank) - 1| ≤
      canonicalOrderConstant s * (p.rank : ℝ) ^ 2 * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) := by
  have h := productCanonical_orderSum_relative_error s hp (CriticalOccurrenceGroup p)
    (criticalOccurrenceRank p) (criticalOccurrenceChart p) (criticalOccurrenceQuotient p)
    (criticalOccurrenceQuotient_surjective p) (fun x ↦ (criticalOccurrenceRank_bounds p x).2)
    (criticalOccurrence_card_le_rank p)
  have hker : (Nat.card (productBinaryQuotient (CriticalOccurrenceGroup p)
      (criticalOccurrenceRank p) (criticalOccurrenceChart p)
      (criticalOccurrenceQuotient p)).ker : ℝ) ^ s = (2 : ℝ) ^ (s * p.kernelRank) := by
    rw [← two_pow_kernel, ← criticalOccurrenceProductQuotient_ker_card p]
    rfl
  rw [hker] at h
  have hsum : (∑ᶠ K : CriticalCanonicalModelSubgroups p, (Nat.card K.1.1 : ℝ) ^ s) =
      ∑ᶠ K : CriticalCanonicalModelSubgroups p,
        (Nat.card (criticalCanonicalModelEquivOccurrences p K).1 : ℝ) ^ s :=
    finsum_congr fun K => by rw [← criticalModelSubgroupsEquivOccurrences_card p K.1]; rfl
  rw [hsum, finsum_comp_equiv (criticalCanonicalModelEquivOccurrences p)
    (f := fun H => (Nat.card H.1 : ℝ) ^ s)]
  exact h

/-- The noncanonical model subgroups, weighted by `|H|^s`. -/
theorem criticalNoncanonicalModel_orderSum_le (s : ℕ) (p : CriticalProfile) :
    ∑ᶠ K : CriticalNoncanonicalModelSubgroups p, (Nat.card K.1.1 : ℝ) ^ s ≤
      (2 : ℝ) ^ (s * p.kernelRank) * (noncanonicalOrderConstant s *
        weightedGaussianSum s p.rank * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
  let f := fun H : CriticalNoncanonicalModelSubgroups p ↦
    (⟨(criticalModelSubgroupsEquivCoordinates p H.1).1, H.2,
      criticalProfileCoordinateFull_nonabelian p _
        (criticalModelSubgroupsEquivCoordinates p H.1).2⟩ :
      CriticalProductNoncanonicalFull p.abelianRank (criticalProfileNonabelianChoice p))
  have hinj : Function.Injective f := by
    intro H K h
    apply Subtype.ext
    apply (criticalModelSubgroupsEquivCoordinates p).injective
    apply Subtype.ext
    exact congrArg (fun L : CriticalProductNoncanonicalFull p.abelianRank
      (criticalProfileNonabelianChoice p) ↦ L.val) h
  have hb := criticalProduct_noncanonical_full_orderSum_le p.abelianRank
    (criticalProfileNonabelianChoice p) s
  rw [criticalProfile_product_loss, criticalProductQuotient_ker_card, two_pow_kernel] at hb
  have hrank : (weightedGaussianSum s (criticalProductRank p.abelianRank
      (criticalProfileNonabelianChoice p)) : ℝ) = weightedGaussianSum s p.rank := by
    rw [criticalProfile_product_rank]
  rw [hrank] at hb
  refine le_trans (finsum_le_of_injective hinj (fun _ => by positivity) (fun K => le_of_eq ?_)) hb
  exact congrArg (fun n : ℕ => (n : ℝ) ^ s) (criticalModelSubgroupsEquivCoordinates_card p K.1).symm

/-- The model subgroups of a critical profile, weighted by `|H|^s`. -/
theorem criticalModelOrderSum_relative_error (s : ℕ) (p : CriticalProfile) (hp : 1 ≤ p.rank) :
    |(∑ᶠ K : CriticalModelSubgroups p, (Nat.card K.1 : ℝ) ^ s) /
        ((2 : ℝ) ^ (s * p.kernelRank) * weightedGaussianSum s p.rank) - 1| ≤
      canonicalOrderConstant s * (p.rank : ℝ) ^ 2 * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) +
        noncanonicalOrderConstant s * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by
  have hG : (0 : ℝ) < weightedGaussianSum s p.rank := by
    exact_mod_cast weightedGaussianSum_pos s p.rank
  have hN : (0 : ℝ) < (2 : ℝ) ^ (s * p.kernelRank) * weightedGaussianSum s p.rank := by
    positivity
  have hsplit := finsum_subtype_add_finsum_subtype (CriticalModelIsCanonical p)
    (fun K : CriticalModelSubgroups p => (Nat.card K.1 : ℝ) ^ s)
  have hA := criticalCanonicalModel_orderSum_relative_error s p hp
  have hB := criticalNoncanonicalModel_orderSum_le s p
  rw [← hsplit]
  set N := (2 : ℝ) ^ (s * p.kernelRank) * weightedGaussianSum s p.rank
  set A := ∑ᶠ K : CriticalCanonicalModelSubgroups p, (Nat.card K.1.1 : ℝ) ^ s
  set B := ∑ᶠ K : CriticalNoncanonicalModelSubgroups p, (Nat.card K.1.1 : ℝ) ^ s
  have hB0 : 0 ≤ B := finsum_nonneg fun _ => by positivity
  have hBN : B / N ≤ noncanonicalOrderConstant s *
      (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by
    rw [div_le_iff₀ hN]
    calc
      B ≤ _ := hB
      _ = _ := by ring
  change |(A + B) / N - 1| ≤ _
  calc
    |(A + B) / N - 1| = |(A / N - 1) + B / N| := by rw [add_div]; ring_nf
    _ ≤ |A / N - 1| + |B / N| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (div_nonneg hB0 hN.le)]
      exact add_le_add hA hBN

end SymmetricSubgroupAsymptotics.OrderMoments

end
