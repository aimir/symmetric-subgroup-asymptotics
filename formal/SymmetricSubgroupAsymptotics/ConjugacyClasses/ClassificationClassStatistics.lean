import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassificationClassCorollaries
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassOrbitEight
import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddNilpotentClassFraction
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassStructureStatistics
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassOrderStatistics
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassOrderLimitLaw

/-!
# The statistics of a random conjugacy class of subgroups from the classification

For a subgroup `G` of `S_n` whose conjugacy class is uniform among the conjugacy classes of
subgroups, the classification of finite simple groups gives the analogues of the corollaries on a
random subgroup, with the changes of the class model:

* all orbits of `G` have length at most 8 and some orbit has length 8 with probability
  `1 - O(2^{-cn})` (`classCount_not_orbit_profile_le_of_cfsg`);
* for odd `n`, `G` is nilpotent with probability `(3n/2)^{-1/4} (1 + O(n^{-1/4}))`
  (`nilpotent_classProbability_odd_of_cfsg`);
* for even `n`, `G` is a 2-group of exponent 4 and class 2 with equal derived subgroup, Frattini
  subgroup and center with probability `1 - O(2^{-cn})`, `E[d_2(G)] = n/4 + O(2^{-cn})` and
  `E[log₂ |Z(G)|] = n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 - 35/24 + O(n^{-1/4})`;
* `E[log₂ |G|] = 3n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 + γ̃_n + O(n^{-1/4})` with `γ̃_n = -35/24`
  for even `n` and `log₂ 3 - 25/12` for odd `n`, `Var(log₂ |G|) = (7/8)√(n/6) + O(n^{1/4})`, and
  `(log₂ |G| - E[log₂ |G|])/(49n/384)^{1/4}` converges in distribution to a standard normal
  variable.

The other parts are in `ClassificationClassCorollaries`. Each statement is the one proved from the
class form of T1, written as a mean over the conjugacy classes `q` of a function of the
representative `q.out` (`classInvariantSum_eq_finsum_classes`), or as the number of classes whose
representative has a property (`card_out_le_of_card_familyClasses_le`,
`card_out_eq_card_familyClasses`), with `subgroupConjClassCount n` classes in all.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter

namespace SymmetricSubgroupAsymptotics

/-- The class sum of the indicator of an isomorphism-invariant property is the number of
conjugacy classes of subgroups with the property. -/
theorem classInvariantSum_indicator_eq_card (n : ℕ) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) (P : ∀ (G : Type) [Group G], Prop)
    (h1 : ∀ (G : Type) [Group G], P G → f G = 1) (h0 : ∀ (G : Type) [Group G], ¬ P G → f G = 0) :
    classInvariantSum n f =
      Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ P H)) := by
  refine classInvariantSum_eq_card_familyClasses n hf (fun H ↦ P H) ?_ (fun H ↦ h1 H)
    (fun H ↦ h0 H)
  intro σ H hH
  by_contra hc
  have e1 := h1 H hH
  have e0 := h0 _ hc
  rw [hf.relabel, e1] at e0
  exact one_ne_zero e0

end SymmetricSubgroupAsymptotics

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
subgroups with an orbit of length 8, from the classification of finite simple groups. -/
theorem classCount_no_orbit_eight_le_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) //
          ¬ ∃ x : Fin n, (MulAction.orbit q.out x).ncard = 8} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := classCount_no_orbit_eight_le_of_classT1 (classT1_of_cfsg hCFSG)
  exact ⟨c, K, hc, hK, N, fun n hn ↦ (card_out_le_of_card_familyClasses_le (h n hn) :)⟩

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
subgroups with all orbits of length at most 8 and some orbit of length 8, from the classification
of finite simple groups. -/
theorem classCount_not_orbit_profile_le_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) //
          ¬ ((∀ x : Fin n, (MulAction.orbit q.out x).ncard ≤ 8) ∧
            ∃ x : Fin n, (MulAction.orbit q.out x).ncard = 8)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ :=
    classCount_not_orbit_profile_le_of_classT1 (classT1_of_cfsg hCFSG)
  exact ⟨c, K, hc, hK, N, fun n hn ↦ (card_out_le_of_card_familyClasses_le (h n hn) :)⟩

/-- For odd `n`, the fraction of the conjugacy classes of subgroups of `S_n` that consist of
nilpotent groups is `(3n/2)^{-1/4} (1 + O(n^{-1/4}))`, from the classification of finite simple
groups. -/
theorem nilpotent_classProbability_odd_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(Nat.card {q : SubgroupConjClasses (Fin n) // Group.IsNilpotent q.out} : ℝ) /
            subgroupConjClassCount n / (3 * (n : ℝ) / 2) ^ (-(1 / 4 : ℝ)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, N, h⟩ := nilpotent_classProbability_odd_of_classT1 (classT1_of_cfsg hCFSG)
  refine ⟨C, hC, N, fun n hn ho ↦ ?_⟩
  have heq : classInvariantSum n nilpotentIndicator =
      Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ Group.IsNilpotent H)) :=
    classInvariantSum_indicator_eq_card n isGroupInvariant_nilpotentIndicator
      (fun G _ ↦ Group.IsNilpotent G) (fun G _ h ↦ nilpotentIndicator_of_isNilpotent G h)
      (fun G _ h ↦ nilpotentIndicator_of_not_isNilpotent G h)
  have hP : ∀ (σ : Equiv.Perm (Fin n)) (H : Subgroup (Equiv.Perm (Fin n))),
      Group.IsNilpotent H → Group.IsNilpotent (relabelSubgroup σ H) := by
    intro σ H hH
    by_contra hc
    have e := isGroupInvariant_nilpotentIndicator.relabel σ H
    rw [nilpotentIndicator_of_not_isNilpotent _ hc, nilpotentIndicator_of_isNilpotent _ hH] at e
    norm_num at e
  have hcard : (Nat.card {q : SubgroupConjClasses (Fin n) // Group.IsNilpotent q.out} : ℝ) =
      classInvariantSum n nilpotentIndicator := by
    rw [heq]
    exact_mod_cast card_out_eq_card_familyClasses n
      (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ Group.IsNilpotent H) hP
  rw [hcard]
  exact h n hn ho

/-- For even `n`, all but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n`
consist of 2-groups of exponent 4 and nilpotency class 2 whose derived subgroup, Frattini subgroup
and center are equal, with `|H| = 2^{d_2(H)} |Z(H)|`, from the classification of finite simple
groups. -/
theorem classCount_not_isCentralFrattiniTwoGroup_le_of_cfsg
    (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ (IsPGroup 2 q.out ∧
          Monoid.exponent q.out = 4 ∧
          (∃ _ : Group.IsNilpotent q.out, Group.nilpotencyClass q.out = 2) ∧
          commutator q.out = frattini q.out ∧ frattini q.out = Subgroup.center q.out ∧
          Nat.card q.out = 2 ^ binaryQuotientRank q.out *
            Nat.card (Subgroup.center q.out))} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ :=
    classCount_not_isCentralFrattiniTwoGroup_le_of_classT1 (classT1_of_cfsg hCFSG)
  exact ⟨c, K, hc, hK, N, fun n hn he ↦ (card_out_le_of_card_familyClasses_le (h n hn he) :)⟩

/-- For even `n`, the mean of `d_2(H)` over the conjugacy classes of subgroups `H` of `S_n` is
`n/4 + O(2^{-cn})`, from the classification of finite simple groups. -/
theorem classBinaryQuotientRankMean_even_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), (binaryQuotientRank q.out : ℝ)) /
          subgroupConjClassCount n - (n : ℝ) / 4| ≤ K * (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨c, K, hc, hK, N, h⟩ :=
    classBinaryQuotientRankMean_even_of_classT1 (classT1_of_cfsg hCFSG)
  refine ⟨c, K, hc, hK, N, fun n hn he ↦ ?_⟩
  have heq : classInvariantSum n binaryQuotientRankReal =
      ∑ᶠ q : SubgroupConjClasses (Fin n), (binaryQuotientRank q.out : ℝ) :=
    classInvariantSum_eq_finsum_classes n isGroupInvariant_binaryQuotientRankReal
  rw [← heq]
  exact h n hn he

/-- For even `n`, the mean of `log₂ |Z(H)|` over the conjugacy classes of subgroups `H` of `S_n`
is `n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 - 35/24 + O(n^{-1/4})`, from the classification of finite
simple groups. -/
theorem classCenterLogMean_even_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card (Subgroup.center q.out))) /
            subgroupConjClassCount n -
          ((n : ℝ) / 8 + 5 / 4 * Real.sqrt ((n : ℝ) / 6) -
            (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) / 4 - 35 / 24)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, N, h⟩ := classCenterLogMean_even_of_classT1 (classT1_of_cfsg hCFSG)
  refine ⟨C, hC, N, fun n hn he ↦ ?_⟩
  have hf : IsGroupInvariant (fun G _ ↦ Real.logb 2 (Nat.card (Subgroup.center G))) := by
    intro G H _ _ e
    show Real.logb 2 (Nat.card (Subgroup.center G)) = Real.logb 2 (Nat.card (Subgroup.center H))
    rw [card_center_congr e]
  have heq : classInvariantSum n (fun G _ ↦ Real.logb 2 (Nat.card (Subgroup.center G))) =
      ∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card (Subgroup.center q.out)) :=
    classInvariantSum_eq_finsum_classes n hf
  rw [← heq]
  exact h n hn he

/-- For even `n`, the mean of `log₂ |G|` over the conjugacy classes of subgroups `G` of `S_n` is
`3n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 - 35/24 + O(n^{-1/4})`, from the classification of finite
simple groups. -/
theorem classOrderLogMean_even_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q.out)) /
            subgroupConjClassCount n -
          (3 * (n : ℝ) / 8 + 5 / 4 * Real.sqrt ((n : ℝ) / 6) -
            (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) / 4 - 35 / 24)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, N, h⟩ := classOrderLogMean_even_of_classT1 (classT1_of_cfsg hCFSG)
  refine ⟨C, hC, N, fun n hn he ↦ ?_⟩
  have heq : classInvariantSum n (orderInvariant fun M ↦ Real.logb 2 M) =
      ∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q.out) :=
    classInvariantSum_eq_finsum_classes n (isGroupInvariant_orderInvariant _)
  rw [← heq]
  exact h n hn he

/-- For odd `n`, the mean of `log₂ |G|` over the conjugacy classes of subgroups `G` of `S_n` is
`3n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 + log₂ 3 - 25/12 + O(n^{-1/4})`, from the classification of
finite simple groups. -/
theorem classOrderLogMean_odd_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q.out)) /
            subgroupConjClassCount n -
          (3 * (n : ℝ) / 8 + 5 / 4 * Real.sqrt ((n : ℝ) / 6) -
            (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) / 4 + Real.logb 2 3 - 25 / 12)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, N, h⟩ := classOrderLogMean_odd_of_classT1 (classT1_of_cfsg hCFSG)
  refine ⟨C, hC, N, fun n hn ho ↦ ?_⟩
  have heq : classInvariantSum n (orderInvariant fun M ↦ Real.logb 2 M) =
      ∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q.out) :=
    classInvariantSum_eq_finsum_classes n (isGroupInvariant_orderInvariant _)
  rw [← heq]
  exact h n hn ho

/-- The variance of `log₂ |G|` over the conjugacy classes of subgroups `G` of `S_n` is
`(7/8)√(n/6) + O(n^{1/4})`, from the classification of finite simple groups. -/
theorem classOrderLogVariance_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), (Real.logb 2 (Nat.card q.out) -
            (∑ᶠ q' : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q'.out)) /
              subgroupConjClassCount n) ^ 2) / subgroupConjClassCount n -
          7 / 8 * Real.sqrt ((n : ℝ) / 6)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, N, h⟩ := classOrderLogVariance_of_classT1 (classT1_of_cfsg hCFSG)
  refine ⟨C, hC, N, fun n hn ↦ ?_⟩
  have hmean : classInvariantSum n (orderInvariant fun M ↦ Real.logb 2 M) =
      ∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q.out) :=
    classInvariantSum_eq_finsum_classes n (isGroupInvariant_orderInvariant _)
  have hvar := classInvariantSum_eq_finsum_classes n (isGroupInvariant_orderInvariant fun M ↦
    (Real.logb 2 M - (∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q.out)) /
      subgroupClassCount n) ^ 2)
  have h' := h n hn
  rw [hmean, hvar] at h'
  exact h'

/-- `(log₂ |G| - E[log₂ |G|]) / (49n/384)^{1/4}`, for a uniform random conjugacy class of
subgroups `G` of `S_n`, converges in distribution to a standard normal variable, from the
classification of finite simple groups. -/
theorem classOrderLogLimitLaw_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ μ : ℕ → MeasureTheory.ProbabilityMeasure ℝ,
      (∀ n : ℕ, (μ n : MeasureTheory.Measure ℝ) = (subgroupConjClassCount n : ENNReal)⁻¹ •
        MeasureTheory.Measure.sum (fun q : SubgroupConjClasses (Fin n) ↦
          MeasureTheory.Measure.dirac ((Real.logb 2 (Nat.card q.out) -
              (∑ᶠ q' : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q'.out)) /
                subgroupConjClassCount n) / (49 * (n : ℝ) / 384) ^ (1 / 4 : ℝ)))) ∧
      Tendsto μ atTop (nhds ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) :=
  classOrderLogLimitLaw_of_classT1 (classT1_of_cfsg hCFSG)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end
