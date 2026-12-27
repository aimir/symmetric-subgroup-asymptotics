module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassStructureCoefficients
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddNilpotentClassFraction
public import SymmetricSubgroupAsymptotics.GroupTheory.StructureStatistics

@[expose] public section

/-!
# The structure of a subgroup in a random conjugacy class

The class form of `StructureStatistics`. Weight the critical profiles `p` of rank `R` by their
class weights and the subspaces `U` of `F_2^R` uniformly. Then the canonical model subgroup over
`U` has the typical structure (`CriticalLiftTypical`) except with probability `O(2^{-cR})`
(`classLift_atypical_weight_le`): the atypical subspaces of one profile are bounded uniformly
(`eventually_lift_atypical_le`), and the two exceptional partial sums of the class weights are
small (`noEightClassCoefficient_le`, `abelianClassCoefficient_le`).

With the class invariant transfer, if the class form of T1 holds, then for even `n`:

* all but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
  2-groups of exponent 4 and nilpotency class 2, with equal derived subgroup, Frattini subgroup
  and center, and with `|H| = 2^{d_2(H)} |Z(H)|`
  (`classCount_not_isCentralFrattiniTwoGroup_le_of_classT1`);
* the mean of `d_2(H)` over the conjugacy classes is `n/4 + O(2^{-cn})`
  (`classBinaryQuotientRankMean_even_of_classT1`).
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Filter Module

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### The atypical subspaces -/

/-- A uniform bound for the subspaces of one profile with an atypical canonical model subgroup. -/
theorem eventually_lift_atypical_le :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ p ∈ criticalProfiles R,
      (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CriticalLiftTypical p U} :
          ℝ) ≤
        K * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) * binarySubspaceCount R +
          (if p.e8 = 0 then (binarySubspaceCount R : ℝ) else 0) +
          2 ^ p.c2 * 4 ^ p.v4 * binarySubspaceCount (R - 1) := by
  obtain ⟨C₁, hC₁, N₁, -, hcan⟩ := criticalCanonicalModelSubgroups_relative_error
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 10))
  obtain ⟨N₇, hN₇⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 20))
  set K₀ : ℝ := eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ) with hK₀def
  have hK₀ : 0 < K₀ := by
    have := euler_positive
    positivity
  refine ⟨C₁ + 4 * K₀ * (2 : ℝ) ^ (11 / 5 : ℝ), by positivity,
    max (max N₁ N₅) (max (max N₆ N₇) 88), fun R hR ↦ ?_⟩
  have hR1 : N₁ ≤ R := by omega
  have hR5 : N₅ ≤ R := by omega
  have hR6 : N₆ ≤ R := by omega
  have hR7 : N₇ ≤ R := by omega
  have hR88 : 88 ≤ R := by omega
  have hRr : (88 : ℝ) ≤ R := by exact_mod_cast hR88
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  -- the exponentials
  set y : ℝ := (2 : ℝ) ^ (-(R : ℝ) / 10 + 11 / 5) with hy
  have hy0 : 0 ≤ y := by positivity
  have hsq : (R : ℝ) * ((R : ℝ) * (2 : ℝ) ^ (-(1 / 10) * (R : ℝ))) ≤
      (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (hN₆ R hR6) hR0
    have h2 := hN₇ R hR7
    have e1 : (2 : ℝ) ^ (-(1 / 10 / 2) * (R : ℝ)) = (2 : ℝ) ^ (-(1 / 20) * (R : ℝ)) := by
      norm_num
    have e2 : (2 : ℝ) ^ (-(1 / 20 / 2) * (R : ℝ)) = (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
      norm_num
    rw [e1] at h1
    rw [e2] at h2
    linarith
  have hRy : (R : ℝ) * ((R : ℝ) * y) ≤
      (2 : ℝ) ^ (11 / 5 : ℝ) * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
    have hy' : y = (2 : ℝ) ^ (11 / 5 : ℝ) * (2 : ℝ) ^ (-(1 / 10) * (R : ℝ)) := by
      rw [hy, ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [hy']
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (11 / 5 : ℝ))
    linarith
  have hsmall : (2 : ℝ) ^ (11 / 5 : ℝ) * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add two_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hRy1 : (R : ℝ) * y ≤ 1 := by
    have h1 : (R : ℝ) * y ≤ (R : ℝ) * ((R : ℝ) * y) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ R by linarith)
        (by positivity : (0 : ℝ) ≤ (R : ℝ) * y)
      linarith
    linarith
  set e : ℝ := C₁ * R * (2 : ℝ) ^ (-(R : ℝ) / 2) + 4 * K₀ * (R * (R * y)) with he
  have he0 : 0 ≤ e := by positivity
  have hx1 : (R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) ≤ (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
    have h := hN₅ R hR5
    refine (le_of_eq (by rw [show -(R : ℝ) / 2 = -(1 / 2) * R by ring])).trans
      (h.trans (two_rpow_mono hR0 (by norm_num)))
  set z : ℝ := (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) with hz
  have he' : e ≤ (C₁ + 4 * K₀ * (2 : ℝ) ^ (11 / 5 : ℝ)) * z := by
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left hx1 hC₁.le
    have h2 := mul_le_mul_of_nonneg_left hRy (by positivity : (0 : ℝ) ≤ 4 * K₀)
    linarith
  intro p hp
  have hpR : p.rank = R := (mem_criticalProfiles R p).mp hp
  have h22 : 22 ≤ p.rank := by omega
  have hrel := hcan p (by omega)
  rw [hpR] at hrel
  refine (card_lift_atypical_le p h22 ?_ he0).trans ?_
  · rw [hpR, ← hK₀def, ← hy]
    have hocc : (Fintype.card (CriticalProfileOccurrence p) : ℝ) ≤ R := by
      have := criticalOccurrence_card_le_rank p
      rw [hpR] at this
      exact_mod_cast this
    have hpow' : (1 + y) ^ Fintype.card (CriticalProfileOccurrence p) - 1 ≤ 2 * (R * y) := by
      have hpow := one_add_pow_sub_one_le hy0
        (m := Fintype.card (CriticalProfileOccurrence p))
        (le_trans (mul_le_mul_of_nonneg_right hocc hy0) hRy1)
      have := mul_le_mul_of_nonneg_right hocc hy0
      linarith
    have hcanon : (binarySubspaceCount R : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p) ≤
        C₁ * R * (2 : ℝ) ^ (-(R : ℝ) / 2) * binarySubspaceCount R := by
      have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hrel).1 hG.le
      have h2 : (Nat.card (CriticalCanonicalModelSubgroups p) : ℝ) / binarySubspaceCount R *
          binarySubspaceCount R = Nat.card (CriticalCanonicalModelSubgroups p) := by
        field_simp
      rw [sub_mul, h2, one_mul] at h1
      linarith
    have hM : ((R : ℝ) + 1) * K₀ ≤ 2 * R * K₀ := by
      have := mul_le_mul_of_nonneg_right (show (R : ℝ) + 1 ≤ 2 * R by linarith) hK₀.le
      linarith
    have hpos1 : (0 : ℝ) ≤ (1 + y) ^ Fintype.card (CriticalProfileOccurrence p) - 1 := by
      have : (1 : ℝ) ≤ (1 + y) ^ Fintype.card (CriticalProfileOccurrence p) :=
        one_le_pow₀ (by linarith)
      linarith
    have hterm : ((R : ℝ) + 1) * K₀ *
        ((1 + y) ^ Fintype.card (CriticalProfileOccurrence p) - 1) * binarySubspaceCount R ≤
        4 * K₀ * (R * (R * y)) * binarySubspaceCount R := by
      have h1 : ((R : ℝ) + 1) * K₀ *
          ((1 + y) ^ Fintype.card (CriticalProfileOccurrence p) - 1) ≤
          (2 * R * K₀) * (2 * (R * y)) :=
        mul_le_mul hM hpow' hpos1 (by positivity)
      have := mul_le_mul_of_nonneg_right h1 hG.le
      linarith
    rw [he]
    linarith
  · rw [hpR]
    have := mul_le_mul_of_nonneg_right he' hG.le
    linarith

/-- With the profiles weighted by their class weights and the subspaces uniformly, the canonical
model subgroup has the typical structure except with probability `O(2^{-cR})`. -/
theorem classLift_atypical_weight_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
          Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CriticalLiftTypical p U} ≤
        K * (2 : ℝ) ^ (-c * R) * (classCoefficient R * binarySubspaceCount R) := by
  obtain ⟨K₁, hK₁, N₁, hprof⟩ := eventually_lift_atypical_le
  obtain ⟨D₂, hD₂, N₂, hnoEight⟩ := noEightClassCoefficient_le
  obtain ⟨D₃, hD₃, N₃, hab⟩ := abelianClassCoefficient_le
  refine ⟨1 / 40, K₁ + D₂ + D₃, by norm_num, by positivity, max N₁ (max N₂ N₃),
    fun R hR ↦ ?_⟩
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hc := classCoefficient_pos R
  have hsum : ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
      Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CriticalLiftTypical p U} ≤
      K₁ * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) * binarySubspaceCount R * classCoefficient R +
        binarySubspaceCount R * noEightClassCoefficient R +
        abelianClassCoefficient R * binarySubspaceCount (R - 1) := by
    calc _ ≤ ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
          (K₁ * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) * binarySubspaceCount R +
            (if p.e8 = 0 then (binarySubspaceCount R : ℝ) else 0) +
            2 ^ p.c2 * 4 ^ p.v4 * binarySubspaceCount (R - 1)) :=
          Finset.sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_left (hprof R (le_trans (le_max_left _ _) hR) p hp)
              (classWeight_nonneg p)
      _ = _ := by
          unfold noEightClassCoefficient abelianClassCoefficient classCoefficient
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _
          split_ifs <;> ring
  have h2 := hnoEight R (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
  have h3 := hab R (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
  have e2 : (2 : ℝ) ^ (-(1 / 8) * (R : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) :=
    two_rpow_mono hR0 (by norm_num)
  have f2 : binarySubspaceCount R * noEightClassCoefficient R ≤
      D₂ * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) * (classCoefficient R * binarySubspaceCount R) := by
    have g1 := mul_le_mul_of_nonneg_left h2 hG.le
    have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hD₂.le)
      (mul_nonneg hc.le hG.le)
    linarith
  have f3 : abelianClassCoefficient R * binarySubspaceCount (R - 1) ≤
      D₃ * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) * (classCoefficient R * binarySubspaceCount R) := by
    have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hD₃.le)
      (mul_nonneg hc.le hG.le)
    linarith
  linarith

/-- A model sum over class weights of terms bounded by `B` that vanish on the subspaces with a
typical canonical model subgroup. -/
theorem classModelSum_abs_le (R : ℕ)
    (φ : ∀ p : CriticalProfile, Submodule (ZMod 2) (Fin p.rank → ZMod 2) → ℝ) (B : ℝ)
    (hB : ∀ p ∈ criticalProfiles R, ∀ U, |φ p U| ≤ B)
    (h0 : ∀ p ∈ criticalProfiles R, ∀ U, CriticalLiftTypical p U → φ p U = 0) :
    |∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * ∑ᶠ U, φ p U| ≤
      B * ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
        Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CriticalLiftTypical p U} := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hw := classWeight_nonneg p
  rw [abs_mul, abs_of_nonneg hw, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (abs_finsum_le_card_of_eq_zero _ _ B (hB p hp) (h0 p hp)) hw

theorem classModelSum_atypical_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∀ (φ : ∀ p : CriticalProfile, Submodule (ZMod 2) (Fin p.rank → ZMod 2) → ℝ) (B : ℝ),
      0 ≤ B → (∀ p ∈ criticalProfiles R, ∀ U, |φ p U| ≤ B) →
      (∀ p ∈ criticalProfiles R, ∀ U, CriticalLiftTypical p U → φ p U = 0) →
      |∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * ∑ᶠ U, φ p U| ≤
        K * B * (2 : ℝ) ^ (-c * R) * (classCoefficient R * binarySubspaceCount R) := by
  obtain ⟨c, K, hc, hK, N, h⟩ := classLift_atypical_weight_le
  refine ⟨c, K, hc, hK, N, fun R hR φ B hB0 hB h0 ↦ ?_⟩
  refine (classModelSum_abs_le R φ B hB h0).trans ?_
  calc _ ≤ B * (K * (2 : ℝ) ^ (-c * R) * (classCoefficient R * binarySubspaceCount R)) :=
        mul_le_mul_of_nonneg_left (h R hR) hB0
    _ = _ := by ring

theorem binaryGaussianSum_eq_subspaceCount (R : ℕ) :
    ((binaryGaussianSum R : ℚ) : ℝ) = (binarySubspaceCount R : ℝ) := by
  exact_mod_cast (binarySubspaceCount_eq_gaussianSum R).symm

/-- The class model mean of `d_2` minus `R/2`. -/
theorem evenClassInvariantModelMean_binaryQuotientRank_sub (R : ℕ) :
    evenClassInvariantModelMean R binaryQuotientRankReal - R / 2 =
      (∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
        ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
          ((binaryQuotientRank (canonicalLift (criticalOccurrenceProductQuotient p) U) : ℝ) -
            finrank (ZMod 2) U)) /
        (classCoefficient R * binarySubspaceCount R) := by
  have hc := classCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hGc : (binarySubspaceCount R : ℝ) * classCoefficient R ≠ 0 := (mul_pos hG hc).ne'
  have hsum : ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
        ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
          ((binaryQuotientRank (canonicalLift (criticalOccurrenceProductQuotient p) U) : ℝ) -
            finrank (ZMod 2) U) =
      ∑ p ∈ criticalProfiles R,
          (p.classWeight : ℝ) * criticalProfileModelSum p binaryQuotientRankReal -
        (R / 2 : ℝ) * binarySubspaceCount R * classCoefficient R := by
    unfold classCoefficient
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hr : p.rank = R := (mem_criticalProfiles R p).mp hp
    have hdim : ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2), (finrank (ZMod 2) U : ℝ) =
        (R / 2 : ℝ) * binarySubspaceCount R := by
      rw [finsum_submodule_finrank_real, hr]
    rw [finsum_sub_of_finite, hdim]
    unfold criticalProfileModelSum binaryQuotientRankReal
    ring
  unfold evenClassInvariantModelMean
  rw [hsum, binaryGaussianSum_eq_subspaceCount, sub_div, mul_comm (classCoefficient R)]
  congr 1
  rw [mul_assoc, mul_div_assoc, div_self hGc, mul_one]

/-! ### The class means -/

/-- If the class form of T1 holds, the mean over the conjugacy classes of subgroups of `S_{2R}`
of an isomorphism invariant `f` with `|f| ≤ B`, which vanishes on the typical canonical model
subgroups, is `O(B 2^{-cR})`. -/
theorem even_classInvariantMean_atypical_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∀ {f : ∀ (G : Type) [Group G], ℝ}, IsGroupInvariant f → ∀ B : ℝ,
      (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) →
      (∀ p ∈ criticalProfiles R, ∀ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
        CriticalLiftTypical p U → f (canonicalLift (criticalOccurrenceProductQuotient p) U) = 0) →
      |classInvariantSum (2 * R) f / subgroupClassCount (2 * R)| ≤
        K * B * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, N₁, htr⟩ := even_classInvariantMean_transfer_of_classT1 hT
  obtain ⟨c₂, K₂, hc₂, hK₂, N₂, hat⟩ := classModelSum_atypical_le
  refine ⟨min c₁ c₂, K₁ + K₂, lt_min hc₁ hc₂, by positivity, max N₁ N₂,
    fun R hR f hf B hB h0 ↦ ?_⟩
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h1 := htr R ((le_max_left _ _).trans hR) hf B hB
  have hc := classCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hcG := mul_pos hc hG
  have h2 := hat R ((le_max_right _ _).trans hR)
    (fun p U ↦ f (canonicalLift (criticalOccurrenceProductQuotient p) U)) B hB0
    (fun p hp U ↦ hB _ (canonicalLift_card_le hp U)) h0
  have hμ : |evenClassInvariantModelMean R f| ≤ K₂ * B * (2 : ℝ) ^ (-c₂ * R) := by
    unfold evenClassInvariantModelMean criticalProfileModelSum
    rw [binaryGaussianSum_eq_subspaceCount, mul_comm (binarySubspaceCount R : ℝ), abs_div,
      abs_of_pos hcG, div_le_iff₀ hcG]
    exact h2
  have e1 : (2 : ℝ) ^ (-c₁ * R) ≤ (2 : ℝ) ^ (-(min c₁ c₂) * R) :=
    two_rpow_mono hR0 (min_le_left _ _)
  have e2 : (2 : ℝ) ^ (-c₂ * R) ≤ (2 : ℝ) ^ (-(min c₁ c₂) * R) :=
    two_rpow_mono hR0 (min_le_right _ _)
  have f1 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hK₁.le hB0)
  have f2 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hK₂.le hB0)
  have htri := abs_sub_abs_le_abs_sub
    (classInvariantSum (2 * R) f / subgroupClassCount (2 * R)) (evenClassInvariantModelMean R f)
  linarith

/-- The class sum of an invariant that is the indicator of a family closed under relabelling is
the number of classes the family meets. -/
theorem classInvariantSum_eq_card_familyClasses (n : ℕ) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) (P : Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : ∀ (σ : Equiv.Perm (Fin n)) H, P H → P (relabelSubgroup σ H))
    (h1 : ∀ H : Subgroup (Equiv.Perm (Fin n)), P H → f H = 1)
    (h0 : ∀ H : Subgroup (Equiv.Perm (Fin n)), ¬ P H → f H = 0) :
    classInvariantSum n f = Nat.card (familyClasses P) := by
  classical
  haveI := finite_subgroup_perm (X := Fin n)
  letI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  have hsplit : classInvariantSum n f =
      ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin n)) // P H}, classTerm 0 H.1 * f H.1 := by
    unfold classInvariantSum
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← Fintype.sum_subtype_add_sum_subtype P (fun H ↦ classTerm 0 H * f H)]
    have hz : ∑ H : {H : Subgroup (Equiv.Perm (Fin n)) // ¬ P H}, classTerm 0 H.1 * f H.1 = 0 :=
      Finset.sum_eq_zero fun H _ ↦ by rw [h0 H.1 H.2, mul_zero]
    rw [hz, add_zero]
  rw [hsplit, sum_classTerm_mul_eq P hP hf]
  refine finsum_eq_card_of_forall_eq_one inferInstance ?_
  rintro ⟨c, H, hH, rfl⟩
  exact (hf.out_subgroupConjClass H).trans (h1 H hH)

theorem atypicalIndicator_eq_one {G : Type} [Group G] (h : ¬ IsCentralFrattiniTwoGroup G) :
    atypicalIndicator G = 1 := by
  unfold atypicalIndicator
  simp [h]

/-- The class sum of the atypical indicator is the number of classes of subgroups that are not
central Frattini 2-groups. -/
theorem classInvariantSum_atypicalIndicator (n : ℕ) :
    classInvariantSum n atypicalIndicator =
      Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
        ¬ IsCentralFrattiniTwoGroup H)) := by
  refine classInvariantSum_eq_card_familyClasses n isGroupInvariant_atypicalIndicator
    (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ IsCentralFrattiniTwoGroup H)
    (fun σ H hH hrel ↦ ?_) (fun H hH ↦ atypicalIndicator_eq_one hH)
    (fun H hH ↦ atypicalIndicator_eq_zero (not_not.mp hH))
  have e := isGroupInvariant_atypicalIndicator.relabel σ H
  rw [atypicalIndicator_eq_zero hrel, atypicalIndicator_eq_one hH] at e
  norm_num at e

/-- If the class form of T1 holds, then for even `n` all but an `O(2^{-cn})` fraction of the
conjugacy classes of subgroups of `S_n` consist of 2-groups of exponent 4 and nilpotency class 2,
with equal derived subgroup, Frattini subgroup and center, and with `|H| = 2^{d_2(H)} |Z(H)|`. -/
theorem classCount_not_isCentralFrattiniTwoGroup_le_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          ¬ IsCentralFrattiniTwoGroup H)) : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := even_classInvariantMean_atypical_of_classT1 hT
  refine ⟨c / 2, K, by positivity, hK, 2 * N, fun n hn hev ↦ ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R, n = 2 * R := by
    obtain ⟨R, hR⟩ := hev
    exact ⟨R, by omega⟩
  have h1 := h R (by omega) isGroupInvariant_atypicalIndicator 1
    (by intro G _ _ _; exact abs_atypicalIndicator_le G)
    (fun p _ U hU ↦ atypicalIndicator_eq_zero hU.1)
  rw [classInvariantSum_atypicalIndicator] at h1
  have hx : (2 : ℝ) ^ (-c * R) = (2 : ℝ) ^ (-(c / 2) * ((2 * R : ℕ) : ℝ)) := by
    push_cast
    congr 1
    ring
  rw [mul_one, hx] at h1
  have hs : 0 < subgroupClassCount (2 * R) :=
    Nat.card_pos_iff.mpr ⟨⟨subgroupConjClass ⊥⟩, inferInstance⟩
  have hs0 : (0 : ℝ) < subgroupClassCount (2 * R) := by exact_mod_cast hs
  rw [← div_le_iff₀ hs0]
  exact (le_abs_self _).trans h1

/-- If the class form of T1 holds, then for even `n` the mean of `d_2(H)` over the conjugacy
classes of subgroups `H` of `S_n` is `n/4 + O(2^{-cn})`. -/
theorem classBinaryQuotientRankMean_even_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |classInvariantSum n binaryQuotientRankReal / subgroupClassCount n - (n : ℝ) / 4| ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, N₁, htr⟩ := even_classInvariantMean_transfer_of_classT1 hT
  obtain ⟨c₂, K₂, hc₂, hK₂, N₂, hat⟩ := classModelSum_atypical_le
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min c₁ c₂ := ⟨_, rfl⟩
  have hc0 : 0 < c := hcdef ▸ lt_min hc₁ hc₂
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by positivity : 0 < c / 2))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by positivity : 0 < c / 2 / 2))
  refine ⟨c / 2 / 2 / 2, K₁ + K₂, by positivity, by positivity,
    2 * max (max N₁ N₂) (max N₃ N₄), fun n hn hev ↦ ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R, n = 2 * R := by
    obtain ⟨R, hR⟩ := hev
    exact ⟨R, by omega⟩
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hB0 : (0 : ℝ) ≤ ((2 * R : ℕ) : ℝ) ^ 2 := by positivity
  have hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial →
      |binaryQuotientRankReal G| ≤ ((2 * R : ℕ) : ℝ) ^ 2 := by
    intro G _ _ hG
    unfold binaryQuotientRankReal
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact binaryQuotientRank_le_sq hG
  have h1 : |classInvariantSum (2 * R) binaryQuotientRankReal / subgroupClassCount (2 * R) -
        evenClassInvariantModelMean R binaryQuotientRankReal| ≤
      K₁ * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c₁ * R) :=
    htr R (by omega) isGroupInvariant_binaryQuotientRankReal _ hB
  have hφB : ∀ p ∈ criticalProfiles R, ∀ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
      |(binaryQuotientRank (canonicalLift (criticalOccurrenceProductQuotient p) U) : ℝ) -
        finrank (ZMod 2) U| ≤ ((2 * R : ℕ) : ℝ) ^ 2 := by
    intro p hp U
    have hr : p.rank = R := (mem_criticalProfiles R p).mp hp
    have hd := binaryQuotientRank_le_sq (canonicalLift_card_le hp U)
    have hU : (finrank (ZMod 2) U : ℝ) ≤ ((2 * R : ℕ) : ℝ) ^ 2 := by
      have e1 : finrank (ZMod 2) U ≤ p.rank := by
        have := Submodule.finrank_le U
        rwa [Module.finrank_fin_fun] at this
      have e2 : p.rank ≤ (2 * R) ^ 2 := by
        rw [hr]
        exact (by omega : R ≤ 2 * R).trans (Nat.le_self_pow two_ne_zero _)
      exact_mod_cast e1.trans e2
    have ha : (0 : ℝ) ≤
        binaryQuotientRank (canonicalLift (criticalOccurrenceProductQuotient p) U) :=
      Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ finrank (ZMod 2) U := Nat.cast_nonneg _
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have h2 := hat R (by omega)
    (fun p U ↦ (binaryQuotientRank (canonicalLift (criticalOccurrenceProductQuotient p) U) : ℝ) -
      finrank (ZMod 2) U) _ hB0 hφB (fun p _ U hU ↦ by rw [hU.2, sub_self])
  have hc := classCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hcG := mul_pos hc hG
  have hμ : |evenClassInvariantModelMean R binaryQuotientRankReal - R / 2| ≤
      K₂ * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c₂ * R) := by
    rw [evenClassInvariantModelMean_binaryQuotientRank_sub, abs_div, abs_of_pos hcG,
      div_le_iff₀ hcG]
    exact h2
  have hn4 : ((2 * R : ℕ) : ℝ) / 4 = (R : ℝ) / 2 := by
    push_cast
    ring
  have e1 : (2 : ℝ) ^ (-c₁ * R) ≤ (2 : ℝ) ^ (-c * R) :=
    two_rpow_mono hR0 (hcdef ▸ min_le_left _ _)
  have e2 : (2 : ℝ) ^ (-c₂ * R) ≤ (2 : ℝ) ^ (-c * R) :=
    two_rpow_mono hR0 (hcdef ▸ min_le_right _ _)
  have hpoly : ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) ≤
      (2 : ℝ) ^ (-(c / 2 / 2 / 2) * ((2 * R : ℕ) : ℝ)) := by
    have e3 := hN₃ (2 * R) (by omega)
    have e4 := hN₄ (2 * R) (by omega)
    have hx : (2 : ℝ) ^ (-c * R) = (2 : ℝ) ^ (-(c / 2) * ((2 * R : ℕ) : ℝ)) := by
      push_cast
      congr 1
      ring
    rw [hx, sq, mul_assoc]
    calc _ ≤ ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ (-(c / 2 / 2) * ((2 * R : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg _)
      _ ≤ _ := e4
  rw [hn4]
  calc _ ≤ |classInvariantSum (2 * R) binaryQuotientRankReal / subgroupClassCount (2 * R) -
          evenClassInvariantModelMean R binaryQuotientRankReal| +
        |evenClassInvariantModelMean R binaryQuotientRankReal - R / 2| := abs_sub_le _ _ _
    _ ≤ K₁ * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) +
        K₂ * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) := by
        have f1 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hK₁.le hB0)
        have f2 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hK₂.le hB0)
        linarith
    _ = (K₁ + K₂) * (((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)

end SymmetricSubgroupAsymptotics
