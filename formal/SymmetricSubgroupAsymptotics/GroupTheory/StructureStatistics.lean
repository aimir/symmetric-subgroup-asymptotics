module

public import SymmetricSubgroupAsymptotics.GroupTheory.InvariantTransfer
public import SymmetricSubgroupAsymptotics.Counting.CriticalStructureExceptions
public import SymmetricSubgroupAsymptotics.GroupTheory.OrderStatistics

@[expose] public section

/-!
# The structure of a random subgroup of `S_n` for even `n`

Let `n` be even and `H` a uniformly random subgroup of `S_n`. If T1 holds, then:

- with probability `1 - O(2^{-cn})`, `H` is a 2-group of exponent 4 and nilpotency class 2, its
  derived subgroup, its Frattini subgroup and its center are equal, and
  `|H| = 2^{d_2(H)} |Z(H)|` (`card_not_isCentralFrattiniTwoGroup_le_of_T1`);
- `E[d_2(H)] = n/4 + O(2^{-cn})` (`binaryQuotientRankMean_even_of_T1`);
- `E[log₂ |Z(H)|] = n/8 + √(n/12) - (48n)^{1/4}/8 - 2/3 + O(n^{-1/4})`
  (`centerLogMean_even_of_T1`).

Each of `1_{H atypical}`, `d_2(H)` and `log₂ |Z(H)| - log₂ |H| + d_2(H)` is an isomorphism
invariant, so `even_invariantMean_transfer_of_T1` reduces its mean to the model mean. In the model,
the canonical model subgroup over `U` has the typical structure and `d_2 = dim U`, except with
probability `O(2^{-cR})` (`criticalLift_atypical_weight_le`). The mean of `dim U` over the
subspaces of `F_2^R` is `R/2`, and the mean of `log₂ |H|` is `orderLogMean_even_of_T1`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Filter Module

namespace SymmetricSubgroupAsymptotics

/-! ### Bounds for `d_2` -/

theorem two_pow_binaryQuotientRank_le (G : Type*) [Group G] [Finite G] :
    2 ^ binaryQuotientRank G ≤ Nat.card G := by
  have hmem : ∀ d ∈ {d : ℕ | ∃ f : G →* Multiplicative (Fin d → ZMod 2),
      Function.Surjective f}, 2 ^ d ≤ Nat.card G := by
    rintro d ⟨f, hf⟩
    rw [← card_multiplicative_binary d]
    exact Nat.card_le_card_of_surjective f hf
  unfold binaryQuotientRank
  apply hmem
  apply Nat.sSup_mem
  · exact ⟨0, 1, fun y ↦ ⟨1, Multiplicative.toAdd.injective (funext fun i ↦ i.elim0)⟩⟩
  · exact ⟨Nat.card G, fun d hd ↦ (Nat.lt_two_pow_self (n := d)).le.trans (hmem d hd)⟩

theorem binaryQuotientRank_le_sq {G : Type*} [Group G] [Finite G] {n : ℕ}
    (h : Nat.card G ≤ n.factorial) : (binaryQuotientRank G : ℝ) ≤ (n : ℝ) ^ 2 := by
  haveI : Nonempty G := ⟨1⟩
  have h1 : 1 ≤ Nat.card G := Nat.card_pos
  have h2 : (2 : ℝ) ^ binaryQuotientRank G ≤ Nat.card G := by
    exact_mod_cast two_pow_binaryQuotientRank_le G
  have h3 : (binaryQuotientRank G : ℝ) ≤ Real.logb 2 (Nat.card G) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr h1), Real.rpow_natCast]
    exact h2
  exact h3.trans ((le_abs_self _).trans (abs_logb_le_sq h1 h))

/-! ### The invariants -/

open Classical in
/-- `1` if `G` lacks the typical structure, `0` if it has it. -/
def atypicalIndicator (G : Type) [Group G] : ℝ :=
  if IsCentralFrattiniTwoGroup G then 0 else 1

/-- `d_2(G)`, as a real number. -/
def binaryQuotientRankReal (G : Type) [Group G] : ℝ :=
  binaryQuotientRank G

/-- `log₂ |Z(G)| - log₂ |G| + d_2(G)`, which is zero when `|G| = 2^{d_2(G)} |Z(G)|`. -/
def centerDefect (G : Type) [Group G] : ℝ :=
  Real.logb 2 (Nat.card (Subgroup.center G)) - Real.logb 2 (Nat.card G) + binaryQuotientRank G

theorem isGroupInvariant_atypicalIndicator : IsGroupInvariant atypicalIndicator := by
  intro G H _ _ e
  unfold atypicalIndicator
  by_cases h : IsCentralFrattiniTwoGroup G
  · rw [if_pos h, if_pos ((isCentralFrattiniTwoGroup_congr e).mp h)]
  · rw [if_neg h, if_neg (fun h' ↦ h ((isCentralFrattiniTwoGroup_congr e).mpr h'))]

theorem isGroupInvariant_binaryQuotientRankReal : IsGroupInvariant binaryQuotientRankReal := by
  intro G H _ _ e
  unfold binaryQuotientRankReal
  rw [binaryQuotientRank_congr e]

theorem card_center_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (Subgroup.center G) = Nat.card (Subgroup.center H) := by
  rw [← map_center_of_mulEquiv e, Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective]

theorem isGroupInvariant_centerDefect : IsGroupInvariant centerDefect := by
  intro G H _ _ e
  unfold centerDefect
  rw [card_center_congr e, Nat.card_congr e.toEquiv, binaryQuotientRank_congr e]

theorem abs_atypicalIndicator_le (G : Type) [Group G] : |atypicalIndicator G| ≤ 1 := by
  unfold atypicalIndicator
  split_ifs <;> norm_num

theorem atypicalIndicator_eq_zero {G : Type} [Group G] (h : IsCentralFrattiniTwoGroup G) :
    atypicalIndicator G = 0 := by
  unfold atypicalIndicator
  rw [if_pos h]

theorem centerDefect_eq_zero {G : Type} [Group G] [Finite G] (h : IsCentralFrattiniTwoGroup G) :
    centerDefect G = 0 := by
  have hZ : (0 : ℝ) < Nat.card (Subgroup.center G) := Nat.cast_pos.mpr Nat.card_pos
  unfold centerDefect
  rw [h.2.2.2.2.2]
  push_cast
  rw [Real.logb_mul (by positivity) hZ.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  ring

theorem abs_centerDefect_le {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G ≤ n.factorial) : |centerDefect G| ≤ 3 * (n : ℝ) ^ 2 := by
  have hG1 : 1 ≤ Nat.card G := Nat.card_pos
  have hZ1 : 1 ≤ Nat.card (Subgroup.center G) := Nat.card_pos
  have e1 := abs_logb_le_sq hZ1 ((Subgroup.card_le_card_group _).trans hG)
  have e2 := abs_logb_le_sq hG1 hG
  have e3 := binaryQuotientRank_le_sq hG
  have e4 : (0 : ℝ) ≤ binaryQuotientRank G := Nat.cast_nonneg _
  obtain ⟨e1a, e1b⟩ := abs_le.mp e1
  obtain ⟨e2a, e2b⟩ := abs_le.mp e2
  unfold centerDefect
  rw [abs_le]
  constructor <;> linarith

/-! ### Finite sums -/

theorem finsum_sub_of_finite {α : Type*} [Finite α] (f g : α → ℝ) :
    ∑ᶠ x, (f x - g x) = ∑ᶠ x, f x - ∑ᶠ x, g x := by
  haveI : Fintype α := Fintype.ofFinite α
  simp only [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib]

theorem finsum_add_of_finite {α : Type*} [Finite α] (f g : α → ℝ) :
    ∑ᶠ x, (f x + g x) = ∑ᶠ x, f x + ∑ᶠ x, g x := by
  haveI : Fintype α := Fintype.ofFinite α
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

/-- A sum of terms bounded by `B`, which vanish where `Q` holds. -/
theorem abs_finsum_le_card_of_eq_zero {α : Type*} [Finite α] (φ : α → ℝ) (Q : α → Prop)
    (B : ℝ) (hB : ∀ x, |φ x| ≤ B) (h0 : ∀ x, Q x → φ x = 0) :
    |∑ᶠ x, φ x| ≤ B * Nat.card {x // ¬ Q x} := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  by_cases h : Q x
  · simp [h, h0 x h]
  · simpa [h] using hB x

theorem finsum_atypicalIndicator (n : ℕ) :
    ∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), atypicalIndicator H =
      Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCentralFrattiniTwoGroup H} := by
  classical
  haveI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro H _
  unfold atypicalIndicator
  by_cases h : IsCentralFrattiniTwoGroup H <;> simp [h]

theorem finsum_logb_center (n : ℕ) :
    ∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card (Subgroup.center H)) =
      (∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card H)) -
        (∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (binaryQuotientRank H : ℝ)) +
        ∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), centerDefect H := by
  rw [← finsum_sub_of_finite, ← finsum_add_of_finite]
  apply finsum_congr
  intro H
  unfold centerDefect
  ring

theorem finsum_submodule_finrank_real (r : ℕ) :
    ∑ᶠ U : Submodule (ZMod 2) (Fin r → ZMod 2), (finrank (ZMod 2) U : ℝ) =
      (r / 2 : ℝ) * binarySubspaceCount r :=
  (finsum_submodule_finrank r (fun k ↦ (k : ℝ))).trans (gaussianCoefficient_sum_mul_dim r)

/-! ### The model -/

theorem canonicalLift_card_le {R : ℕ} {p : CriticalProfile} (hp : p ∈ criticalProfiles R)
    (U : Submodule (ZMod 2) (Fin p.rank → ZMod 2)) :
    Nat.card (canonicalLift (criticalOccurrenceProductQuotient p) U) ≤ (2 * R).factorial := by
  have hr : p.rank = R := (mem_criticalProfiles R p).mp hp
  exact ((Subgroup.card_le_card_group _).trans (criticalOccurrenceProduct_card_le p)).trans
    (le_of_eq (by rw [hr]))

/-- A weighted model sum of terms bounded by `B` that vanish on the subspaces with a typical
canonical model subgroup. -/
theorem weightedModelSum_abs_le (R : ℕ)
    (φ : ∀ p : CriticalProfile, Submodule (ZMod 2) (Fin p.rank → ZMod 2) → ℝ) (B : ℝ)
    (hB : ∀ p ∈ criticalProfiles R, ∀ U, |φ p U| ≤ B)
    (h0 : ∀ p ∈ criticalProfiles R, ∀ U, CriticalLiftTypical p U → φ p U = 0) :
    |∑ p ∈ criticalProfiles R, (p.weight : ℝ) * ∑ᶠ U, φ p U| ≤
      B * ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
        Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CriticalLiftTypical p U} := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hw := profileWeight_nonneg_real p
  rw [abs_mul, abs_of_nonneg hw, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (abs_finsum_le_card_of_eq_zero _ _ B (hB p hp) (h0 p hp)) hw

theorem weightedModelSum_atypical_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∀ (φ : ∀ p : CriticalProfile, Submodule (ZMod 2) (Fin p.rank → ZMod 2) → ℝ) (B : ℝ),
      0 ≤ B → (∀ p ∈ criticalProfiles R, ∀ U, |φ p U| ≤ B) →
      (∀ p ∈ criticalProfiles R, ∀ U, CriticalLiftTypical p U → φ p U = 0) →
      |∑ p ∈ criticalProfiles R, (p.weight : ℝ) * ∑ᶠ U, φ p U| ≤
        K * B * (2 : ℝ) ^ (-c * R) * ((criticalCoefficient R : ℝ) * binarySubspaceCount R) := by
  obtain ⟨c, K, hc, hK, N, h⟩ := criticalLift_atypical_weight_le
  refine ⟨c, K, hc, hK, N, fun R hR φ B hB0 hB h0 ↦ ?_⟩
  refine (weightedModelSum_abs_le R φ B hB h0).trans ?_
  calc _ ≤ B * (K * (2 : ℝ) ^ (-c * R) *
        ((criticalCoefficient R : ℝ) * binarySubspaceCount R)) :=
        mul_le_mul_of_nonneg_left (h R hR) hB0
    _ = _ := by ring

/-- The model mean of `d_2` minus `R/2`. -/
theorem evenInvariantModelMean_binaryQuotientRank_sub (R : ℕ) :
    evenInvariantModelMean R binaryQuotientRankReal - R / 2 =
      (∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
        ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
          ((binaryQuotientRank (canonicalLift (criticalOccurrenceProductQuotient p) U) : ℝ) -
            finrank (ZMod 2) U)) /
        ((criticalCoefficient R : ℝ) * binarySubspaceCount R) := by
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hsum : ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
        ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
          ((binaryQuotientRank (canonicalLift (criticalOccurrenceProductQuotient p) U) : ℝ) -
            finrank (ZMod 2) U) =
      ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
        ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
          binaryQuotientRankReal (canonicalLift (criticalOccurrenceProductQuotient p) U) -
      (R / 2 : ℝ) * binarySubspaceCount R * criticalCoefficient R := by
    rw [← profileWeight_sum_real, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hr : p.rank = R := (mem_criticalProfiles R p).mp hp
    have hdim : ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2), (finrank (ZMod 2) U : ℝ) =
        (R / 2 : ℝ) * binarySubspaceCount R := by
      rw [finsum_submodule_finrank_real, hr]
    rw [finsum_sub_of_finite, hdim]
    unfold binaryQuotientRankReal
    ring
  unfold evenInvariantModelMean
  rw [hsum, eq_div_iff (mul_pos hc hG).ne', sub_mul, div_mul_cancel₀ _ (mul_pos hc hG).ne']
  ring

/-! ### The means -/

/-- If T1 holds, the mean over the subgroups of `S_{2R}` of an isomorphism invariant `f` with
`|f| ≤ B`, which vanishes on the typical canonical model subgroups, is `O(B 2^{-cR})`. -/
theorem even_invariantMean_atypical_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∀ {f : ∀ (G : Type) [Group G], ℝ}, IsGroupInvariant f → ∀ B : ℝ,
      (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) →
      (∀ p ∈ criticalProfiles R, ∀ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
        CriticalLiftTypical p U → f (canonicalLift (criticalOccurrenceProductQuotient p) U) = 0) →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), f H) / subgroupCount (2 * R)| ≤
        K * B * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, N₁, htr⟩ := even_invariantMean_transfer_of_T1 hT1
  obtain ⟨c₂, K₂, hc₂, hK₂, N₂, hat⟩ := weightedModelSum_atypical_le
  refine ⟨min c₁ c₂, K₁ + K₂, lt_min hc₁ hc₂, by positivity, max N₁ N₂,
    fun R hR f hf B hB h0 ↦ ?_⟩
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h1 := htr R ((le_max_left _ _).trans hR) hf B hB
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hcG := mul_pos hc hG
  have h2 := hat R ((le_max_right _ _).trans hR)
    (fun p U ↦ f (canonicalLift (criticalOccurrenceProductQuotient p) U)) B hB0
    (fun p hp U ↦ hB _ (canonicalLift_card_le hp U)) h0
  have hμ : |evenInvariantModelMean R f| ≤ K₂ * B * (2 : ℝ) ^ (-c₂ * R) := by
    unfold evenInvariantModelMean
    rw [abs_div, abs_of_pos hcG, div_le_iff₀ hcG]
    exact h2
  have e1 : (2 : ℝ) ^ (-c₁ * R) ≤ (2 : ℝ) ^ (-(min c₁ c₂) * R) :=
    two_rpow_mono hR0 (min_le_left _ _)
  have e2 : (2 : ℝ) ^ (-c₂ * R) ≤ (2 : ℝ) ^ (-(min c₁ c₂) * R) :=
    two_rpow_mono hR0 (min_le_right _ _)
  have f1 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hK₁.le hB0)
  have f2 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hK₂.le hB0)
  have htri := abs_sub_abs_le_abs_sub
    ((∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), f H) / subgroupCount (2 * R))
    (evenInvariantModelMean R f)
  linarith

/-- If T1 holds, then for even `n` all but an `O(2^{-cn})` fraction of the subgroups `H` of `S_n`
are 2-groups of exponent 4 and nilpotency class 2, with equal derived subgroup, Frattini subgroup
and center, and with `|H| = 2^{d_2(H)} |Z(H)|`. -/
theorem card_not_isCentralFrattiniTwoGroup_le_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCentralFrattiniTwoGroup H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := even_invariantMean_atypical_of_T1 hT1
  refine ⟨c / 2, K, by positivity, hK, 2 * N, fun n hn hev ↦ ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R, n = 2 * R := by
    obtain ⟨R, hR⟩ := hev
    exact ⟨R, by omega⟩
  have h1 := h R (by omega) isGroupInvariant_atypicalIndicator 1
    (by intro G _ _ _; exact abs_atypicalIndicator_le G)
    (fun p _ U hU ↦ atypicalIndicator_eq_zero hU.1)
  rw [finsum_atypicalIndicator] at h1
  have hx : (2 : ℝ) ^ (-c * R) = (2 : ℝ) ^ (-(c / 2) * ((2 * R : ℕ) : ℝ)) := by
    push_cast
    congr 1
    ring
  rw [mul_one, hx] at h1
  have hs0 : (0 : ℝ) < subgroupCount (2 * R) :=
    Nat.cast_pos.mpr (show 0 < subgroupCount (2 * R) from Nat.card_pos)
  rw [← div_le_iff₀ hs0]
  exact (le_abs_self _).trans h1

/-- If T1 holds, then for even `n` the mean of `d_2(H)` over the subgroups `H` of `S_n` is
`n/4 + O(2^{-cn})`. -/
theorem binaryQuotientRankMean_even_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (binaryQuotientRank H : ℝ)) / subgroupCount n -
          (n : ℝ) / 4| ≤ K * (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, N₁, htr⟩ := even_invariantMean_transfer_of_T1 hT1
  obtain ⟨c₂, K₂, hc₂, hK₂, N₂, hat⟩ := weightedModelSum_atypical_le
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
  have h1 : |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), (binaryQuotientRank H : ℝ)) /
        subgroupCount (2 * R) - evenInvariantModelMean R binaryQuotientRankReal| ≤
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
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hcG := mul_pos hc hG
  have hμ : |evenInvariantModelMean R binaryQuotientRankReal - R / 2| ≤
      K₂ * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c₂ * R) := by
    rw [evenInvariantModelMean_binaryQuotientRank_sub, abs_div, abs_of_pos hcG, div_le_iff₀ hcG]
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
  calc _ ≤ |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), (binaryQuotientRank H : ℝ)) /
          subgroupCount (2 * R) - evenInvariantModelMean R binaryQuotientRankReal| +
        |evenInvariantModelMean R binaryQuotientRankReal - R / 2| := abs_sub_le _ _ _
    _ ≤ K₁ * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) +
        K₂ * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) := by
        have f1 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hK₁.le hB0)
        have f2 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hK₂.le hB0)
        linarith
    _ = (K₁ + K₂) * (((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)

/-- If T1 holds, then for even `n` the mean of `log₂ |Z(H)|` over the subgroups `H` of `S_n` is
`n/8 + √(n/12) - (48n)^{1/4}/8 - 2/3 + O(n^{-1/4})`. -/
theorem centerLogMean_even_of_T1 (hT1 : T1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card (Subgroup.center H))) /
            subgroupCount n -
          ((n : ℝ) / 8 + Real.sqrt ((n : ℝ) / 12) - (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 8 - 2 / 3)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨CG, hCG, NG, hG⟩ := orderLogMean_even_of_T1 hT1
  obtain ⟨cd, Kd, hcd, hKd, Nd, hd⟩ := binaryQuotientRankMean_even_of_T1 hT1
  obtain ⟨c₃, K₃, hc₃, hK₃, N₃, h3⟩ := even_invariantMean_atypical_of_T1 hT1
  obtain ⟨Ne, hNe⟩ := eventually_pow_mul_exp_le hcd 0
  obtain ⟨Nf, hNf⟩ := eventually_pow_mul_exp_le (by positivity : 0 < c₃ / 2) 2
  refine ⟨CG + Kd + 3 * K₃, by positivity, max (max NG Nd) (max (2 * N₃) (max Ne Nf)),
    fun n hn hev ↦ ?_⟩
  have hGn := hG n (by omega) hev
  have hdn := hd n (by omega) hev
  have hen := hNe n (by omega)
  have hfn := hNf n (by omega)
  obtain ⟨R, rfl⟩ : ∃ R, n = 2 * R := by
    obtain ⟨R, hR⟩ := hev
    exact ⟨R, by omega⟩
  have h3n := h3 R (by omega) isGroupInvariant_centerDefect (3 * ((2 * R : ℕ) : ℝ) ^ 2)
    (by intro G _ _ hG; exact abs_centerDefect_le hG)
    (fun p _ U hU ↦ centerDefect_eq_zero hU.1)
  have hx : (2 : ℝ) ^ (-c₃ * R) = (2 : ℝ) ^ (-(c₃ / 2) * ((2 * R : ℕ) : ℝ)) := by
    push_cast
    congr 1
    ring
  rw [hx] at h3n
  rw [pow_zero, one_mul] at hen
  have g1 := mul_le_mul_of_nonneg_left hen hKd.le
  have g2 := mul_le_mul_of_nonneg_left hfn (by positivity : (0 : ℝ) ≤ 3 * K₃)
  obtain ⟨a1, a2⟩ := abs_le.mp hGn
  obtain ⟨b1, b2⟩ := abs_le.mp hdn
  obtain ⟨d1, d2⟩ := abs_le.mp h3n
  rw [finsum_logb_center, add_div, sub_div, abs_le]
  constructor <;> linarith
