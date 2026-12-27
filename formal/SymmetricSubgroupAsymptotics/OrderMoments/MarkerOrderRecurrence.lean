module

public import SymmetricSubgroupAsymptotics.OrderMoments.MarkerAggregateOrderSum
public import SymmetricSubgroupAsymptotics.OrderMoments.MarkerWeightedKernel
public import SymmetricSubgroupAsymptotics.Markers.RepeatedMarkerPositiveRecurrence

@[expose] public section

/-!
# The positive-defect marker family in the order-moment recurrence

The weighted forms of `RepeatedMarkerNormalizedProfile.card_family_div_benchmark_le`,
`RepeatedMarkerPositiveFamily.card_div_benchmark_le`, and
`RepeatedMarkerPositiveRecurrence.card_div_benchmark_le`. The marker family weighted by
`|H|^s` and divided by the weighted benchmark `B_s` is at most the weighted forward row
against the order-moment ratios of smaller degrees (`orderSum_div_benchmark_le_row`), and
that row decays like `2^{-N/10}` (`MarkerKernel.eventually_both_parities`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open MarkerGeometry RepeatedMarkerAggregateProfile RepeatedMarkerNormalizedProfile
open RepeatedMarkerPositiveParameters

/-- The weighted form of `RepeatedMarkerNormalizedProfile.normalized_coefficient_eq`. -/
theorem weighted_coefficient_eq (N ε r g f : ℕ) (hε : ε ≤ 1)
    (hn : totalDegree r g f = 2 * N + ε) (q : AdmissibleWidth g) (s : ℕ) :
    (coefficient r g f q.1.1 : ℝ) * (3 : ℝ) ^ (s * g) *
        weightedBenchmark s (targetDegree r q.1.1) / weightedBenchmark s (2 * N + ε) =
      MarkerKernel.weightedProfileKernel s (parameter N ε r g f hε hn q) := by
  rw [coefficient_cast, hn]
  change ((((2 * N + ε).factorial : ℝ) / (2 * (r + q.1.1)).factorial) *
      (MarkerNormalizedKernel.markerWeight g f q.1.1 *
        (RepeatedMarkerAllocationWeights.markerProfileSum (Q := Fin q.1.1) g : ℝ)) *
      ((r + q.1.1).descFactorial q.1.1 : ℝ)) * (3 : ℝ) ^ (s * g) *
        weightedBenchmark s (2 * (r + q.1.1)) / weightedBenchmark s (2 * N + ε) = _
  calc
    _ = (3 : ℝ) ^ (s * g) * (((((2 * N + ε).factorial : ℝ) / (2 * (r + q.1.1)).factorial) *
        weightedBenchmark s (2 * (r + q.1.1)) / weightedBenchmark s (2 * N + ε)) *
        (MarkerNormalizedKernel.markerWeight g f q.1.1 *
          (RepeatedMarkerAllocationWeights.markerProfileSum (Q := Fin q.1.1) g : ℝ)) *
        ((r + q.1.1).descFactorial q.1.1 : ℝ)) := by ring
    _ = _ := by
      rw [factorial_benchmark_ratio s N ε (r + q.1.1) hε]
      rfl

section Family

variable {α : Type} [Fintype α] (Ω : α → Type)
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

/-- The weighted form of `RepeatedMarkerNormalizedProfile.card_family_div_benchmark_le`. -/
theorem family_orderSum_div_benchmark_le (N ε r g f : ℕ) (hε : ε ≤ 1)
    (hn : totalDegree r g f = 2 * N + ε)
    (S : Finset (Profile (α := α)))
    (hsize : ∀ t ∈ S, 2 * t.1 + RepeatedMarkerMergedProfile.exteriorDegree Ω t.2 = 2 * r)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegreeOne : ∀ a, Fintype.card (Ω a) ≠ 1)
    (hdegreeTwo : ∀ a, Fintype.card (Ω a) ≠ 2)
    (P : Subgroup (Equiv.Perm (Fin (totalDegree r g f))) → Prop) (s : ℕ) :
    (∑ᶠ H : Family Ω U r g f S P, (Nat.card H.1 : ℝ) ^ s) / weightedBenchmark s (2 * N + ε) ≤
      ∑ q : AdmissibleWidth g,
        MarkerKernel.weightedProfileKernel s (parameter N ε r g f hε hn q) *
          orderMomentRatio s (2 * (r + q.1.1)) := by
  have hc := family_orderSum_le Ω U r g f S hsize hU htrans hsep hdegreeOne hdegreeTwo P s
  rw [Finset.mul_sum] at hc
  apply (div_le_div_of_nonneg_right hc (weightedBenchmark_pos _ _).le).trans_eq
  rw [Finset.sum_div]
  let w : Width g → ℝ := fun q =>
    (3 : ℝ) ^ (s * g) * ((coefficient r g f q.1 : ℝ) * orderMoment s (targetDegree r q.1)) /
      weightedBenchmark s (2 * N + ε)
  have hbad : (∑ q : {q : Width g // ¬ (g = 0 ∨ 1 ≤ q.1)}, w q.1) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    dsimp only [w]
    rw [coefficient_eq_zero_of_not_admissible r g f q.1 q.2]
    simp
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun q : Width g => g = 0 ∨ 1 ≤ q.1) w
  rw [hbad, add_zero] at hsplit
  change (∑ q : Width g, w q) = _
  rw [← hsplit]
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [w]
  rw [← weighted_coefficient_eq N ε r g f hε hn q s]
  unfold orderMomentRatio
  have hB1 := weightedBenchmark_pos s (targetDegree r q.1.1)
  have hB2 := weightedBenchmark_pos s (2 * N + ε)
  change _ = ((coefficient r g f q.1.1 : ℝ) * (3 : ℝ) ^ (s * g) *
      weightedBenchmark s (targetDegree r q.1.1) / weightedBenchmark s (2 * N + ε)) *
      (orderMoment s (targetDegree r q.1.1) / weightedBenchmark s (targetDegree r q.1.1))
  field_simp

local instance localFamilyFinite {N ε : ℕ}
    (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop) (σ : Support N ε) :
    Finite (RepeatedMarkerPositiveFamily.LocalFamily Ω U P σ) :=
  Finite.of_injective (fun K : RepeatedMarkerPositiveFamily.LocalFamily Ω U P σ => K.1)
    Subtype.val_injective

local instance defectFibreFinite' (N ε D : ℕ) : Finite (DefectFibre N ε D) :=
  Finite.of_injective profileCode profileCode_injective

local instance defectFibreFintype' (N ε D : ℕ) : Fintype (DefectFibre N ε D) :=
  Fintype.ofFinite _

/-- The weighted form of `RepeatedMarkerPositiveFamily.card_le_support_sum`. -/
theorem positive_orderSum_le_support_sum (N ε : ℕ)
    (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop) (s : ℕ) :
    ∑ᶠ H : RepeatedMarkerPositiveFamily.Family Ω U N ε P, (Nat.card H.1 : ℝ) ^ s ≤
      ∑ σ : Support N ε, ∑ᶠ K : RepeatedMarkerPositiveFamily.LocalFamily Ω U P σ,
        (Nat.card K.1 : ℝ) ^ s := by
  let decode : (Σ σ : Support N ε, RepeatedMarkerPositiveFamily.LocalFamily Ω U P σ) →
      RepeatedMarkerPositiveFamily.Family Ω U N ε P :=
    fun z => ⟨relabelSubgroup (RepeatedMarkerPositiveFamily.supportChart z.1) z.2.1, z.1, z.2, rfl⟩
  have hd : Function.Surjective decode := by
    rintro ⟨H, σ, K, hK⟩
    exact ⟨⟨σ, K⟩, Subtype.ext hK⟩
  rw [← finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ᶠ z : (Σ σ : Support N ε, RepeatedMarkerPositiveFamily.LocalFamily Ω U P σ),
        (Nat.card z.2.1 : ℝ) ^ s :=
      finsum_le_of_surjective hd (fun _ => by positivity) (fun z => by
        rw [card_relabelSubgroup])
    _ = _ := finsum_sigma_eq _

/-- The weighted form of `RepeatedMarkerPositiveFamily.card_div_benchmark_le`. -/
theorem positive_orderSum_div_benchmark_le (N ε : ℕ) (hε : ε ≤ 1)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegreeOne : ∀ a, Fintype.card (Ω a) ≠ 1)
    (hdegreeTwo : ∀ a, Fintype.card (Ω a) ≠ 2)
    (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop) (s : ℕ) :
    (∑ᶠ H : RepeatedMarkerPositiveFamily.Family Ω U N ε P, (Nat.card H.1 : ℝ) ^ s) /
        weightedBenchmark s (2 * N + ε) ≤
      ∑ D ∈ Finset.Icc 1 N, ∑ p : DefectFibre N ε D,
        MarkerKernel.weightedProfileKernel s p.1 * orderMomentRatio s (2 * p.1.M) := by
  have hc := positive_orderSum_le_support_sum Ω U N ε P s
  apply (div_le_div_of_nonneg_right hc (weightedBenchmark_pos _ _).le).trans
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ σ : Support N ε, ∑ q : AdmissibleWidth σ.g,
        MarkerKernel.weightedProfileKernel s
          (parameter N ε σ.r σ.g σ.f hε σ.balance q) *
          orderMomentRatio s (2 * (σ.r + q.1.1)) := by
      apply Finset.sum_le_sum
      intro σ _
      exact family_orderSum_div_benchmark_le Ω U N ε σ.r σ.g σ.f hε σ.balance
        (profiles Ω σ.r) (profiles_size Ω σ.r) hU htrans hsep hdegreeOne hdegreeTwo
        (fun H => P (relabelSubgroup (RepeatedMarkerPositiveFamily.supportChart σ) H)) s
    _ = ∑ z : Occurrence N ε,
        MarkerKernel.weightedProfileKernel s (parameterOfOccurrence N ε hε z) *
          orderMomentRatio s (2 * (parameterOfOccurrence N ε hε z).M) := by
      rw [Fintype.sum_sigma]
      rfl
    _ ≤ _ := sum_occurrences_le N ε hε
      (fun p => MarkerKernel.weightedProfileKernel s p * orderMomentRatio s (2 * p.M))
      (fun p => mul_nonneg (MarkerKernel.weightedProfileKernel_nonneg s p)
        (div_nonneg (finsum_nonneg fun _ => by positivity) (weightedBenchmark_pos _ _).le))

/-- The weighted form of `RepeatedMarkerPositiveRecurrence.card_div_benchmark_le`: the
positive-defect marker family in the order-moment recurrence. -/
theorem orderSum_div_benchmark_le_row (N ε : ℕ) (hε : ε ≤ 1)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegreeOne : ∀ a, Fintype.card (Ω a) ≠ 1)
    (hdegreeTwo : ∀ a, Fintype.card (Ω a) ≠ 2)
    (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop) (s : ℕ) :
    (∑ᶠ H : RepeatedMarkerPositiveFamily.Family Ω U N ε P, (Nat.card H.1 : ℝ) ^ s) /
        weightedBenchmark s (2 * N + ε) ≤
      ∑ m ∈ Finset.range (2 * N + ε), MarkerKernel.kernel s N ε m * orderMomentRatio s m := by
  rw [MarkerKernel.weighted_sum_eq]
  exact positive_orderSum_div_benchmark_le Ω U N ε hε hU htrans hsep hdegreeOne hdegreeTwo P s

/-- With bounded smaller ratios, the marker family is exponentially small. -/
theorem eventually_orderSum_div_benchmark_le_of_targets (s : ℕ)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegreeOne : ∀ a, Fintype.card (Ω a) ≠ 1)
    (hdegreeTwo : ∀ a, Fintype.card (Ω a) ≠ 2) :
    ∀ᶠ N : ℕ in atTop, ∀ ε : ℕ, ε ≤ 1 →
      ∀ P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop,
      ∀ A : ℝ, 0 ≤ A → (∀ m < 2 * N + ε, orderMomentRatio s m ≤ A) →
      (∑ᶠ H : RepeatedMarkerPositiveFamily.Family Ω U N ε P, (Nat.card H.1 : ℝ) ^ s) /
          weightedBenchmark s (2 * N + ε) ≤ A * (2 : ℝ) ^ (-(N : ℝ) / 10) := by
  filter_upwards [MarkerKernel.eventually_both_parities s] with N hN
  intro ε hε P A hA htargets
  apply (orderSum_div_benchmark_le_row Ω U N ε hε hU htrans hsep hdegreeOne hdegreeTwo P s).trans
  calc
    _ ≤ ∑ m ∈ Finset.range (2 * N + ε), MarkerKernel.kernel s N ε m * A := by
      apply Finset.sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left (htargets m (Finset.mem_range.mp hm))
        (MarkerKernel.kernel_nonneg s N ε m)
    _ = A * ∑ m ∈ Finset.range (2 * N + ε), MarkerKernel.kernel s N ε m := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hN ε hε) hA

end Family

end SymmetricSubgroupAsymptotics.OrderMoments

end
