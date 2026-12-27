module

public import SymmetricSubgroupAsymptotics.OrderMoments.AssembledOrderSumBound
public import SymmetricSubgroupAsymptotics.OrderMoments.CarrierModelOrderSum
public import SymmetricSubgroupAsymptotics.OrderMoments.CriticalProfileOrderRatio
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierHallProfiles
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierReserveProfiles
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierParameterSmallSupport

@[expose] public section

/-!
# Carrier bins weighted by order

A carrier bin is the family `PhysicalFamily R a T` of subgroups of degree `2n`,
`n = R + 2a + 4T`, with a critical part of rank `R`, `a` blocks `C_4` and carrier scale `T`.
Its subgroups `H` are counted with weight `|H|^s` against the weighted benchmark
`B_s(2n) = (2n)! G_n(s) C_n(s)`.

The orbit-profile bound reduces the weighted count to the weighted model counts
(`orderSum_le_factorial_sum`). The model recursion bounds each by `(2κ)^s` times the
unweighted counts of the profiles with at most `s` more `C_2` blocks. Here
`κ = 2^t |carriers|` with `t = d8 + e8`, and the carriers have order at most `4^S`,
`S = 2a + 4T` (`rest_card_le`). The factor `2^{st}` turns the critical profile weights into
`C_R(s)` (`orderProfileSum_le`), whose shift to `C_n(s)` costs `(2n)^S`
(`orderWeightedSum_div_le`). The Hall, reserve and small-support model bounds at rank `R + j`
give the three regime estimates (`hall_bin_le`, `reserve_bin_le`, `small_bin_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.CarrierBinOrderSum

open BinaryCarrierOriginalCyclicFourHall BinaryCarrierSmallSupportProfiles
open BinaryCarrierParameterProfiles BinaryMixtureNumerics

/-- The full model subgroups of a profile. -/
abbrev Model (p : CriticalProfile) (q : Target → ℕ) :=
  BinaryCarrierMixedProfile.ModelFamily points action p q (fun _ => True)

/-- The order-weighted model count. -/
def modelOrderSum (s : ℕ) (p : CriticalProfile) (q : Target → ℕ) : ℝ :=
  ∑ᶠ K : Model p q, (Nat.card K.1 : ℝ) ^ s

/-- The order-weighted profile sum of a bin. -/
def orderWeightedSum (s R a T : ℕ) : ℝ :=
  ∑ p : criticalProfiles R, ∑ q ∈ profilesAtParameters a T,
    modelOrderSum s p.1 q / BinaryCarrierMixedProfile.originalDenominator points action p.1 q

theorem finsum_subtype_and_true {α : Type*} (A : α → Prop) (f : α → ℝ) :
    ∑ᶠ x : {x // A x ∧ True}, f x.1 = ∑ᶠ x : {x // A x}, f x.1 :=
  finsum_comp_equiv (Equiv.subtypeEquivRight (fun x => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩))
    (f := fun x : {x // A x} => f x.1)

/-- The orbit-profile bound with order weights. -/
theorem orderSum_le_factorial_sum (s R a T : ℕ) :
    ∑ᶠ H : PhysicalFamily R a T (Fin (2*(R+2*a+4*T))), (Nat.card H.1 : ℝ) ^ s ≤
      ((2*(R+2*a+4*T)).factorial : ℝ) * orderWeightedSum s R a T := by
  have h := assembledOrbitProfilesOn_fin_invariantSum_le
    (m := profileMultiplicity R a T) (BinaryCarrierMixedProfile.action points action)
    (P := profilePredicate R a T) (2*(R+2*a+4*T)) (physicalDegree R a T)
    (fun i => orbitProfileFull_family_natural (profileMultiplicity R a T i)
      (BinaryCarrierMixedProfile.action points action))
    (orderWeight_isGroupInvariant s) (fun G _ => by unfold orderWeight; positivity)
  apply h.trans_eq
  rw [orderWeightedSum, Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_coe_sort (profilesAtParameters a T), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [mul_div_assoc]
  congr 2
  unfold modelOrderSum
  simp only [orderWeight]
  exact (finsum_subtype_and_true (fun K => profilePredicate R a T (p, q) K)
    (fun K => (Nat.card K : ℝ) ^ s)).symm

/-! ### The kernel bound -/

/-- The carrier blocks of a profile have order at most `4^S`. -/
theorem rest_card_le (q : Target → ℕ) :
    (Nat.card (CarrierModelOrderSum.RestProduct action q) : ℝ) ≤ 4 ^ support q := by
  let m : CarrierTarget → ℕ := fun t => q (some t)
  let occurrences : Fin (Fintype.card (Σ t, Fin (m t))) ≃ (Σ t, Fin (m t)) :=
    (Fintype.equivFin (Σ t, Fin (m t))).symm
  have htail : Nat.card (BinaryCarrierOriginalSmallSupport.Tail (q none) m) ≤
      4 ^ BinaryCarrierOriginalSmallSupport.halfSupport (q none) m := by
    calc
      _ ≤ Nat.card (BinaryCarrierOriginalSmallSupport.SourceTail (q none) m) :=
        Nat.card_le_card_of_surjective _
          (BinaryCarrierOriginalSmallSupport.tailMap_surjective (q none) m)
      _ = 2 ^ BinaryCarrierOriginalSmallSupport.sourceOrder (q none) m :=
        BinaryCarrierOriginalSmallSupport.sourceTail_card (q none) m occurrences
      _ ≤ 2 ^ (2 * BinaryCarrierOriginalSmallSupport.halfSupport (q none) m) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h := BinaryCarrierOriginalSmallSupport.sourceOrder_le_halfSupport
          (q none) m occurrences
        omega
      _ = _ := by rw [pow_mul]; norm_num
  change Nat.card (OrbitProfileProductGroup
    (multiplicity (q none) (fun t => q (some t))) action) ≤ _ at htail
  rw [multiplicity_split] at htail
  exact_mod_cast htail

theorem kernelBound_le (p : CriticalProfile) (q : Target → ℕ) :
    CarrierModelOrderSum.kernelBound points action q p ≤
      (2 : ℝ) ^ p.kernelRank * 4 ^ support q :=
  mul_le_mul_of_nonneg_left (rest_card_le q) (by positivity)

theorem rank_addC2Iterate (p : CriticalProfile) (j : ℕ) :
    (CarrierModelOrderSum.addC2Iterate p j).rank = p.rank + j := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [CarrierModelOrderSum.addC2Iterate_succ, ih, CriticalProfile.addC2_rank]
    omega

/-- The weighted model count, from unweighted counts at the larger profiles. -/
theorem modelOrderSum_le (s : ℕ) (p : CriticalProfile) (q : Target → ℕ) (M : ℝ)
    (hM : ∀ j ≤ s, modelCount (CarrierModelOrderSum.addC2Iterate p j) q ≤ M) :
    modelOrderSum s p q ≤ (2 : ℝ) ^ (s * p.kernelRank) * (2 * 4 ^ support q) ^ s * M := by
  have h := CarrierModelOrderSum.modelFamily_orderSum_le points action q s p M hM
  have hM0 : 0 ≤ M := by
    have := hM 0 (Nat.zero_le s)
    exact le_trans (by unfold modelCount; positivity) this
  have hk := kernelBound_le p q
  have hk0 := CarrierModelOrderSum.kernelBound_nonneg points action q p
  calc
    _ ≤ (2 * CarrierModelOrderSum.kernelBound points action q p) ^ s * M := h
    _ ≤ (2 * ((2 : ℝ) ^ p.kernelRank * 4 ^ support q)) ^ s * M := by
      gcongr
    _ = _ := by rw [pow_mul]; ring

/-! ### The profile sum and the normalization -/

/-- Summing the profiles of rank `R` with the order factor `2^{st}` gives `C_R(s)`. -/
theorem orderProfileSum_le (s R : ℕ) (S : CriticalProfile → Finset (Target → ℕ))
    (v : CriticalProfile → (Target → ℕ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ p ∈ criticalProfiles R, ∀ q ∈ S p, v p q ≤ (2 : ℝ) ^ (s * p.kernelRank) * M) :
    ∑ p : criticalProfiles R, ∑ q ∈ S p.1,
      v p.1 q / BinaryCarrierMixedProfile.originalDenominator points action p.1 q ≤
        (weightedCriticalCoefficient s R : ℝ) * Real.exp 13 * M := by
  have hsum : ∑ p : criticalProfiles R, ((p.1.weight : ℝ) * 2 ^ (s * p.1.kernelRank)) =
      (weightedCriticalCoefficient s R : ℝ) := by
    rw [Finset.sum_coe_sort (criticalProfiles R)
      (fun p => (p.weight : ℝ) * 2 ^ (s * p.kernelRank))]
    have h := congrArg (fun x : ℚ => (x : ℝ)) (orderProfileSum_eq s R)
    push_cast at h
    exact h
  calc
    _ ≤ ∑ p : criticalProfiles R,
        (p.1.weight : ℝ) * Real.exp 13 * ((2 : ℝ) ^ (s * p.1.kernelRank) * M) :=
      Finset.sum_le_sum fun p _ =>
        original_profile_count_sum_le p.1 (S p.1) (v p.1) _ (by positivity) (hv p.1 p.2)
    _ = (∑ p : criticalProfiles R, ((p.1.weight : ℝ) * 2 ^ (s * p.1.kernelRank))) *
        Real.exp 13 * M := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [hsum]

theorem weightedBenchmark_even (s n : ℕ) :
    weightedBenchmark s (2*n) = ((2*n).factorial : ℝ) *
      (weightedGaussianSum s n : ℝ) * (weightedCriticalCoefficient s n : ℝ) := by
  simp [weightedBenchmark, halfDegree, parity, weightedParityCoefficient]

/-- The weighted benchmark cancels the factorial of the orbit-profile bound. -/
theorem orderSum_div_benchmark_le (s R a T : ℕ) :
    (∑ᶠ H : PhysicalFamily R a T (Fin (2*(R+2*a+4*T))), (Nat.card H.1 : ℝ) ^ s) /
      weightedBenchmark s (2*(R+2*a+4*T)) ≤
        orderWeightedSum s R a T /
          ((weightedCriticalCoefficient s (R+2*a+4*T) : ℝ) *
            (weightedGaussianSum s (R+2*a+4*T) : ℝ)) := by
  have hf : (0 : ℝ) < ((2*(R+2*a+4*T)).factorial : ℝ) := by positivity
  have hc : (0 : ℝ) < weightedCriticalCoefficient s (R+2*a+4*T) := by
    exact_mod_cast weightedCriticalCoefficient_pos s _
  have hg : (0 : ℝ) < weightedGaussianSum s (R+2*a+4*T) := by
    exact_mod_cast weightedGaussianSum_pos s _
  calc
    _ ≤ (((2*(R+2*a+4*T)).factorial : ℝ) * orderWeightedSum s R a T) /
        weightedBenchmark s (2*(R+2*a+4*T)) :=
      div_le_div_of_nonneg_right (orderSum_le_factorial_sum s R a T)
        (weightedBenchmark_pos _ _).le
    _ = _ := by
      rw [weightedBenchmark_even]
      field_simp

/-- A uniform bound on the unweighted counts of the larger profiles bounds the normalized
weighted sum of a bin. -/
theorem orderWeightedSum_div_le (s R a T : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hcount : ∀ p : CriticalProfile, p.rank = R → ∀ q ∈ profilesAtParameters a T,
      ∀ j ≤ s, modelCount (CarrierModelOrderSum.addC2Iterate p j) q ≤ M) :
    orderWeightedSum s R a T /
      ((weightedCriticalCoefficient s (R+2*a+4*T) : ℝ) *
        (weightedGaussianSum s (R+2*a+4*T) : ℝ)) ≤
      Real.exp 13 * (2 * ((R+2*a+4*T : ℕ) : ℝ)) ^ (2*a+4*T) *
        (2 * 4 ^ (2*a+4*T)) ^ s * M / (weightedGaussianSum s (R+2*a+4*T) : ℝ) := by
  set n := R+2*a+4*T with hn
  have hc : (0 : ℝ) < weightedCriticalCoefficient s n := by
    exact_mod_cast weightedCriticalCoefficient_pos s n
  have hg : (0 : ℝ) < weightedGaussianSum s n := by
    exact_mod_cast weightedGaussianSum_pos s n
  have hM' : 0 ≤ (2 * 4 ^ (2*a+4*T) : ℝ) ^ s * M := by positivity
  have hsum := orderProfileSum_le s R (fun _ => profilesAtParameters a T)
    (modelOrderSum s) _ hM' (by
      intro p hp q hq
      have h := modelOrderSum_le s p q M
        (hcount p ((mem_criticalProfiles R p).mp hp) q hq)
      rw [support_eq a T ⟨q, hq⟩] at h
      calc
        _ ≤ _ := h
        _ = _ := by ring)
  have hshift : (weightedCriticalCoefficient s R : ℝ) ≤
      (2 * (n : ℝ)) ^ (2*a+4*T) * (weightedCriticalCoefficient s n : ℝ) := by
    have h := weightedCriticalCoefficient_shift_le s R (2*a+4*T)
    have he : R + (2*a+4*T) = n := by omega
    rw [he] at h
    exact_mod_cast h
  rw [div_le_div_iff₀ (mul_pos hc hg) hg]
  calc
    orderWeightedSum s R a T * (weightedGaussianSum s n : ℝ) ≤
        ((weightedCriticalCoefficient s R : ℝ) * Real.exp 13 *
          ((2 * 4 ^ (2*a+4*T) : ℝ) ^ s * M)) * (weightedGaussianSum s n : ℝ) :=
      mul_le_mul_of_nonneg_right hsum hg.le
    _ ≤ (((2 * (n : ℝ)) ^ (2*a+4*T) * (weightedCriticalCoefficient s n : ℝ)) *
          Real.exp 13 * ((2 * 4 ^ (2*a+4*T) : ℝ) ^ s * M)) *
          (weightedGaussianSum s n : ℝ) := by
      gcongr
    _ = _ := by ring

/-! ### The three model bounds -/

theorem hallPolynomial_mono {R R' : ℕ} (h : R ≤ R') (a u : ℕ) :
    hallPolynomial R R a u ≤ hallPolynomial R' R' a u := by
  have h' : (R : ℝ) ≤ R' := by exact_mod_cast h
  unfold hallPolynomial
  gcongr

theorem hallQuadratic_mono {R R' : ℕ} (h : R ≤ R') (a u : ℕ) :
    hallQuadratic R a u ≤ hallQuadratic R' a u := by
  have h' : (R : ℝ) ≤ R' := by exact_mod_cast h
  unfold hallQuadratic
  gcongr

theorem modelUpper_mono {R R' : ℕ} (h : R ≤ R') (a T : ℕ) :
    BinaryCarrierHallProfiles.modelUpper R a T ≤ BinaryCarrierHallProfiles.modelUpper R' a T := by
  unfold BinaryCarrierHallProfiles.modelUpper
  have hp := hallPolynomial_mono h a (7*T)
  have hq := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (hallQuadratic_mono h a (7*T))
  have hp0 : 0 ≤ hallPolynomial R R a (7*T) := by unfold hallPolynomial; positivity
  have hp0' : 0 ≤ hallPolynomial R' R' a (7*T) := by unfold hallPolynomial; positivity
  have he : 0 ≤ 2 * (eulerProduct⁻¹) ^ 5 := by positivity [euler_positive]
  calc
    _ ≤ 2 * (eulerProduct⁻¹) ^ 5 * hallPolynomial R' R' a (7*T) *
        (2 : ℝ) ^ (hallQuadratic R a (7*T)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (mul_nonneg he hp0')

/-- The Hall regime. -/
theorem hall_bin_le (s R a T : ℕ) :
    (∑ᶠ H : PhysicalFamily R a T (Fin (2*(R+2*a+4*T))), (Nat.card H.1 : ℝ) ^ s) /
      weightedBenchmark s (2*(R+2*a+4*T)) ≤
      Real.exp 13 * (2 * ((R+2*a+4*T : ℕ) : ℝ)) ^ (2*a+4*T) *
        (2 * 4 ^ (2*a+4*T)) ^ s * BinaryCarrierHallProfiles.modelUpper (R+s) a T /
          (weightedGaussianSum s (R+2*a+4*T) : ℝ) := by
  apply (orderSum_div_benchmark_le s R a T).trans
  apply orderWeightedSum_div_le
  · exact BinaryCarrierHallProfiles.modelUpper_nonneg _ _ _
  · intro p hp q hq j hj
    exact (BinaryCarrierHallProfiles.modelCount_le (R+j) a T _
      (by rw [rank_addC2Iterate, hp]) q hq).trans (modelUpper_mono (by omega) a T)

/-- The reserve envelope at the larger half-degrees. -/
def reserveUpper (s n T : ℕ) : ℝ :=
  (2 : ℝ) ^ (((n : ℝ) + s) ^ 2 / 4 - (29/656) * (T : ℝ) * (n : ℝ) +
    BinaryCarrierReserveEnvelope.constant 12 * ((n : ℝ) + s) * Real.log ((n : ℝ) + s + 2))

theorem envelope_le_reserveUpper {s j : ℕ} (hj : j ≤ s) (n T : ℕ) :
    BinaryCarrierReserveProfiles.envelope (n + j) T ≤ reserveUpper s n T := by
  unfold BinaryCarrierReserveProfiles.envelope reserveUpper
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hj' : (j : ℝ) ≤ s := by exact_mod_cast hj
  have hK := BinaryCarrierReserveEnvelope.constant_nonneg 12
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  push_cast
  have hsq : ((n : ℝ) + j) ^ 2 ≤ ((n : ℝ) + s) ^ 2 := by gcongr
  have hlog : Real.log ((n : ℝ) + j + 2) ≤ Real.log ((n : ℝ) + s + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + j + 2) := Real.log_nonneg (by linarith)
  have hmul : BinaryCarrierReserveEnvelope.constant 12 * ((n : ℝ) + j) *
      Real.log ((n : ℝ) + j + 2) ≤
      BinaryCarrierReserveEnvelope.constant 12 * ((n : ℝ) + s) *
        Real.log ((n : ℝ) + s + 2) := by
    gcongr
  have hT : (29/656) * (T : ℝ) * (n : ℝ) ≤ (29/656) * (T : ℝ) * ((n : ℝ) + j) := by
    have := mul_nonneg hT0 hj0
    nlinarith
  linarith

/-- The reserve regime. -/
theorem reserve_bin_le (s R a T : ℕ) (hN : 1 ≤ R+2*a+4*T) :
    (∑ᶠ H : PhysicalFamily R a T (Fin (2*(R+2*a+4*T))), (Nat.card H.1 : ℝ) ^ s) /
      weightedBenchmark s (2*(R+2*a+4*T)) ≤
      Real.exp 13 * (2 * ((R+2*a+4*T : ℕ) : ℝ)) ^ (2*a+4*T) *
        (2 * 4 ^ (2*a+4*T)) ^ s * reserveUpper s (R+2*a+4*T) T /
          (weightedGaussianSum s (R+2*a+4*T) : ℝ) := by
  apply (orderSum_div_benchmark_le s R a T).trans
  apply orderWeightedSum_div_le
  · unfold reserveUpper; positivity
  · intro p hp q hq j hj
    have h := BinaryCarrierReserveProfiles.modelCount_le_envelope _ q (R+j) a T
      (by rw [rank_addC2Iterate, hp]) hq (by omega)
    have he : R + j + 2*a + 4*T = (R+2*a+4*T) + j := by omega
    rw [he] at h
    exact h.trans (envelope_le_reserveUpper hj _ T)

/-- The small-support model bound at the larger half-degrees. -/
def smallUpper (s n C : ℕ) : ℝ :=
  4 * (eulerProduct⁻¹) ^ 7 * ((n : ℝ) + s + 1) ^ 5 *
    (2 : ℝ) ^ (((n : ℝ) + s) ^ 2 / 4 - (n : ℝ) / 2 + 1/2 +
      (211/192) * (C : ℝ) ^ 2 + (14/3) * C + 49/3)

theorem smallUpper_nonneg (s n C : ℕ) : 0 ≤ smallUpper s n C := by
  unfold smallUpper
  positivity [euler_positive]

theorem gaussian_bound_le_smallUpper {s j : ℕ} (hj : j ≤ s) (R C : ℕ) :
    (binaryGaussianSum (R + j + C) : ℝ) * BinaryCarrierSmallSupportNormalized.bound (R + j) C ≤
      smallUpper s (R + C) C := by
  have hG := weightedGaussianSum_upper 0 (R + j + C)
  rw [weightedGaussianSum_zero] at hG
  have hj' : (j : ℝ) ≤ s := by exact_mod_cast hj
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have he : 0 < eulerProduct := euler_positive
  set E : ℝ := 1/2 + (211/192) * (C : ℝ) ^ 2 + (14/3) * C + 49/3 with hE
  have hbound : BinaryCarrierSmallSupportNormalized.bound (R + j) C =
      4 * (eulerProduct⁻¹) ^ 6 * ((R : ℝ) + j + C + 1) ^ 4 *
        (2 : ℝ) ^ (-((R : ℝ) + j + C) / 2 + E) := by
    unfold BinaryCarrierSmallSupportNormalized.bound
    rw [hE]
    push_cast
    congr 2
    ring
  rw [hbound]
  have hG' : (binaryGaussianSum (R + j + C) : ℝ) ≤
      ((R : ℝ) + j + C + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ (((R : ℝ) + j + C) ^ 2 / 4) := by
    push_cast at hG
    simpa only [add_zero] using hG
  have hbase : (R : ℝ) + j + C + 1 ≤ ((R + C : ℕ) : ℝ) + s + 1 := by
    push_cast; linarith
  have hexp : ((R : ℝ) + j + C) ^ 2 / 4 + (-((R : ℝ) + j + C) / 2 + E) ≤
      (((R + C : ℕ) : ℝ) + s) ^ 2 / 4 - ((R + C : ℕ) : ℝ) / 2 + 1/2 +
        (211/192) * (C : ℝ) ^ 2 + (14/3) * C + 49/3 := by
    push_cast
    rw [hE]
    have hsq : ((R : ℝ) + j + C) ^ 2 ≤ ((R : ℝ) + C + s) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    nlinarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hpow
  have hpos : (0 : ℝ) ≤ (R : ℝ) + j + C + 1 := by positivity
  calc
    _ ≤ (((R : ℝ) + j + C + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ (((R : ℝ) + j + C) ^ 2 / 4)) *
        (4 * (eulerProduct⁻¹) ^ 6 * ((R : ℝ) + j + C + 1) ^ 4 *
          (2 : ℝ) ^ (-((R : ℝ) + j + C) / 2 + E)) :=
      mul_le_mul_of_nonneg_right hG' (by positivity)
    _ = 4 * (eulerProduct⁻¹) ^ 7 * ((R : ℝ) + j + C + 1) ^ 5 *
        ((2 : ℝ) ^ (((R : ℝ) + j + C) ^ 2 / 4) *
          (2 : ℝ) ^ (-((R : ℝ) + j + C) / 2 + E)) := by ring
    _ ≤ 4 * (eulerProduct⁻¹) ^ 7 * (((R + C : ℕ) : ℝ) + s + 1) ^ 5 *
        (2 : ℝ) ^ ((((R + C : ℕ) : ℝ) + s) ^ 2 / 4 - ((R + C : ℕ) : ℝ) / 2 + 1/2 +
          (211/192) * (C : ℝ) ^ 2 + (14/3) * C + 49/3) := by
      gcongr
    _ = _ := rfl

/-- The small-support regime. -/
theorem small_bin_le (s R a T : ℕ) (hS : 0 < 2*a+4*T) :
    (∑ᶠ H : PhysicalFamily R a T (Fin (2*(R+2*a+4*T))), (Nat.card H.1 : ℝ) ^ s) /
      weightedBenchmark s (2*(R+2*a+4*T)) ≤
      Real.exp 13 * (2 * ((R+2*a+4*T : ℕ) : ℝ)) ^ (2*a+4*T) *
        (2 * 4 ^ (2*a+4*T)) ^ s * smallUpper s (R+2*a+4*T) (2*a+4*T) /
          (weightedGaussianSum s (R+2*a+4*T) : ℝ) := by
  apply (orderSum_div_benchmark_le s R a T).trans
  apply orderWeightedSum_div_le
  · exact smallUpper_nonneg _ _ _
  · intro p hp q hq j hj
    have h := BinaryCarrierSmallSupportProfiles.modelCount_le _ q (R+j) (2*a+4*T)
      (by rw [rank_addC2Iterate, hp]) (support_eq a T ⟨q, hq⟩) hS
    have he : R + (2*a+4*T) = R+2*a+4*T := by omega
    have hg := gaussian_bound_le_smallUpper hj R (2*a+4*T)
    rw [he] at hg
    exact h.trans hg

end SymmetricSubgroupAsymptotics.OrderMoments.CarrierBinOrderSum
