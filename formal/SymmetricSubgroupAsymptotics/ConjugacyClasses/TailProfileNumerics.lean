module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.TailProfileClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalClassConditions
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassBenchmark
public import SymmetricSubgroupAsymptotics.Binary.BinaryMixtureSmallSupportDecay

@[expose] public section

/-!
# Numerics of the small-tail classes at `s = 0`

The classes of a critical profile `p` of rank `R` with a tail of half-support `C` are at most
`w(p) F tailProfileBound R c C k` (`tailProfileOrbits_le`), where `w(p)` is the class weight,
`F` the number of tail subgroups and `(24 R)^{256} ≤ 2^k`. This file takes
`k = 256 (⌊log₂ 24 R⌋ + 1)` (`tailShift`) and shows:

- for large `R`, the hypotheses of `tailProfileOrbits_le` hold (`eventually_tailConditions`);
- the sum over the critical profiles of rank `R` is at most `c̃_R tailProfileBound R R C k`
  (`sum_classWeight_tailProfileBound_le`);
- `tailProfileBound R R C k ≤ A (n + 1)^3 2^{(C + k + 7)^2/3 - n/2 + 1/2} G_n` with `n = R + C`
  (`tailProfileBound_div_le`);
- for large `n` and `1 ≤ C ≤ √n/4`, with `F ≤ (n + 1)^β 2^{C^2}`, the classes of all critical
  profiles of rank `n - C` are at most `2^{-n/4} B̃_0(2n)/(n + 1)` (`eventually_tailClasses_le`).

The tail half-support `C ≤ 4 (2n)^{1/3}` of the regime split is below `√n/4` for large `n`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open Filter
namespace SymmetricSubgroupAsymptotics

/-! ### The shift `k` -/

/-- `k = 256 (⌊log₂ 24 R⌋ + 1)`. -/
def tailShift (R : ℕ) : ℕ := 256 * (Nat.log 2 (24 * R) + 1)

theorem tailShift_spec (R : ℕ) : ((24 : ℝ) * R) ^ 256 ≤ (2 : ℝ) ^ tailShift R := by
  have h : 24 * R < 2 ^ (Nat.log 2 (24 * R) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h' : ((24 * R : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 (24 * R) + 1) : ℕ) : ℝ) := by
    exact_mod_cast h.le
  push_cast at h'
  calc
    ((24 : ℝ) * R) ^ 256 ≤ ((2 : ℝ) ^ (Nat.log 2 (24 * R) + 1)) ^ 256 :=
      pow_le_pow_left₀ (by positivity) h' 256
    _ = (2 : ℝ) ^ tailShift R := by
      rw [← pow_mul]
      congr 1
      unfold tailShift
      ring

/-- The constant `256 + 256 log 24/log 2` of the shift bound. -/
def tailShiftConstant : ℝ := 256 + 256 * Real.log 24 / Real.log 2

/-- The slope `256/log 2` of the shift bound. -/
def tailShiftSlope : ℝ := 256 / Real.log 2

theorem tailShiftConstant_nonneg : 0 ≤ tailShiftConstant := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h24 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  unfold tailShiftConstant
  positivity

theorem tailShiftSlope_nonneg : 0 ≤ tailShiftSlope := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold tailShiftSlope
  positivity

/-- `k ≤ a + b log(n + 2)` for every `R ≤ n`. -/
theorem tailShift_le {R n : ℕ} (hR : R ≤ n) :
    (tailShift R : ℝ) ≤ tailShiftConstant + tailShiftSlope * Real.log ((n : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL : (Nat.log 2 (24 * R) : ℝ) * Real.log 2 ≤ Real.log 24 + Real.log ((n : ℝ) + 2) := by
    have hL0 : 0 ≤ Real.log 24 + Real.log ((n : ℝ) + 2) :=
      add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith))
    rcases Nat.eq_zero_or_pos R with h0 | hpos
    · subst h0
      simpa using hL0
    · have hp : 2 ^ Nat.log 2 (24 * R) ≤ 24 * R := Nat.pow_log_le_self 2 (by omega)
      have hp' : (2 : ℝ) ^ Nat.log 2 (24 * R) ≤ 24 * ((n : ℝ) + 2) := by
        have h1 : ((2 ^ Nat.log 2 (24 * R) : ℕ) : ℝ) ≤ ((24 * R : ℕ) : ℝ) := by exact_mod_cast hp
        have h2 : (R : ℝ) ≤ n := by exact_mod_cast hR
        push_cast at h1
        linarith
      have h3 := Real.log_le_log (by positivity) hp'
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h3
      exact h3
  have hx : (Nat.log 2 (24 * R) : ℝ) ≤ (Real.log 24 + Real.log ((n : ℝ) + 2)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact hL
  unfold tailShift tailShiftConstant tailShiftSlope
  push_cast
  calc
    (256 : ℝ) * ((Nat.log 2 (24 * R) : ℝ) + 1) ≤
        256 * ((Real.log 24 + Real.log ((n : ℝ) + 2)) / Real.log 2 + 1) := by
      linarith
    _ = _ := by ring

/-! ### The conditions of the profile bound -/

/-- For large `R`, the conditions of `tailProfileOrbits_le` hold in every dimension `D ≥ R`. -/
theorem eventually_tailConditions :
    ∀ᶠ R : ℕ in atTop, 2 ≤ R ∧
      (∀ D : ℕ, R ≤ D → rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16) ≤ 1) ∧
      (∀ D : ℕ, R ≤ D → (R : ℝ) * 12 * largeRelationBase D ≤ 1 / 2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_rigidityBase_pow_le
  filter_upwards [eventually_ge_atTop (max N 2)] with R hR
  have hRN : N ≤ R := le_of_max_le_left hR
  have hR2 : 2 ≤ R := le_of_max_le_right hR
  refine ⟨hR2, fun D hD ↦ rigidity_le_one (by omega) (hN D (by omega)), fun D hD ↦ ?_⟩
  have hD1 : 1 ≤ D := by omega
  have h := noncanonical_small_of_le hD1 (hN D (by omega))
  have hs0 : 0 ≤ largeRelationBase D := largeRelationBase_nonneg D
  have hq0 := Real.sqrt_nonneg (largeRelationBase D)
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hq1 : Real.sqrt (largeRelationBase D) ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD0) hq0]
  have hss : largeRelationBase D ≤ Real.sqrt (largeRelationBase D) := by
    have h2 := Real.sq_sqrt hs0
    nlinarith [mul_le_mul_of_nonneg_left hq1 hq0]
  have hRD : (R : ℝ) ≤ D := by exact_mod_cast hD
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  calc
    (R : ℝ) * 12 * largeRelationBase D ≤ (D : ℝ) * 12 * Real.sqrt (largeRelationBase D) :=
      mul_le_mul (by linarith) hss hs0 (by positivity)
    _ ≤ 1 / 2 := h

/-! ### The sum over the critical profiles -/

theorem prefactor_mono_count (R C : ℕ) {c c' : ℕ} (h : c ≤ c') :
    BinaryTerminalFullTailCount.prefactor R c C ≤ BinaryTerminalFullTailCount.prefactor R c' C := by
  have hφ : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have h' : (c : ℝ) ≤ c' := by exact_mod_cast h
  unfold BinaryTerminalFullTailCount.prefactor
  gcongr

theorem tailProfileBound_mono_count (R C k : ℕ) {c c' : ℕ} (h : c ≤ c') :
    tailProfileBound R c C k ≤ tailProfileBound R c' C k := by
  have hW := (terminalGaussianWeight_pos R (C - 1)).le
  have hP := prefactor_mono_count R (C + k) h
  unfold tailProfileBound
  gcongr

/-- The sum over the critical profiles of rank `R` is at most `c̃_R tailProfileBound R R C k`. -/
theorem sum_classWeight_tailProfileBound_le (R C k : ℕ) :
    ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
        tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C k ≤
      classCoefficient R * tailProfileBound R R C k := by
  unfold classCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have hr : p.rank = R := (mem_criticalProfiles R p).mp hp
  have hc : Fintype.card (CriticalProfileNonabelianIndex p) ≤ R := by
    have h := terminalCritical_two_card_le_rank p.abelianRank (criticalProfileNonabelianChoice p)
    rw [criticalProfile_product_rank, hr] at h
    omega
  have hw : (0 : ℝ) ≤ p.classWeight := by
    have : (0 : ℚ) ≤ p.classWeight := by
      unfold CriticalProfile.classWeight
      positivity
    exact_mod_cast this
  rw [hr]
  exact mul_le_mul_of_nonneg_left (tailProfileBound_mono_count R C k hc) hw

/-! ### The normalized profile bound -/

/-- The constant `6/φ^5 + 64 (1 + 1/φ)/φ^2`. -/
def tailProfileConstant : ℝ :=
  6 * (eulerProduct⁻¹) ^ 5 + 64 * (eulerProduct⁻¹) ^ 2 * (1 + eulerProduct⁻¹)

theorem tailProfileConstant_pos : 0 < tailProfileConstant := by
  have hφ : 0 < eulerProduct⁻¹ := inv_pos.mpr euler_positive
  unfold tailProfileConstant
  positivity

/-- `tailProfileBound R R C k ≤ A (n + 1)^3 2^{(C + k + 7)^2/3 - n/2 + 1/2} G_n`, `n = R + C`. -/
theorem tailProfileBound_div_le (R C k n : ℕ) (hC : 1 ≤ C) (hn : R + C = n) :
    tailProfileBound R R C k / (binaryGaussianSum n : ℝ) ≤
      tailProfileConstant * ((n : ℝ) + 1) ^ 3 *
        (2 : ℝ) ^ (((C : ℝ) + k + 7) ^ 2 / 3 - (n : ℝ) / 2 + 1 / 2) := by
  have hφ : 0 < eulerProduct := euler_positive
  have hφi : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
  have hφφ : eulerProduct⁻¹ * eulerProduct = 1 := inv_mul_cancel₀ hφ.ne'
  have hG : (0 : ℝ) < binaryGaussianSum n := by exact_mod_cast binaryGaussianSum_pos n
  have hnR : (n : ℝ) = (R : ℝ) + C := by rw [← hn]; push_cast; ring
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  set E := ((C : ℝ) + k + 7) ^ 2 / 3 - (n : ℝ) / 2 + 1 / 2 with hE
  have hE0 : (0 : ℝ) ≤ 2 ^ E := Real.rpow_nonneg (by norm_num) _
  have hn13 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  -- the Hall term
  have h1 : 3 * BinaryTerminalFullTailCount.prefactor R R (C + k) *
      terminalGaussianWeight R (C - 1) / (binaryGaussianSum n : ℝ) ≤
      6 * (eulerProduct⁻¹) ^ 5 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ E := by
    have hW := terminalGaussianWeight_div_gaussian_le_rank_gap R (C - 1) C (by omega)
    rw [hn] at hW
    have hRn : (R : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
    have hpowE : (2 : ℝ) ^ ((((C + k : ℕ) : ℝ) + 7) ^ 2 / 3) *
        (2 : ℝ) ^ (-((R : ℝ) + C) / 2 + 1 / 2) = (2 : ℝ) ^ E := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [hE, hnR]
      push_cast
      ring
    have hP0 : 0 ≤ 3 * (2 * (eulerProduct⁻¹) ^ 3 * ((R : ℝ) + 1) * ((R : ℝ) + 1) *
        (2 : ℝ) ^ ((((C + k : ℕ) : ℝ) + 7) ^ 2 / 3)) := by positivity
    calc
      _ = 3 * (2 * (eulerProduct⁻¹) ^ 3 * ((R : ℝ) + 1) * ((R : ℝ) + 1) *
            (2 : ℝ) ^ ((((C + k : ℕ) : ℝ) + 7) ^ 2 / 3)) *
          (terminalGaussianWeight R (C - 1) / (binaryGaussianSum n : ℝ)) := by
        unfold BinaryTerminalFullTailCount.prefactor
        ring
      _ ≤ 3 * (2 * (eulerProduct⁻¹) ^ 3 * ((R : ℝ) + 1) * ((R : ℝ) + 1) *
            (2 : ℝ) ^ ((((C + k : ℕ) : ℝ) + 7) ^ 2 / 3)) *
          ((eulerProduct⁻¹) ^ 2 * ((R : ℝ) + 1) * (2 : ℝ) ^ (-((R : ℝ) + C) / 2 + 1 / 2)) :=
        mul_le_mul_of_nonneg_left hW hP0
      _ = 6 * (eulerProduct⁻¹) ^ 5 * ((R : ℝ) + 1) ^ 3 * (2 : ℝ) ^ E := by
        rw [← hpowE]
        ring
      _ ≤ _ := by gcongr
  -- the rigidity term
  have h2 : 2 * tailRigidityBound n / (binaryGaussianSum n : ℝ) ≤
      64 * (eulerProduct⁻¹) ^ 2 * (1 + eulerProduct⁻¹) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ E := by
    have hq := two_pow_quadratic_le n
    have hGlow : eulerProduct * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4) ≤ 2 * (binaryGaussianSum n : ℝ) := by
      have hφne := hφ.ne'
      calc
        eulerProduct * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4) ≤
            eulerProduct * (2 * (binaryGaussianSum n : ℝ) / eulerProduct) :=
          mul_le_mul_of_nonneg_left hq hφ.le
        _ = 2 * (binaryGaussianSum n : ℝ) := by field_simp
    have hexp : ((n : ℝ) - 1) ^ 2 / 4 ≤ E + (n : ℝ) ^ 2 / 4 := by
      rw [hE]
      nlinarith [sq_nonneg ((C : ℝ) + k + 7)]
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hpow
    have hn1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := by
      have h0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      calc (n : ℝ) + 1 = ((n : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_right₀ h0 (by norm_num)
    rw [div_le_iff₀ hG]
    set Q := (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4)
    have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by norm_num) _
    have hX0 : 0 ≤ 32 * eulerProduct⁻¹ * (1 + eulerProduct⁻¹) := by positivity
    calc
      2 * tailRigidityBound n =
          32 * eulerProduct⁻¹ * (1 + eulerProduct⁻¹) * ((n : ℝ) + 1) *
            (2 : ℝ) ^ (((n : ℝ) - 1) ^ 2 / 4) := by
        unfold tailRigidityBound rigidityBase
        ring
      _ ≤ 32 * eulerProduct⁻¹ * (1 + eulerProduct⁻¹) * (((n : ℝ) + 1) ^ 3) * ((2 : ℝ) ^ E * Q) := by
        gcongr
      _ = 32 * (eulerProduct⁻¹) ^ 2 * (1 + eulerProduct⁻¹) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ E *
            (eulerProduct * Q) := by
        rw [show 32 * (eulerProduct⁻¹) ^ 2 * (1 + eulerProduct⁻¹) * ((n : ℝ) + 1) ^ 3 *
            (2 : ℝ) ^ E * (eulerProduct * Q) =
            32 * eulerProduct⁻¹ * (1 + eulerProduct⁻¹) * (((n : ℝ) + 1) ^ 3) * ((2 : ℝ) ^ E * Q) *
              (eulerProduct⁻¹ * eulerProduct) by ring, hφφ, mul_one]
      _ ≤ 32 * (eulerProduct⁻¹) ^ 2 * (1 + eulerProduct⁻¹) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ E *
            (2 * (binaryGaussianSum n : ℝ)) :=
        mul_le_mul_of_nonneg_left hGlow (by positivity)
      _ = _ := by ring
  have hsplit : tailProfileBound R R C k / (binaryGaussianSum n : ℝ) =
      3 * BinaryTerminalFullTailCount.prefactor R R (C + k) *
        terminalGaussianWeight R (C - 1) / (binaryGaussianSum n : ℝ) +
      2 * tailRigidityBound n / (binaryGaussianSum n : ℝ) := by
    unfold tailProfileBound
    rw [hn, add_div]
  rw [hsplit]
  calc
    _ ≤ 6 * (eulerProduct⁻¹) ^ 5 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ E +
        64 * (eulerProduct⁻¹) ^ 2 * (1 + eulerProduct⁻¹) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ E :=
      add_le_add h1 h2
    _ = _ := by
      unfold tailProfileConstant
      ring

/-! ### Absorption -/

/-- The exponent is at most `-n/4` for large `n`, uniformly in `C ≤ √n/4` and
`k ≤ a + b log(n + 2)`. -/
theorem eventually_tailExponent_le (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ C k : ℝ, 0 ≤ C → C ≤ Real.sqrt n / 4 → 0 ≤ k →
      k ≤ tailShiftConstant + tailShiftSlope * Real.log ((n : ℝ) + 2) →
      C ^ 2 + ((C + k + 7) ^ 2 / 3 - (n : ℝ) / 2 + 1 / 2) +
          C * Real.log (2 * (n : ℝ)) / Real.log 2 + K * Real.log ((n : ℝ) + 2) ≤
        -(n : ℝ) / 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha := tailShiftConstant_nonneg
  have hb := tailShiftSlope_nonneg
  set a₁ := tailShiftConstant + 7 with ha₁
  set b := tailShiftSlope with hbdef
  filter_upwards [
    BinaryMixtureNumerics.eventually_log_error_le_sqrt (1 / (2 * Real.log 2)) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 48),
    BinaryMixtureNumerics.eventually_log_error_le_sqrt (4 * b ^ 2 / 3) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 48),
    BinaryMixtureNumerics.eventually_log_error_le_sqrt 1 zero_le_one
      (by norm_num : (0 : ℝ) < 1),
    BinaryMixtureNumerics.eventually_log_error_le_sqrt K hK (by norm_num : (0 : ℝ) < 1 / 48),
    eventually_ge_atTop (max 1 ⌈48 * (4 * a₁ ^ 2 / 3 + 1 / 2)⌉₊)] with n h1 h2 h3 h4 h5
  intro C k hC hCs hk hkb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans h5
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hc : 48 * (4 * a₁ ^ 2 / 3 + 1 / 2) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans h5)
  set L := Real.log ((n : ℝ) + 2) with hLdef
  set s := Real.sqrt (n : ℝ) with hsdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = n := Real.mul_self_sqrt hn0
  have hs1 : 1 ≤ s := by nlinarith
  have hsn : s ≤ n := by nlinarith
  have hC2 : C ^ 2 ≤ (n : ℝ) / 16 := by nlinarith [mul_le_mul hCs hCs hC (by positivity)]
  have hk7 : k + 7 ≤ a₁ + b * L := by rw [ha₁]; linarith
  have hk7sq : (k + 7) ^ 2 ≤ 2 * a₁ ^ 2 + 2 * b ^ 2 * L ^ 2 := by
    have hsq := pow_le_pow_left₀ (by linarith) hk7 2
    nlinarith [sq_nonneg (a₁ - b * L)]
  have hsq : (C + k + 7) ^ 2 ≤ 2 * C ^ 2 + 2 * (k + 7) ^ 2 := by
    nlinarith [sq_nonneg (C - (k + 7))]
  have hshift := BinaryMixtureNumerics.critical_shift_log_cost_le (n : ℝ) C C hn1 hC le_rfl
  have hA : C * Real.log (2 * (n : ℝ)) / Real.log 2 ≤ (n : ℝ) / 48 := by
    have e : (2 / Real.log 2) * C * L ≤ (1 / (2 * Real.log 2)) * L * s := by
      have : (2 / Real.log 2) * C * L = (1 / (2 * Real.log 2)) * L * (4 * C) := by
        field_simp
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc
      _ ≤ _ := hshift
      _ ≤ (1 / (2 * Real.log 2)) * L * s := e
      _ ≤ (1 / 48 * s) * s := mul_le_mul_of_nonneg_right h1 hs0
      _ = (n : ℝ) / 48 := by rw [mul_assoc, hss]; ring
  have hB : 4 * b ^ 2 / 3 * L ^ 2 ≤ (n : ℝ) / 48 := by
    have hLs : L ≤ s := by simpa using h3
    calc
      4 * b ^ 2 / 3 * L ^ 2 = (4 * b ^ 2 / 3 * L) * L := by ring
      _ ≤ (1 / 48 * s) * L := mul_le_mul_of_nonneg_right h2 hL0
      _ ≤ (1 / 48 * s) * s := mul_le_mul_of_nonneg_left hLs (by positivity)
      _ = (n : ℝ) / 48 := by rw [mul_assoc, hss]; ring
  have hKL : K * L ≤ (n : ℝ) / 48 := by
    calc
      K * L ≤ 1 / 48 * s := h4
      _ ≤ 1 / 48 * n := by linarith
      _ = (n : ℝ) / 48 := by ring
  linarith

/-- For large `n` and `1 ≤ C ≤ √n/4`, with `R = n - C` and `k` its shift,
`A (n + 1)^β 2^{C^2} c̃_R tailProfileBound R R C k ≤ 2^{-n/4} B̃_0(2n)`. -/
theorem eventually_tailProfile_le (A : ℝ) (hA : 0 < A) (β : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ C : ℕ, 1 ≤ C → (C : ℝ) ≤ Real.sqrt n / 4 →
      A * ((n : ℝ) + 1) ^ β * (2 : ℝ) ^ ((C : ℝ) ^ 2) * classCoefficient (n - C) *
          tailProfileBound (n - C) (n - C) C (tailShift (n - C)) ≤
        (2 : ℝ) ^ (-(n : ℝ) / 4) * classBenchmark 0 (2 * n) := by
  have hA0 : 0 < A * tailProfileConstant := mul_pos hA tailProfileConstant_pos
  obtain ⟨K, hK, hpoly⟩ :=
    BinaryMixtureNumerics.polynomial_prefactor_le_rpow_log (A * tailProfileConstant) hA0 (β + 3)
  filter_upwards [eventually_tailExponent_le K hK, eventually_ge_atTop 1] with n hn hn1
  intro C hC1 hCs
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hsqrt : Real.sqrt (n : ℝ) ≤ n := by
    have hss := Real.mul_self_sqrt hn0
    have hs0 := Real.sqrt_nonneg (n : ℝ)
    nlinarith
  have hCn : C ≤ n := by
    have : (C : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hRC : n - C + C = n := Nat.sub_add_cancel hCn
  set R := n - C with hRdef
  set k := tailShift R with hkdef
  have hshift : classCoefficient R ≤ (n : ℝ) ^ C * classCoefficient n := by
    have h := classCriticalCoefficient_shift_le 0 R C
    have h' : (classCriticalCoefficient 0 R : ℝ) ≤
        ((R + C : ℕ) : ℝ) ^ C * (classCriticalCoefficient 0 (R + C) : ℝ) := by
      exact_mod_cast h
    rw [classCriticalCoefficient_zero, classCriticalCoefficient_zero, hRC] at h'
    exact h'
  have hG : (0 : ℝ) < binaryGaussianSum n := by exact_mod_cast binaryGaussianSum_pos n
  set E := ((C : ℝ) + k + 7) ^ 2 / 3 - (n : ℝ) / 2 + 1 / 2 with hE
  have htpb : tailProfileBound R R C k ≤
      tailProfileConstant * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ E * (binaryGaussianSum n : ℝ) :=
    (div_le_iff₀ hG).mp (tailProfileBound_div_le R C k n hC1 hRC)
  have hbench : classBenchmark 0 (2 * n) = (binaryGaussianSum n : ℝ) * classCoefficient n :=
    classBenchmark_zero_even n
  have hk := tailShift_le (R := R) (n := n) (Nat.sub_le n C)
  have hexp := hn (C : ℝ) (k : ℝ) (Nat.cast_nonneg _) hCs (Nat.cast_nonneg _) hk
  have hc0 : 0 ≤ classCoefficient n := (classCoefficient_pos n).le
  have hcR0 : 0 ≤ classCoefficient R := (classCoefficient_pos R).le
  have htpb0 : 0 ≤ tailProfileBound R R C k := tailProfileBound_nonneg R R C k
  have h2C : (0 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) ^ 2) := Real.rpow_nonneg (by norm_num) _
  have hE0 : (0 : ℝ) ≤ (2 : ℝ) ^ E := Real.rpow_nonneg (by norm_num) _
  have hnC : (n : ℝ) ^ C ≤ (2 * (n : ℝ)) ^ C := pow_le_pow_left₀ hn0 (by linarith) C
  have hnatpow := BinaryMixtureNumerics.natpow_eq_two_rpow_log (2 * (n : ℝ)) (by linarith) C
  have hB0 : 0 ≤ (binaryGaussianSum n : ℝ) * classCoefficient n := mul_nonneg hG.le hc0
  calc
    _ ≤ A * ((n : ℝ) + 1) ^ β * (2 : ℝ) ^ ((C : ℝ) ^ 2) * ((n : ℝ) ^ C * classCoefficient n) *
        (tailProfileConstant * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ E * (binaryGaussianSum n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hshift (by positivity)) htpb htpb0
        (by positivity)
    _ = (A * tailProfileConstant * ((n : ℝ) + 1) ^ (β + 3)) * (n : ℝ) ^ C *
        ((2 : ℝ) ^ ((C : ℝ) ^ 2) * (2 : ℝ) ^ E) *
          ((binaryGaussianSum n : ℝ) * classCoefficient n) := by
      ring
    _ ≤ (2 : ℝ) ^ (K * Real.log ((n : ℝ) + 2)) * (2 * (n : ℝ)) ^ C *
        ((2 : ℝ) ^ ((C : ℝ) ^ 2) * (2 : ℝ) ^ E) *
          ((binaryGaussianSum n : ℝ) * classCoefficient n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (hpoly n hn1) hnC (by positivity) (by positivity)) (by positivity)) hB0
    _ = (2 : ℝ) ^ ((C : ℝ) ^ 2 + E + (C : ℝ) * Real.log (2 * (n : ℝ)) / Real.log 2 +
          K * Real.log ((n : ℝ) + 2)) *
          ((binaryGaussianSum n : ℝ) * classCoefficient n) := by
      rw [hnatpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) * ((binaryGaussianSum n : ℝ) * classCoefficient n) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hB0
    _ = _ := by rw [hbench]

/-! ### The classes of all critical profiles with a small tail -/

/-- For large `n` and every tail half-support `1 ≤ C ≤ √n/4`, with `R = n - C`: the conditions of
`tailProfileOrbits_le` hold at `R`, and if the classes `o p` of each critical profile `p` of rank
`R` are at most `w(p) F tailProfileBound(...)` with `0 ≤ F ≤ (n + 1)^β 2^{C^2}`, then their sum is
at most `2^{-n/4} B̃_0(2n)/(n + 1)`. -/
theorem eventually_tailClasses_le (β : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ C : ℕ, 1 ≤ C → (C : ℝ) ≤ Real.sqrt n / 4 →
      (2 ≤ n - C ∧
        (∀ D : ℕ, n - C ≤ D → rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16) ≤ 1) ∧
        (∀ D : ℕ, n - C ≤ D → ((n - C : ℕ) : ℝ) * 12 * largeRelationBase D ≤ 1 / 2)) ∧
      ((24 : ℝ) * (n - C : ℕ)) ^ 256 ≤ (2 : ℝ) ^ tailShift (n - C) ∧
      ∀ F : ℝ, 0 ≤ F → F ≤ ((n : ℝ) + 1) ^ β * (2 : ℝ) ^ ((C : ℝ) ^ 2) →
      ∀ o : CriticalProfile → ℝ,
        (∀ p ∈ criticalProfiles (n - C), o p ≤ (p.classWeight : ℝ) * F *
          tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C
            (tailShift (n - C))) →
        ∑ p ∈ criticalProfiles (n - C), o p ≤
          (2 : ℝ) ^ (-(n : ℝ) / 4) * classBenchmark 0 (2 * n) / ((n : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_tailConditions
  filter_upwards [eventually_tailProfile_le 1 one_pos (β + 1),
    eventually_ge_atTop (max 1 (2 * N))] with n hn hnN
  intro C hC1 hCs
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hnN
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hsqrt : Real.sqrt (n : ℝ) ≤ n := by
    have hss := Real.mul_self_sqrt hn0
    have hs0 := Real.sqrt_nonneg (n : ℝ)
    nlinarith
  have hC2 : 2 * C ≤ n := by
    have : (2 * C : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hRN : N ≤ n - C := by
    have := (le_max_right _ _).trans hnN
    omega
  refine ⟨hN (n - C) hRN, tailShift_spec (n - C), ?_⟩
  intro F hF0 hF o ho
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have htpb0 := tailProfileBound_nonneg (n - C) (n - C) C (tailShift (n - C))
  have hcR0 : 0 ≤ classCoefficient (n - C) := (classCoefficient_pos _).le
  have hsum := sum_classWeight_tailProfileBound_le (n - C) C (tailShift (n - C))
  have hmain := hn C hC1 hCs
  rw [le_div_iff₀ hpos]
  calc
    (∑ p ∈ criticalProfiles (n - C), o p) * ((n : ℝ) + 1) ≤
        (∑ p ∈ criticalProfiles (n - C), (p.classWeight : ℝ) * F *
          tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C
            (tailShift (n - C))) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum ho) hpos.le
    _ = F * (∑ p ∈ criticalProfiles (n - C), (p.classWeight : ℝ) *
          tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C
            (tailShift (n - C))) * ((n : ℝ) + 1) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ (((n : ℝ) + 1) ^ β * (2 : ℝ) ^ ((C : ℝ) ^ 2)) *
        (classCoefficient (n - C) * tailProfileBound (n - C) (n - C) C (tailShift (n - C))) *
          ((n : ℝ) + 1) := by
      have hS0 : 0 ≤ ∑ p ∈ criticalProfiles (n - C), (p.classWeight : ℝ) *
          tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C
            (tailShift (n - C)) := by
        apply Finset.sum_nonneg
        intro p _
        have hw : (0 : ℝ) ≤ p.classWeight := by
          have : (0 : ℚ) ≤ p.classWeight := by
            unfold CriticalProfile.classWeight
            positivity
          exact_mod_cast this
        exact mul_nonneg hw (tailProfileBound_nonneg _ _ _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hF hsum hS0 (by positivity)) hpos.le
    _ = 1 * ((n : ℝ) + 1) ^ (β + 1) * (2 : ℝ) ^ ((C : ℝ) ^ 2) * classCoefficient (n - C) *
          tailProfileBound (n - C) (n - C) C (tailShift (n - C)) := by
      ring
    _ ≤ _ := hmain

end SymmetricSubgroupAsymptotics
