module

public import SymmetricSubgroupAsymptotics.Analysis.SaddleAssembly
public import SymmetricSubgroupAsymptotics.OrderMoments.QuarticSaddleCentral

@[expose] public section

/-!
# The saddle integral for `exp(x/2 + b x² + c x⁴)`

The outer arcs `π/4 ≤ |θ| ≤ π` lose at least `ρ/16` in the exponent, and `ρ⁴ ≥ r/K` with
`K = 1/2 + 2b + 4c`, so they are `O(r^{-3/2})`. With the central arc
(`QuarticSaddleCentral`) and the Gaussian tails, the normalized integral is `1 + O(1/r)`,
uniformly in the amplitude `0 ≤ d ≤ 1` (`normalizedQuarticIntegral_rank_error`).
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set

namespace SymmetricSubgroupAsymptotics.OrderMoments

variable {b c : ℝ}

theorem quarticDecay_outer_lower (hb : 0 ≤ b) (hc : 0 ≤ c) {ρ θ : ℝ} (hρ : 0 ≤ ρ)
    (hθlow : Real.pi / 4 ≤ |θ|) (hθhigh : |θ| ≤ Real.pi) :
    ρ / 16 ≤ quarticDecay b c ρ θ := by
  have h1 := mul_le_mul_of_nonneg_left (one_sub_cos_ge_eighth hθlow hθhigh)
    (show 0 ≤ ρ / 2 by positivity)
  have h2 : 0 ≤ (b * ρ ^ 2) * (1 - Real.cos (2 * θ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  have h4 : 0 ≤ (c * ρ ^ 4) * (1 - Real.cos (4 * θ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  unfold quarticDecay
  nlinarith

/-- The real amplitude is a convex combination of two cosines. -/
theorem quarticRealKernel_abs_le_exp_neg_decay (ρ d θ : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |quarticRealKernel b c ρ d θ| ≤ Real.exp (-quarticDecay b c ρ θ) := by
  have hidentity : (1 - d + d * Real.cos θ) * Real.cos (quarticPhase b c ρ θ) -
      d * Real.sin θ * Real.sin (quarticPhase b c ρ θ) =
      (1 - d) * Real.cos (quarticPhase b c ρ θ) + d * Real.cos (θ + quarticPhase b c ρ θ) := by
    rw [Real.cos_add]
    ring
  have hamp : |(1 - d) * Real.cos (quarticPhase b c ρ θ) +
      d * Real.cos (θ + quarticPhase b c ρ θ)| ≤ 1 := by
    calc
      _ ≤ |(1 - d) * Real.cos (quarticPhase b c ρ θ)| +
          |d * Real.cos (θ + quarticPhase b c ρ θ)| := abs_add_le _ _
      _ = (1 - d) * |Real.cos (quarticPhase b c ρ θ)| +
          d * |Real.cos (θ + quarticPhase b c ρ θ)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hd1), abs_of_nonneg hd0]
      _ ≤ (1 - d) * 1 + d * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sub_nonneg.mpr hd1))
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hd0)
      _ = 1 := by ring
  rw [quarticRealKernel, hidentity, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hamp

theorem quarticRealKernel_outer_bound (hb : 0 ≤ b) (hc : 0 ≤ c) {ρ d θ : ℝ} (hρ : 0 ≤ ρ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hθlow : Real.pi / 4 ≤ |θ|) (hθhigh : |θ| ≤ Real.pi) :
    |quarticRealKernel b c ρ d θ| ≤ Real.exp (-ρ / 16) := by
  apply (quarticRealKernel_abs_le_exp_neg_decay ρ d θ hd0 hd1).trans
  apply Real.exp_le_exp.mpr
  have := quarticDecay_outer_lower hb hc hρ hθlow hθhigh
  linarith

/-- The two outer arcs, uniformly in the amplitude. -/
theorem quartic_outer_integral_bound (hb : 0 ≤ b) (hc : 0 ≤ c) {ρ d : ℝ} (hρ : 0 ≤ ρ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |(∫ θ in (-Real.pi)..(-Real.pi / 4), quarticRealKernel b c ρ d θ) +
      (∫ θ in (Real.pi / 4)..Real.pi, quarticRealKernel b c ρ d θ)| ≤
        2 * Real.pi * Real.exp (-ρ / 16) := by
  have hπ := Real.pi_pos
  have hleft : |∫ θ in (-Real.pi)..(-Real.pi / 4), quarticRealKernel b c ρ d θ| ≤
      Real.exp (-ρ / 16) * |-Real.pi / 4 - (-Real.pi)| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ hθ
    rw [Set.uIoc_of_le (by linarith : -Real.pi ≤ -Real.pi / 4)] at hθ
    have hθ0 : θ ≤ 0 := by have := hθ.2; linarith
    simpa only [Real.norm_eq_abs] using quarticRealKernel_outer_bound hb hc hρ hd0 hd1
      (by rw [abs_of_nonpos hθ0]; have := hθ.2; linarith)
      (by rw [abs_of_nonpos hθ0]; have := hθ.1; linarith)
  have hright : |∫ θ in (Real.pi / 4)..Real.pi, quarticRealKernel b c ρ d θ| ≤
      Real.exp (-ρ / 16) * |Real.pi - Real.pi / 4| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ hθ
    rw [Set.uIoc_of_le (by linarith : Real.pi / 4 ≤ Real.pi)] at hθ
    have hθ0 : 0 ≤ θ := by have := hθ.1; linarith
    simpa only [Real.norm_eq_abs] using quarticRealKernel_outer_bound hb hc hρ hd0 hd1
      (by rw [abs_of_nonneg hθ0]; exact hθ.1.le)
      (by rw [abs_of_nonneg hθ0]; exact hθ.2)
  have hlenL : |-Real.pi / 4 - (-Real.pi)| ≤ Real.pi := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hlenR : |Real.pi - Real.pi / 4| ≤ Real.pi := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hL := hleft.trans (mul_le_mul_of_nonneg_left hlenL (Real.exp_pos _).le)
  have hR := hright.trans (mul_le_mul_of_nonneg_left hlenR (Real.exp_pos _).le)
  have hsum := abs_add_le
    (∫ θ in (-Real.pi)..(-Real.pi / 4), quarticRealKernel b c ρ d θ)
    (∫ θ in (Real.pi / 4)..Real.pi, quarticRealKernel b c ρ d θ)
  nlinarith

/-- `e^{-ρ/16} ≤ 8! 16⁸ K² / r²` past rank `K = 1/2 + 2b + 4c`. -/
theorem quarticRadius_exp_le (hb : 0 ≤ b) (hc : 0 ≤ c) (r : ℕ)
    (hr : 1 / 2 + 2 * b + 4 * c ≤ (r : ℝ)) :
    Real.exp (-quarticRadius b c r / 16) ≤
      40320 * 16 ^ 8 * (1 / 2 + 2 * b + 4 * c) ^ 2 / (r : ℝ) ^ 2 := by
  obtain ⟨h1, h4⟩ := quarticRadius_pow_four_lower hb hc r hr
  set ρ := quarticRadius b c r
  set K := 1 / 2 + 2 * b + 4 * c
  have hK : 0 < K := by positivity
  have hrpos : 0 < (r : ℝ) := lt_of_lt_of_le hK hr
  have hexp := Real.pow_div_factorial_le_exp (ρ / 16) (by positivity) 8
  norm_num [Nat.factorial] at hexp
  have hρ8 : (r : ℝ) ^ 2 ≤ K ^ 2 * ρ ^ 8 := by
    have := pow_le_pow_left₀ hrpos.le h4 2
    calc (r : ℝ) ^ 2 ≤ (K * ρ ^ 4) ^ 2 := this
      _ = K ^ 2 * ρ ^ 8 := by ring
  rw [show -ρ / 16 = -(ρ / 16) by ring, Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  have hρpos : 0 < ρ := by linarith
  have hmain : (r : ℝ) ^ 2 ≤ 40320 * 16 ^ 8 * K ^ 2 * ((ρ / 16) ^ 8 / 40320) := by
    have : 40320 * 16 ^ 8 * K ^ 2 * ((ρ / 16) ^ 8 / 40320) = K ^ 2 * ρ ^ 8 := by
      field_simp
    rw [this]
    exact hρ8
  calc (r : ℝ) ^ 2 ≤ 40320 * 16 ^ 8 * K ^ 2 * ((ρ / 16) ^ 8 / 40320) := hmain
    _ ≤ 40320 * 16 ^ 8 * K ^ 2 * Real.exp (ρ / 16) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)

/-- The outer arcs are `O(r^{-3/2})`, uniformly in the amplitude. -/
theorem quartic_outer_integral_rank_error (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ r : ℕ, N ≤ r →
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      |(∫ θ in (-Real.pi)..(-Real.pi / 4), quarticRealKernel b c (quarticRadius b c r) d θ) +
        (∫ θ in (Real.pi / 4)..Real.pi, quarticRealKernel b c (quarticRadius b c r) d θ)| ≤
          C / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
  set K := 1 / 2 + 2 * b + 4 * c
  have hK : 0 < K := by positivity
  refine ⟨2 * Real.pi * (40320 * 16 ^ 8 * K ^ 2), by positivity, max (⌈K⌉₊) 1,
    le_max_right _ _, ?_⟩
  intro r hr d hd0 hd1
  have hrK : K ≤ (r : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast (le_max_left _ _).trans hr)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (le_max_right _ _).trans hr
  have hrpos : 0 < r := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hr1)
  have hρ := (quarticRadius_pos hb hc r hrpos).le
  have hsqrt : Real.sqrt (r : ℝ) ≤ r := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hpow : (r : ℝ) * Real.sqrt r ≤ (r : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hdecay := quarticRadius_exp_le hb hc r hrK
  calc
    _ ≤ 2 * Real.pi * Real.exp (-quarticRadius b c r / 16) :=
      quartic_outer_integral_bound hb hc hρ hd0 hd1
    _ ≤ 2 * Real.pi * (40320 * 16 ^ 8 * K ^ 2 / (r : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ ≤ 2 * Real.pi * (40320 * 16 ^ 8 * K ^ 2 / ((r : ℝ) * Real.sqrt r)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = _ := by ring

/-- The comparison Gaussian's full-line integral differs from its central arc by
`O(r^{-3/2})`. -/
theorem quarticGaussian_tail_rank_error (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ r : ℕ, N ≤ r →
      |(∫ θ : ℝ, quarticGaussian b c (quarticRadius b c r) θ) -
        (∫ θ in (-Real.pi / 4)..(Real.pi / 4), quarticGaussian b c (quarticRadius b c r) θ)| ≤
          C / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
  have hc' : 0 < (Real.pi / 4) ^ 2 / 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_exp_neg_mul_le_inv_rpow hc' (3 / 2))
  refine ⟨Real.sqrt (4 * Real.pi), by positivity, max N 1, le_max_right _ _, ?_⟩
  intro r hr
  have hrN : N ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hrpos : 0 < r := by omega
  have hrreal : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hbv := (quarticVariance_bounds hb hc r hrpos).1
  have ht := gaussian_tail_integral_bound (a := Real.pi / 4)
    (b := quarticVariance b c (quarticRadius b c r)) (t := (r : ℝ))
    (by positivity) (hrreal.trans hbv) hrreal hbv
  have hdecay : Real.exp (-(r : ℝ) * (Real.pi / 4) ^ 2 / 4) ≤
      1 / (r : ℝ) ^ (3 / 2 : ℝ) := by
    convert hN r hrN using 1
    congr 1
    ring
  rw [← rpow_three_halves (r : ℝ) (Nat.cast_nonneg r)]
  calc
    _ ≤ Real.exp (-(r : ℝ) * (Real.pi / 4) ^ 2 / 4) * Real.sqrt (4 * Real.pi) := by
      simpa only [quarticGaussian, neg_div] using ht
    _ ≤ (1 / (r : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (4 * Real.pi) :=
      mul_le_mul_of_nonneg_right hdecay (Real.sqrt_nonneg _)
    _ = _ := by ring

private theorem abs_three_arc_comparison (a b c u v : ℝ) :
    |a + b + c - v| ≤ |a + c| + |b - u| + |v - u| := by
  have h1 := abs_add_le (a + c) (b - u)
  have h2 := abs_add_le ((a + c) + (b - u)) (u - v)
  have hswap := abs_sub_comm u v
  rw [show a + b + c - v = (a + c) + (b - u) + (u - v) by ring]
  linarith

/-- The circle integral is close to the whole-line Gaussian. -/
theorem quartic_integral_rank_error (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ r : ℕ, N ≤ r →
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      |(∫ θ in (-Real.pi)..Real.pi, quarticRealKernel b c (quarticRadius b c r) d θ) -
        ∫ θ : ℝ, quarticGaussian b c (quarticRadius b c r) θ| ≤
          C / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
  obtain ⟨Co, hCo, No, hNo, ho⟩ := quartic_outer_integral_rank_error hb hc
  obtain ⟨Cg, hCg, Ng, _, hg⟩ := quarticGaussian_tail_rank_error hb hc
  refine ⟨Co + 134217728 + Cg, by positivity, max No Ng,
    hNo.trans (le_max_left _ _), ?_⟩
  intro r hr d hd0 hd1
  have hrNo : No ≤ r := (le_max_left _ _).trans hr
  have hrNg : Ng ≤ r := (le_max_right _ _).trans hr
  have hrpos : 0 < r := lt_of_lt_of_le (by omega : 0 < No) hrNo
  have houter := ho r hrNo d hd0 hd1
  have hgaussian := hg r hrNg
  have hcentral := quarticCentral_integral_error hb hc r hrpos hd0 hd1
  let H : ℝ → ℝ := quarticRealKernel b c (quarticRadius b c r) d
  let G : ℝ → ℝ := quarticGaussian b c (quarticRadius b c r)
  have hH : Continuous H := continuous_quarticRealKernel (quarticRadius b c r) d
  have hsplit : (∫ θ in (-Real.pi)..Real.pi, H θ) =
      (∫ θ in (-Real.pi)..(-Real.pi / 4), H θ) +
      (∫ θ in (-Real.pi / 4)..(Real.pi / 4), H θ) +
      (∫ θ in (Real.pi / 4)..Real.pi, H θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hH.intervalIntegrable (μ := volume) (-Real.pi) (-Real.pi / 4))
      (hH.intervalIntegrable (μ := volume) (-Real.pi / 4) Real.pi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hH.intervalIntegrable (μ := volume) (-Real.pi / 4) (Real.pi / 4))
      (hH.intervalIntegrable (μ := volume) (Real.pi / 4) Real.pi)
    linarith
  have htriangle := abs_three_arc_comparison
    (∫ θ in (-Real.pi)..(-Real.pi / 4), H θ)
    (∫ θ in (-Real.pi / 4)..(Real.pi / 4), H θ)
    (∫ θ in (Real.pi / 4)..Real.pi, H θ)
    (∫ θ in (-Real.pi / 4)..(Real.pi / 4), G θ)
    (∫ θ : ℝ, G θ)
  rw [← hsplit] at htriangle
  calc
    _ ≤ _ := htriangle
    _ ≤ Co / ((r : ℝ) * Real.sqrt (r : ℝ)) +
        134217728 / ((r : ℝ) * Real.sqrt (r : ℝ)) +
        Cg / ((r : ℝ) * Real.sqrt (r : ℝ)) :=
      add_le_add (add_le_add houter hcentral) hgaussian
    _ = _ := by ring

theorem integral_quarticGaussian (ρ : ℝ) :
    (∫ θ : ℝ, quarticGaussian b c ρ θ) =
      Real.sqrt (2 * Real.pi / quarticVariance b c ρ) := by
  simp_rw [quarticGaussian, show ∀ θ : ℝ,
    -(quarticVariance b c ρ) * θ ^ 2 / 2 = -(quarticVariance b c ρ / 2) * θ ^ 2
    from fun θ => by ring]
  rw [integral_gaussian]
  congr 1
  ring

theorem quarticGaussian_normalization {ρ : ℝ} (hV : 0 < quarticVariance b c ρ) :
    Real.sqrt (2 * Real.pi * quarticVariance b c ρ) / (2 * Real.pi) *
      (∫ θ : ℝ, quarticGaussian b c ρ θ) = 1 := by
  rw [integral_quarticGaussian]
  have hp : 0 < 2 * Real.pi := by positivity
  have hs : Real.sqrt (2 * Real.pi * quarticVariance b c ρ) *
      Real.sqrt (2 * Real.pi / quarticVariance b c ρ) = 2 * Real.pi := by
    apply (sq_eq_sq₀ (by positivity) hp.le).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  calc
    _ = (Real.sqrt (2 * Real.pi * quarticVariance b c ρ) *
        Real.sqrt (2 * Real.pi / quarticVariance b c ρ)) / (2 * Real.pi) := by ring
    _ = 1 := by rw [hs]; field_simp

theorem quartic_normalizer_bound (hb : 0 ≤ b) (hc : 0 ≤ c) (r : ℕ) (hr : 0 < r) :
    Real.sqrt (2 * Real.pi * quarticVariance b c (quarticRadius b c r)) / (2 * Real.pi) ≤
      2 * Real.sqrt (r : ℝ) := by
  have hbound := (quarticVariance_bounds hb hc r hr).2
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc
      2 * Real.pi * quarticVariance b c (quarticRadius b c r) ≤
          8 * Real.pi * (r : ℝ) := by nlinarith [Real.pi_pos]
      _ ≤ (2 * Real.sqrt (r : ℝ) * (2 * Real.pi)) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt hrpos.le]
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) hrpos.le,
          mul_nonneg (sub_nonneg.mpr hp) (by positivity : 0 ≤ Real.pi * (r : ℝ))]

/-- The normalized saddle integral is `1 + O(1/r)`, uniformly in the amplitude. -/
theorem normalizedQuarticIntegral_rank_error (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ r : ℕ, N ≤ r →
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      |normalizedQuarticIntegral b c (quarticRadius b c r) d - 1| ≤ C / (r : ℝ) := by
  obtain ⟨C, hC, N, hN, h⟩ := quartic_integral_rank_error hb hc
  refine ⟨2 * C, by positivity, N, hN, ?_⟩
  intro r hr d hd0 hd1
  have hrpos' : 0 < r := lt_of_lt_of_le (by omega : 0 < N) hr
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hrpos'
  have hspos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
  have hV := quarticVariance_pos hb hc (quarticRadius_pos hb hc r hrpos')
  have herror := h r hr d hd0 hd1
  rw [normalizedQuarticIntegral, ← quarticGaussian_normalization hV, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤
      Real.sqrt (2 * Real.pi * quarticVariance b c (quarticRadius b c r)) / (2 * Real.pi))]
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * quarticVariance b c (quarticRadius b c r)) / (2 * Real.pi)) *
        (C / ((r : ℝ) * Real.sqrt (r : ℝ))) :=
      mul_le_mul_of_nonneg_left herror (by positivity)
    _ ≤ (2 * Real.sqrt (r : ℝ)) * (C / ((r : ℝ) * Real.sqrt (r : ℝ))) :=
      mul_le_mul_of_nonneg_right (quartic_normalizer_bound hb hc r hrpos') (by positivity)
    _ = 2 * C / (r : ℝ) := by field_simp

end SymmetricSubgroupAsymptotics.OrderMoments
