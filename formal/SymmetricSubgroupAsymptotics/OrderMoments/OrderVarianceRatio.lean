module

public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentCorollary

@[expose] public section

/-!
# The variance of the order relative to the square of its mean

For a uniform random subgroup `G` of `S_n`,
`ln(Var(|G|)/E[|G|]²) = (21/2 - 7√2)√(n/12) + O(n^{1/4})`
(`orderVarianceLogRatio_of_weightedT1`). With `n = 2m + ε`, the main terms of the mean and the
variance are `exp(meanLogMain ε m)` and `exp(varianceLogMain ε m)`, and
`varianceLogMain ε m - 2 meanLogMain ε m = (21/2 - 7√2)√(m/6) + O(m^{1/4})`
(`varianceLogMain_sub_two_meanLogMain`, `abs_varianceLogMain_sub_le`). Relative errors of at most
`1/2` in the mean and the variance change `ln(Var/E²)` by at most `3`
(`abs_log_div_sq_sub_le`, `log_div_sq_of_estimates`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- `|ln x| ≤ 1` if `|x - 1| ≤ 1/2`. -/
theorem abs_log_le_one_of_abs_sub_one_le {x : ℝ} (h : |x - 1| ≤ 1 / 2) : |Real.log x| ≤ 1 := by
  have hx := abs_le.mp h
  have hpos : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  have h3 : x⁻¹ ≤ 2 := by
    have h2inv : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [inv_le_comm₀ hpos two_pos, h2inv]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- If `μ = M(1 + δ₁)` and `v = V(1 + δ₂)` with `|δ₁|, |δ₂| ≤ 1/2`, then `ln(v/μ²)` is within
`3` of `ln V - 2 ln M`. -/
theorem abs_log_div_sq_sub_le {μ v M V : ℝ} (hM : 0 < M) (hV : 0 < V)
    (h₁ : |μ / M - 1| ≤ 1 / 2) (h₂ : |v / V - 1| ≤ 1 / 2) :
    |Real.log (v / μ ^ 2) - (Real.log V - 2 * Real.log M)| ≤ 3 := by
  have ha := abs_log_le_one_of_abs_sub_one_le h₁
  have hb := abs_log_le_one_of_abs_sub_one_le h₂
  have ha0 : 0 < μ / M := by
    have := (abs_le.mp h₁).1
    linarith
  have hb0 : 0 < v / V := by
    have := (abs_le.mp h₂).1
    linarith
  have hμ : 0 < μ := by
    have h := mul_pos ha0 hM
    rwa [div_mul_cancel₀ _ hM.ne'] at h
  have hv : 0 < v := by
    have h := mul_pos hb0 hV
    rwa [div_mul_cancel₀ _ hV.ne'] at h
  have e1 : Real.log (v / μ ^ 2) = Real.log v - 2 * Real.log μ := by
    rw [Real.log_div hv.ne' (pow_pos hμ 2).ne', Real.log_pow, Nat.cast_ofNat]
  rw [Real.log_div hμ.ne' hM.ne'] at ha
  rw [Real.log_div hv.ne' hV.ne'] at hb
  rw [e1]
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith

/-- `√(m/6) ≤ √(n/12) ≤ √(m/6) + 1` for `m = ⌊n/2⌋`. -/
theorem sqrt_div_six_le (n : ℕ) :
    Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) ≤ Real.sqrt ((n : ℝ) / 12) ∧
      Real.sqrt ((n : ℝ) / 12) ≤ Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) + 1 := by
  have h1 : 2 * (n / 2) ≤ n := by omega
  have h2 : n ≤ 2 * (n / 2) + 1 := by omega
  have h1' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  have hX0 : 0 ≤ Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) := Real.sqrt_nonneg _
  have hX2 : Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) ^ 2 = ((n / 2 : ℕ) : ℝ) / 6 :=
    Real.sq_sqrt (by positivity)
  constructor
  · apply Real.sqrt_le_sqrt
    linarith
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith

/-- `(96m)^{1/4} ≤ 3 n^{1/4}` and `(3m)^{1/4} ≤ 3 n^{1/4}` for `m = ⌊n/2⌋`. -/
theorem rpow_quarter_mul_half_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 162) (n : ℕ) :
    (a * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  apply rpow_quarter_le_of_le_pow_four (mul_nonneg ha0 (Nat.cast_nonneg _)) (by positivity)
  have h4 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hm : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by
    have : 2 * (n / 2) ≤ n := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [mul_pow, h4]
  nlinarith

/-- The shape of the bound on `ln(V) - 2 ln(M) - κ√(n/12)`. -/
theorem abs_main_sub_le {κ γ c θ d X S Y t s ε : ℝ} (hXS : X ≤ S) (hSX : S ≤ X + 1)
    (hY0 : 0 ≤ Y) (hYt : Y ≤ 3 * t) (ht : 1 ≤ t) (hs : |s| = 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |κ * X + γ * Y + (c - 2 * s * θ + ε * d) - κ * S| ≤
      (|κ| + 3 * |γ| + (|c| + 2 * |θ| + |d|)) * t := by
  have h1 : |κ * (X - S)| ≤ |κ| := by
    rw [abs_mul]
    have : |X - S| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |κ| * |X - S| ≤ |κ| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg κ)
      _ = |κ| := mul_one _
  have h2 : |γ * Y| ≤ |γ| * (3 * t) := by
    rw [abs_mul, abs_of_nonneg hY0]
    exact mul_le_mul_of_nonneg_left hYt (abs_nonneg γ)
  have h3 : |s * θ| ≤ |θ| := by rw [abs_mul, hs, one_mul]
  have h4 : |ε * d| ≤ |d| := by
    rw [abs_mul, abs_of_nonneg hε0]
    calc ε * |d| ≤ 1 * |d| := mul_le_mul_of_nonneg_right hε1 (abs_nonneg d)
      _ = |d| := one_mul _
  have hR : 0 ≤ |c| + 2 * |θ| + |d| := by positivity
  have e1 : |κ| ≤ |κ| * t := le_mul_of_one_le_right (abs_nonneg κ) ht
  have e2 : |c| + 2 * |θ| + |d| ≤ (|c| + 2 * |θ| + |d|) * t := le_mul_of_one_le_right hR ht
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  obtain ⟨h4a, h4b⟩ := abs_le.mp h4
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  rw [abs_le]
  constructor <;> linarith

/-- `ln V - 2 ln M` for the main terms of the variance and the mean of `|G|`. -/
theorem varianceLogMain_sub_two_meanLogMain (ε m : ℕ) :
    varianceLogMain ε m - 2 * meanLogMain ε m =
      (21 / 2 - 7 * Real.sqrt 2) * Real.sqrt ((m : ℝ) / 6) +
        (((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / 2 - ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1)) *
          (96 * (m : ℝ)) ^ (1 / 4 : ℝ) +
        (Real.log 2 / 2 - 35 / 16 + 17 / 12 -
          2 * (-1 : ℝ) ^ m * Real.log (binaryTheta (1 / 2) / binaryTheta 0) +
          (ε : ℝ) * (Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) -
            2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))))) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hs : 7 / Real.sqrt 2 = 7 / 2 * Real.sqrt 2 := by
    rw [div_eq_iff hpos.ne']
    nlinarith [h2]
  unfold meanLogMain varianceLogMain
  rw [hs]
  ring

/-- `ln V - 2 ln M = (21/2 - 7√2)√(n/12) + O(n^{1/4})` for the main terms of the variance and the
mean of `|G|`. -/
theorem abs_varianceLogMain_sub_le :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      |varianceLogMain (n % 2) (n / 2) - 2 * meanLogMain (n % 2) (n / 2) -
          (21 / 2 - 7 * Real.sqrt 2) * Real.sqrt ((n : ℝ) / 12)| ≤
        K * (n : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨|21 / 2 - 7 * Real.sqrt 2| +
      3 * |((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / 2 - ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1)| +
      (|Real.log 2 / 2 - 35 / 16 + 17 / 12| +
        2 * |Real.log (binaryTheta (1 / 2) / binaryTheta 0)| +
        |Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) - 2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)))|) +
      1, by positivity, fun n hn ↦ ?_⟩
  rw [varianceLogMain_sub_two_meanLogMain]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn' (by norm_num)
  obtain ⟨hXS, hSX⟩ := sqrt_div_six_le n
  have hY0 : 0 ≤ (96 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by positivity
  have hYt := rpow_quarter_mul_half_le (a := 96) (by norm_num) (by norm_num) n
  have hs : |(-1 : ℝ) ^ (n / 2)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have hε0 : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε1 : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
    have : n % 2 ≤ 1 := by omega
    exact_mod_cast this
  refine (abs_main_sub_le hXS hSX hY0 hYt ht hs hε0 hε1).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- From the estimates of the mean `μ_n` and the variance `v_n` with main terms `exp(L_μ(n))` and
`exp(L_v(n))`, where `L_v(n) - 2L_μ(n) = κ√(n/12) + O(n^{1/4})`:
`ln(v_n/μ_n²) = κ√(n/12) + O(n^{1/4})`. -/
theorem log_div_sq_of_estimates {μ v Lμ Lv : ℕ → ℝ} {κ C₁ C₂ : ℝ} {N₁ N₂ : ℕ}
    (hmain : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      |Lv n - 2 * Lμ n - κ * Real.sqrt ((n : ℝ) / 12)| ≤ K * (n : ℝ) ^ (1 / 4 : ℝ))
    (h₁ : ∀ n, N₁ ≤ n → |μ n / Real.exp (Lμ n) - 1| ≤ C₁ * (n : ℝ) ^ (-(1 / 4 : ℝ)))
    (h₂ : ∀ n, N₂ ≤ n → |v n / Real.exp (Lv n) - 1| ≤ C₂ * (n : ℝ) ^ (-(1 / 4 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log (v n / μ n ^ 2) - κ * Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨K, hK, hmain⟩ := hmain
  have hD : 0 < 2 * (|C₁| + |C₂| + 1) := by positivity
  obtain ⟨Nt, hNt⟩ := eventually_rpow_neg_quarter_le (one_div_pos.mpr hD)
  refine ⟨K + 3, by linarith, N₁ + N₂ + Nt + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hq : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / (2 * (|C₁| + |C₂| + 1)) := hNt n (by omega)
  have hq0 : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hsmall : ∀ C : ℝ, |C| ≤ |C₁| + |C₂| + 1 → C * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
    intro C hC
    have hne : |C₁| + |C₂| + 1 ≠ 0 := by positivity
    calc C * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ |C| * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hq0
      _ ≤ (|C₁| + |C₂| + 1) * (1 / (2 * (|C₁| + |C₂| + 1))) :=
          mul_le_mul hC hq hq0 (by positivity)
      _ = 1 / 2 := by field_simp
  have e1 := (h₁ n (by omega)).trans (hsmall C₁ (by linarith [abs_nonneg C₂]))
  have e2 := (h₂ n (by omega)).trans (hsmall C₂ (by linarith [abs_nonneg C₁]))
  have hlog := abs_log_div_sq_sub_le (Real.exp_pos _) (Real.exp_pos _) e1 e2
  rw [Real.log_exp, Real.log_exp] at hlog
  have hm := hmain n hn1
  have ht : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  calc |Real.log (v n / μ n ^ 2) - κ * Real.sqrt ((n : ℝ) / 12)|
      ≤ |Real.log (v n / μ n ^ 2) - (Lv n - 2 * Lμ n)| +
        |Lv n - 2 * Lμ n - κ * Real.sqrt ((n : ℝ) / 12)| := abs_sub_le _ _ _
    _ ≤ 3 + K * (n : ℝ) ^ (1 / 4 : ℝ) := add_le_add hlog hm
    _ ≤ (K + 3) * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith

/-- `ln(Var(|G|)/E[|G|]²) = (21/2 - 7√2)√(n/12) + O(n^{1/4})` for a uniform random subgroup `G`
of `S_n`, from the weighted T1. -/
theorem orderVarianceLogRatio_of_weightedT1 (hT : WeightedT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log ((∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), ((Nat.card H : ℝ) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), (Nat.card K : ℝ)) / subgroupCount n) ^ 2) /
            subgroupCount n /
          ((∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Nat.card H : ℝ)) / subgroupCount n) ^ 2) -
        (21 / 2 - 7 * Real.sqrt 2) * Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, -, N₁, h₁⟩ := orderMean_of_weightedT1 hT
  obtain ⟨C₂, -, N₂, h₂⟩ := orderVariance_of_weightedT1 hT
  simp only [orderMeanMain_eq] at h₁
  simp only [orderVarianceMain_eq] at h₂
  exact log_div_sq_of_estimates abs_varianceLogMain_sub_le h₁ h₂

end SymmetricSubgroupAsymptotics.OrderMoments
