module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassOrderModelMoments

@[expose] public section

/-!
# The class mean and variance of `log₂ |G|`

Let `G` be a uniform random conjugacy class of subgroups of `S_n`. If the class form of T1 holds,
then, with `γ̃_n = -35/24` for even `n` and `γ̃_n = log₂ 3 - 25/12` for odd `n`,
- `E[log₂ |G|] = 3n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 + γ̃_n + O(n^{-1/4})`
  (`classOrderLogMean_even_of_classT1`, `classOrderLogMean_odd_of_classT1`);
- `Var(log₂ |G|) = (7/8)√(n/6) + O(n^{1/4})` (`classOrderLogVariance_of_classT1`);
- for even `n`, `E[log₂ |Z(G)|] = n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 - 35/24 + O(n^{-1/4})`
  (`classCenterLogMean_even_of_classT1`).

The proofs transfer the mean and the second moment to the class model
(`ConjugacyClasses/EvenClassInvariantTransfer.lean`, `ConjugacyClasses/OddClassOrderTransfer.lean`)
and evaluate them there (`ConjugacyClasses/ClassOrderModelMoments.lean`), with the class mean and
variance of the kernel rank from `ConjugacyClasses/ClassKernelRankMoments.lean`. With
`η = (24n)^{1/4}`, `√(n/6) = η²/12` and `(3n/2)^{1/4} = η/2`; at even `n = 2R`, `η` is the class
scale `L = (48R)^{1/4}`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### The scales `L = (48R)^{1/4}` and `η = (24n)^{1/4}` -/

theorem classScale_pow_four (R : ℕ) : weightedScale 1 R ^ 4 = 48 * (R : ℝ) := by
  have h4 := weightedScale_pow_four 1 R
  have hc : weightedQuartic 1 = 1 / 192 := by unfold weightedQuartic; norm_num
  rw [hc] at h4
  linarith

theorem rpow_quarter_le_classScale {n R : ℕ} (h : n ≤ 48 * R) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ weightedScale 1 R := by
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  apply (pow_le_pow_iff_left₀ hn (weightedScale_nonneg 1 R) (show 4 ≠ 0 by decide)).mp
  rw [rpow_quarter_pow_four (Nat.cast_nonneg n), classScale_pow_four]
  exact_mod_cast h

theorem one_div_classScale_le {n R : ℕ} (hn : 0 < n) (h : n ≤ 48 * R) :
    1 / weightedScale 1 R ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
  exact one_div_le_one_div_of_le hn0 (rpow_quarter_le_classScale h)

theorem classScale_le_rpow {n R : ℕ} (h : 2 * R ≤ n) :
    weightedScale 1 R ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn : (0 : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  apply (pow_le_pow_iff_left₀ (weightedScale_nonneg 1 R) hn (show 4 ≠ 0 by decide)).mp
  rw [mul_pow, rpow_quarter_pow_four (Nat.cast_nonneg n), classScale_pow_four]
  have : (2 * R : ℝ) ≤ n := by exact_mod_cast h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  norm_num
  linarith

theorem rpow_quarter_le_eta24 (n : ℕ) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ (24 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
  Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (by norm_num)

theorem one_div_eta24_le {n : ℕ} (hn : 0 < n) :
    1 / (24 * (n : ℝ)) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
  exact one_div_le_one_div_of_le hn0 (rpow_quarter_le_eta24 n)

theorem eta24_pow_four (n : ℕ) : ((24 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = 24 * n :=
  rpow_quarter_pow_four (by positivity)

/-- `√(n/6) = η²/12` with `η = (24n)^{1/4}`. -/
theorem sqrt_div_six (n : ℕ) :
    Real.sqrt ((n : ℝ) / 6) = ((24 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 / 12 := by
  have h4 := eta24_pow_four n
  have hsq : (((24 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 / 12) ^ 2 = (n : ℝ) / 6 := by
    have : (((24 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 / 12) ^ 2 =
        ((24 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 / 144 := by ring
    rw [this, h4]
    ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- `(3n/2)^{1/4} = η/2` with `η = (24n)^{1/4}`. -/
theorem quarter_three_halves (n : ℕ) :
    (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) = (24 * (n : ℝ)) ^ (1 / 4 : ℝ) / 2 := by
  have ha : (0 : ℝ) ≤ (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) := by positivity
  have hb : (0 : ℝ) ≤ (24 * (n : ℝ)) ^ (1 / 4 : ℝ) / 2 := by positivity
  apply (pow_left_inj₀ ha hb (show 4 ≠ 0 by decide)).mp
  rw [rpow_quarter_pow_four (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) / 2), div_pow, eta24_pow_four]
  ring

/-- At even degree `n = 2R`, `η` is the class scale `L = (48R)^{1/4}`. -/
theorem even_classScale (R : ℕ) :
    weightedScale 1 R = (24 * ((2 * R : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
  have hb : (0 : ℝ) ≤ (24 * ((2 * R : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by positivity
  apply (pow_left_inj₀ (weightedScale_nonneg 1 R) hb (show 4 ≠ 0 by decide)).mp
  rw [classScale_pow_four, eta24_pow_four]
  push_cast
  ring

/-! ### Steps in the rank -/

/-- The class mean of the kernel rank changes by `O(1)` from rank `R - 1` to rank `R`. -/
theorem classKernelRankMean_step_bound :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      |classKernelRankMean R - classKernelRankMean (R - 1)| ≤ M := by
  obtain ⟨KE, hKE, NE, hNE, hE⟩ := classKernelRankMean_error
  obtain ⟨N', hN', hexp⟩ := classRadius_expansion
  refine ⟨2 * KE + 12, by positivity, NE + N' + 2, fun R hR ↦ ?_⟩
  have hL1 : 1 ≤ weightedScale 1 R := by linarith [(hexp R (by omega)).1]
  have hL1' : 1 ≤ weightedScale 1 (R - 1) := by linarith [(hexp (R - 1) (by omega)).1]
  obtain ⟨h1a, h1b⟩ := abs_le.mp (hE R (by omega))
  obtain ⟨h2a, h2b⟩ := abs_le.mp (hE (R - 1) (by omega))
  have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hd : weightedScale 1 R ^ 4 - weightedScale 1 (R - 1) ^ 4 = 48 := by
    rw [classScale_pow_four, classScale_pow_four, hcast]
    ring
  have hsq := sq_sub_sq_le_of_pow_four (by linarith) (weightedScale_nonneg 1 (R - 1)) hd
  have hlin := sub_le_of_pow_four (by linarith) (weightedScale_nonneg 1 (R - 1)) hd
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 48)] at hsq hlin
  have h48a : 48 / weightedScale 1 R ^ 2 ≤ 48 := div_le_self (by norm_num) (one_le_pow₀ hL1)
  have h48b : 48 / weightedScale 1 R ^ 3 ≤ 48 := div_le_self (by norm_num) (one_le_pow₀ hL1)
  obtain ⟨h3a, h3b⟩ := abs_le.mp (hsq.trans h48a)
  obtain ⟨h4a, h4b⟩ := abs_le.mp (hlin.trans h48b)
  have hK1 : KE / weightedScale 1 R ≤ KE := div_le_self hKE.le hL1
  have hK2 : KE / weightedScale 1 (R - 1) ≤ KE := div_le_self hKE.le hL1'
  rw [hcast] at h2a h2b
  rw [abs_le]
  constructor <;> linarith

/-- `c̃_R / c̃_{R-1} ≤ 8 / L` for large `R`. -/
theorem classCoefficient_ratio_le_scale :
    ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      classCoefficient R / classCoefficient (R - 1) ≤ 8 / weightedScale 1 R := by
  obtain ⟨C, hC, N0, hN0, h⟩ := classCoefficient_shifted_ratio_error
  obtain ⟨N', hN', hexp⟩ := classRadius_expansion
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * C)
  refine ⟨N0 + N' + M + 306, fun R hR ↦ ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  obtain ⟨hL8, -, hρL, -⟩ := hexp R (by omega)
  have hρ := classRadius_pos (show 0 < R by omega)
  have hL4 := classScale_pow_four R
  have hRr : (306 : ℝ) ≤ R := by exact_mod_cast (show 306 ≤ R by omega)
  have hL11 : 11 ≤ weightedScale 1 R := by
    by_contra hlt
    have hlt' : weightedScale 1 R < 11 := not_le.mp hlt
    have h114 : weightedScale 1 R ^ 4 < 11 ^ 4 :=
      pow_lt_pow_left₀ hlt' (weightedScale_nonneg 1 R) (by norm_num)
    norm_num at h114
    linarith
  have hLpos : 0 < weightedScale 1 R := by linarith
  have h28 : 28 / weightedScale 1 R ≤ weightedScale 1 R / 4 := by
    rw [div_le_iff₀ hLpos]
    nlinarith
  have hρ4 : weightedScale 1 R / 4 ≤ classRadius R := by
    have := (abs_le.mp hρL).1
    linarith
  have h1 := h R (by omega)
  have hCR : C / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR0]
    have : (M : ℝ) ≤ R := by exact_mod_cast (show M ≤ R by omega)
    linarith
  have hCρ : C * classRadius R / R ≤ classRadius R / 2 := by
    calc C * classRadius R / R = classRadius R * (C / R) := by ring
      _ ≤ classRadius R * (1 / 2) := mul_le_mul_of_nonneg_left hCR hρ.le
      _ = _ := by ring
  have hlow : weightedScale 1 R / 8 ≤ classCoefficient (R - 1) / classCoefficient R := by
    have := (abs_le.mp h1).1
    linarith
  have hc := classCoefficient_pos R
  have hc' := classCoefficient_pos (R - 1)
  rw [div_le_div_iff₀ hc' hLpos]
  rw [le_div_iff₀ hc] at hlow
  linarith

/-! ### Mixtures of two values -/

theorem classMixture_sub_right_le {c c' X₁ X₂ : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    |(c * X₁ + c' * X₂) / (c + c') - X₂| ≤ c / c' * |X₁ - X₂| := by
  have hden : 0 < c + c' := by positivity
  have hid : (c * X₁ + c' * X₂) / (c + c') - X₂ = c * (X₁ - X₂) / (c + c') := by
    field_simp <;> ring
  rw [hid, abs_div, abs_mul, abs_of_pos hc, abs_of_pos hden, div_le_iff₀ hden]
  have e : c / c' * |X₁ - X₂| * (c + c') = c / c' * |X₁ - X₂| * c + c * |X₁ - X₂| := by
    field_simp <;> ring
  have : 0 ≤ c / c' * |X₁ - X₂| * c := by positivity
  linarith

theorem classMixture_sub_left_le {c c' X₁ X₂ : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    |(c * X₁ + c' * X₂) / (c + c') - X₁| ≤ |X₁ - X₂| := by
  have hden : 0 < c + c' := by positivity
  have hid : (c * X₁ + c' * X₂) / (c + c') - X₁ = -(c' / (c + c') * (X₁ - X₂)) := by
    field_simp <;> ring
  have hw : c' / (c + c') ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  rw [hid, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < c' / (c + c'))]
  calc c' / (c + c') * |X₁ - X₂| ≤ 1 * |X₁ - X₂| :=
        mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = _ := one_mul _

theorem classMixture_sub_right_le_one {c c' X₁ X₂ : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    |(c * X₁ + c' * X₂) / (c + c') - X₂| ≤ |X₁ - X₂| := by
  have hden : 0 < c + c' := by positivity
  have hid : (c * X₁ + c' * X₂) / (c + c') - X₂ = c / (c + c') * (X₁ - X₂) := by
    field_simp <;> ring
  have hw : c / (c + c') ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < c / (c + c'))]
  calc c / (c + c') * |X₁ - X₂| ≤ 1 * |X₁ - X₂| :=
        mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = _ := one_mul _

theorem classMixture_sub_le {c c' X₁ X₂ Y : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    |(c * X₁ + c' * X₂) / (c + c') - Y| ≤ |X₁ - Y| + |X₂ - Y| := by
  have hden : 0 < c + c' := by positivity
  have hid : (c * X₁ + c' * X₂) / (c + c') - Y =
      c / (c + c') * (X₁ - Y) + c' / (c + c') * (X₂ - Y) := by
    field_simp <;> ring
  have hw1 : c / (c + c') ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  have hw2 : c' / (c + c') ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c / (c + c')),
    abs_of_pos (by positivity : 0 < c' / (c + c'))]
  have h1 := mul_le_mul_of_nonneg_right hw1 (abs_nonneg (X₁ - Y))
  have h2 := mul_le_mul_of_nonneg_right hw2 (abs_nonneg (X₂ - Y))
  linarith

/-! ### The class mean of `log₂ |G|` -/

/-- If the class form of T1 holds, then for even `n` the mean of `log₂ |G|` over the conjugacy
classes of subgroups `G` of `S_n` is `3n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 - 35/24 + O(n^{-1/4})`. -/
theorem classOrderLogMean_even_of_classT1 (hT : ClassT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |classInvariantSum n (orderInvariant fun M ↦ Real.logb 2 M) / subgroupClassCount n -
          (3 * (n : ℝ) / 8 + 5 / 4 * Real.sqrt ((n : ℝ) / 6) -
            (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) / 4 - 35 / 24)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨c, K, hc, hK, N0, htr⟩ := even_classInvariantMean_transfer_of_classT1 hT
  obtain ⟨KE, hKE, NE, hNE, hE⟩ := classKernelRankMean_error
  obtain ⟨N1, hN1⟩ := eventually_pow_mul_exp_le (by positivity : 0 < c / 2) 2
  refine ⟨K + KE, by positivity, max (2 * N0) (max (2 * NE) (max N1 2)), fun n hn hev ↦ ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R, n = 2 * R := by
    obtain ⟨R, hR⟩ := hev
    exact ⟨R, by omega⟩
  have hR0 : N0 ≤ R := by omega
  have hRE : NE ≤ R := by omega
  have hn2 : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
  have h1 := htr R hR0 (isGroupInvariant_orderInvariant fun M ↦ Real.logb 2 (M : ℝ))
    (((2 * R : ℕ) : ℝ) ^ 2)
    (orderInvariant_bound (fun M ↦ Real.logb 2 (M : ℝ)) _
      (fun M hM1 hM2 ↦ abs_logb_le_sq hM1 hM2) (le_refl (2 * R).factorial))
  rw [evenClassModelMean_logb] at h1
  have hexp : K * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) ≤
      K * ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have := hN1 (2 * R) (by omega)
    rw [show -(c / 2) * ((2 * R : ℕ) : ℝ) = -c * R by rw [hn2]; ring] at this
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hK.le
  have h2 := hE R hRE
  have hξ := one_div_classScale_le (n := 2 * R) (R := R) (by omega) (by omega)
  have hK2 : KE / weightedScale 1 R ≤ KE * ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hξ hKE.le
  rw [sqrt_div_six, quarter_three_halves, ← even_classScale]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = classInvariantSum (2 * R)
      (orderInvariant fun M ↦ Real.logb 2 M) / subgroupClassCount (2 * R) := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  have htri := abs_sub_le A (R / 2 + classKernelRankMean R)
    (3 * ((2 * R : ℕ) : ℝ) / 8 + 5 / 4 * (weightedScale 1 R ^ 2 / 12) -
      weightedScale 1 R / 2 / 4 - 35 / 24)
  have heq : (R / 2 + classKernelRankMean R) -
      (3 * ((2 * R : ℕ) : ℝ) / 8 + 5 / 4 * (weightedScale 1 R ^ 2 / 12) -
        weightedScale 1 R / 2 / 4 - 35 / 24) =
      classKernelRankMean R - ((R : ℝ) / 4 + 5 * weightedScale 1 R ^ 2 / 48 -
        weightedScale 1 R / 8 - 35 / 24) := by
    rw [hn2]
    ring
  rw [heq] at htri
  have hsplit : (K + KE) * ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) =
      K * ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) + KE * ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  rw [hsplit]
  linarith

/-- If the class form of T1 holds, then for odd `n` the mean of `log₂ |G|` over the conjugacy
classes of subgroups `G` of `S_n` is
`3n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 + log₂ 3 - 25/12 + O(n^{-1/4})`. -/
theorem classOrderLogMean_odd_of_classT1 (hT : ClassT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |classInvariantSum n (orderInvariant fun M ↦ Real.logb 2 M) / subgroupClassCount n -
          (3 * (n : ℝ) / 8 + 5 / 4 * Real.sqrt ((n : ℝ) / 6) -
            (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) / 4 + Real.logb 2 3 - 25 / 12)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨c, K, hc, hK, N0, htr⟩ := odd_classOrderMean_transfer_of_classT1 hT
  obtain ⟨KE, hKE, NE, hNE, hE⟩ := classKernelRankMean_error
  obtain ⟨M, hM, NM, hstep⟩ := classKernelRankMean_step_bound
  obtain ⟨NC, hratio⟩ := classCoefficient_ratio_le_scale
  obtain ⟨N1, hN1⟩ := eventually_pow_mul_exp_le (by positivity : 0 < c / 2) 2
  have hlog3 : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  refine ⟨K * (2 : ℝ) ^ (c / 2) + 8 * (M + Real.logb 2 3) + 24 + KE, by positivity,
    max (2 * N0 + 1) (max (2 * NE + 3) (max (2 * NM) (max (2 * NC) (max N1 5)))),
    fun n hn hodd ↦ ?_⟩
  obtain ⟨R, rfl⟩ := hodd
  have hR0 : N0 ≤ R := by omega
  have hRE : NE ≤ R - 1 := by omega
  have hRM : NM ≤ R := by omega
  have hRC : NC ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have hn : ((2 * R + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by push_cast; ring
  have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  set q : ℝ := ((2 * R + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) with hq
  have hq0 : 0 ≤ q := by positivity
  -- the transfer
  have h1 := htr R hR0 (fun M ↦ Real.logb 2 (M : ℝ)) (((2 * R + 1 : ℕ) : ℝ) ^ 2)
    (fun M hM1 hM2 ↦ abs_logb_le_sq hM1 hM2)
  rw [oddClassModelMean_logb R (by omega)] at h1
  have hexp : K * ((2 * R + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) ≤
      K * (2 : ℝ) ^ (c / 2) * q := by
    have := hN1 (2 * R + 1) (by omega)
    have hsplit : (2 : ℝ) ^ (-c * R) =
        (2 : ℝ) ^ (c / 2) * (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), hn]
      congr 1
      ring
    rw [hsplit]
    calc K * ((2 * R + 1 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ (c / 2) * (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ))) =
          K * (2 : ℝ) ^ (c / 2) * (((2 * R + 1 : ℕ) : ℝ) ^ 2 *
            (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- the mixture
  have hcR := classCoefficient_pos R
  have hcR' := classCoefficient_pos (R - 1)
  have hmix := classMixture_sub_right_le (X₁ := R / 2 + classKernelRankMean R)
    (X₂ := Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1)) hcR hcR'
  have hξ := one_div_classScale_le (n := 2 * R + 1) (R := R) (by omega) (by omega)
  have hξ' := one_div_classScale_le (n := 2 * R + 1) (R := R - 1) (by omega) (by omega)
  have hr : classCoefficient R / classCoefficient (R - 1) ≤ 8 * q := by
    refine (hratio R hRC).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hξ (by norm_num)
  have hd : |(R / 2 + classKernelRankMean R) -
      (Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1))| ≤ M + Real.logb 2 3 := by
    have := hstep R hRM
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have hmix' : classCoefficient R / classCoefficient (R - 1) *
      |(R / 2 + classKernelRankMean R) - (Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1))| ≤
      8 * (M + Real.logb 2 3) * q := by
    calc _ ≤ (8 * q) * (M + Real.logb 2 3) :=
          mul_le_mul hr hd (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- the expansion at rank `R - 1`
  obtain ⟨h2a, h2b⟩ := abs_le.mp (hE (R - 1) hRE)
  rw [hcast] at h2a h2b
  have hKE' : KE / weightedScale 1 (R - 1) ≤ KE * q := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hξ' hKE.le
  -- `η = (24n)^{1/4}` against `L_{R-1}`
  rw [sqrt_div_six, quarter_three_halves]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (24 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hη]
  have hη1 : 1 ≤ η := by
    rw [hη]
    exact (one_le_rpow_quarter (by omega)).trans (rpow_quarter_le_eta24 _)
  have hηq : 1 / η ≤ q := by
    rw [hη]
    exact one_div_eta24_le (by omega)
  have hη4 : η ^ 4 - weightedScale 1 (R - 1) ^ 4 = 72 := by
    rw [hη, eta24_pow_four, classScale_pow_four, hcast, hn]
    ring
  have hsq := sq_sub_sq_le_of_pow_four (by linarith) (weightedScale_nonneg 1 (R - 1)) hη4
  have hlin := sub_le_of_pow_four (by linarith) (weightedScale_nonneg 1 (R - 1)) hη4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 72)] at hsq hlin
  have hη2 : 72 / η ^ 2 ≤ 72 * q := by
    have : 72 / η ^ 2 ≤ 72 / η :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
    refine this.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hηq (by norm_num)
  have hη3 : 72 / η ^ 3 ≤ 72 * q := by
    have : 72 / η ^ 3 ≤ 72 / η :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (by nlinarith [one_le_pow₀ hη1 (n := 2)])
    refine this.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hηq (by norm_num)
  obtain ⟨h3a, h3b⟩ := abs_le.mp (hsq.trans hη2)
  obtain ⟨h4a, h4b⟩ := abs_le.mp (hlin.trans hη3)
  -- assemble
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = classInvariantSum (2 * R + 1)
      (orderInvariant fun M ↦ Real.logb 2 M) / subgroupClassCount (2 * R + 1) := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (classCoefficient R * (R / 2 + classKernelRankMean R) +
      classCoefficient (R - 1) * (Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1))) /
        (classCoefficient R + classCoefficient (R - 1)) := ⟨_, rfl⟩
  rw [← hm] at h1 hmix
  obtain ⟨h5a, h5b⟩ := abs_le.mp (h1.trans hexp)
  obtain ⟨h6a, h6b⟩ := abs_le.mp (hmix.trans hmix')
  rw [abs_le]
  constructor <;> linarith

/-! ### The class variance of `log₂ |G|` -/

/-- If the class form of T1 holds, the class variance of `log₂ |G|` at degree `n = 2R` is
`(7/8)√(n/6) + O(n^{1/4})`. -/
theorem classOrderLogVariance_even_of_classT1 (hT : ClassT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      |classInvariantSum (2 * R) (orderInvariant fun M ↦ (Real.logb 2 M -
            classInvariantSum (2 * R) (orderInvariant fun M ↦ Real.logb 2 M) /
              subgroupClassCount (2 * R)) ^ 2) / subgroupClassCount (2 * R) -
          7 / 8 * Real.sqrt (((2 * R : ℕ) : ℝ) / 6)| ≤ C * ((2 * R : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨c, K, hc, hK, N0, htr⟩ := even_classInvariantMean_transfer_of_classT1 hT
  obtain ⟨KV, hKV, NV, hNV, hV⟩ := classKernelRankVariance_error
  obtain ⟨CD, hCD⟩ := dimensionVariance_le
  obtain ⟨N1, hN1⟩ := eventually_pow_mul_exp_le (by positivity : 0 < c / 2) 2
  obtain ⟨N4, hN4⟩ := eventually_pow_mul_exp_le (by positivity : 0 < c / 2) 4
  have hCD0 : 0 ≤ CD := (dimensionVariance_nonneg 0).trans (hCD 0)
  refine ⟨4 * K + K ^ 2 + CD + 3 * KV + 1, by positivity,
    max N0 (max NV (max N1 (max N4 1))), fun R hR ↦ ?_⟩
  have hn2 : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
  have hexp : -(c / 2) * ((2 * R : ℕ) : ℝ) = -c * R := by rw [hn2]; ring
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((2 * R : ℕ) : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hq1 : q ≤ 1 := by rw [hq]; exact rpow_neg_quarter_le_one (by omega)
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact one_le_rpow_quarter (by omega)
  rw [← hQ]
  -- the model mean
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = R / 2 + classKernelRankMean R := ⟨_, rfl⟩
  have hbd := orderInvariant_bound (fun M ↦ Real.logb 2 (M : ℝ)) (((2 * R : ℕ) : ℝ) ^ 2)
    (fun M hM1 hM2 ↦ abs_logb_le_sq hM1 hM2) (le_refl (2 * R).factorial)
  have hmB : |m| ≤ ((2 * R : ℕ) : ℝ) ^ 2 := by
    rw [hm, ← evenClassModelMean_logb]
    exact evenClassInvariantModelMean_abs_le R _ _ hbd
  -- the first moment
  have h1 := htr R (by omega) (isGroupInvariant_orderInvariant fun M ↦ Real.logb 2 (M : ℝ)) _ hbd
  rw [evenClassModelMean_logb, ← hm] at h1
  have he1 : K * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) ≤ K * q := by
    have := hN1 (2 * R) (by omega)
    rw [hexp, ← hq] at this
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hK.le
  -- the second moment about `m`
  have hbd2 := orderInvariant_bound (fun M ↦ (Real.logb 2 (M : ℝ) - m) ^ 2)
    (4 * ((2 * R : ℕ) : ℝ) ^ 4) (fun M hM1 hM2 ↦ abs_logb_sub_sq_le hmB hM1 hM2)
    (le_refl (2 * R).factorial)
  have h2 := htr R (by omega)
    (isGroupInvariant_orderInvariant fun M ↦ (Real.logb 2 (M : ℝ) - m) ^ 2) _ hbd2
  rw [evenClassModelMean_logb_sq, ← hm, sub_self, zero_pow two_ne_zero, zero_add] at h2
  have he2 : K * (4 * ((2 * R : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (-c * R) ≤ 4 * K * q := by
    have := hN4 (2 * R) (by omega)
    rw [hexp, ← hq] at this
    calc K * (4 * ((2 * R : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (-c * R) =
          4 * K * (((2 * R : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (-c * R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- the variance from the second moment
  rw [classInvariantSum_variance (2 * R) (fun M ↦ Real.logb 2 (M : ℝ)) m]
  obtain ⟨A1, hA1⟩ : ∃ A : ℝ, A = classInvariantSum (2 * R)
      (orderInvariant fun M ↦ Real.logb 2 M) / subgroupClassCount (2 * R) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℝ, A = classInvariantSum (2 * R)
      (orderInvariant fun M ↦ (Real.logb 2 M - m) ^ 2) / subgroupClassCount (2 * R) := ⟨_, rfl⟩
  rw [← hA1] at h1 ⊢
  rw [← hA2] at h2 ⊢
  have hd : (A1 - m) ^ 2 ≤ K ^ 2 := by
    apply sq_le_sq_of_abs_le
    have : K * q ≤ K := mul_le_of_le_one_right hK.le hq1
    linarith
  -- the expansion
  rw [sqrt_div_six, ← even_classScale]
  obtain ⟨h3a, h3b⟩ := abs_le.mp (hV R (by omega))
  have hξ : weightedScale 1 R ≤ 3 * Q := by rw [hQ]; exact classScale_le_rpow le_rfl
  have hKVξ : KV * weightedScale 1 R ≤ 3 * KV * Q := by
    calc KV * weightedScale 1 R ≤ KV * (3 * Q) := mul_le_mul_of_nonneg_left hξ hKV.le
      _ = _ := by ring
  have hD0 := dimensionVariance_nonneg R
  have hD1 := hCD R
  obtain ⟨h4a, h4b⟩ := abs_le.mp (h2.trans he2)
  have hd0 : 0 ≤ (A1 - m) ^ 2 := sq_nonneg _
  have hKq : 4 * K * q ≤ 4 * K * Q := mul_le_mul_of_nonneg_left (hq1.trans hQ1) (by positivity)
  have hK2 : K ^ 2 ≤ K ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg K) hQ1
  have hCDQ : CD ≤ CD * Q := le_mul_of_one_le_right hCD0 hQ1
  have hQ0 : 0 ≤ Q := by linarith
  rw [abs_le]
  constructor <;> linarith

/-- If the class form of T1 holds, the class variance of `log₂ |G|` at degree `n = 2R + 1` is
`(7/8)√(n/6) + O(n^{1/4})`. -/
theorem classOrderLogVariance_odd_of_classT1 (hT : ClassT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      |classInvariantSum (2 * R + 1) (orderInvariant fun M ↦ (Real.logb 2 M -
            classInvariantSum (2 * R + 1) (orderInvariant fun M ↦ Real.logb 2 M) /
              subgroupClassCount (2 * R + 1)) ^ 2) / subgroupClassCount (2 * R + 1) -
          7 / 8 * Real.sqrt (((2 * R + 1 : ℕ) : ℝ) / 6)| ≤
        C * ((2 * R + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨c, K, hc, hK, N0, htr⟩ := odd_classOrderMean_transfer_of_classT1 hT
  obtain ⟨KV, hKV, NV, hNV, hV⟩ := classKernelRankVariance_error
  obtain ⟨CD, hCD⟩ := dimensionVariance_le
  obtain ⟨M, hM, NM, hstep⟩ := classKernelRankMean_step_bound
  obtain ⟨N1, hN1⟩ := eventually_pow_mul_exp_le (by positivity : 0 < c / 2) 2
  obtain ⟨N4, hN4⟩ := eventually_pow_mul_exp_le (by positivity : 0 < c / 2) 4
  have hCD0 : 0 ≤ CD := (dimensionVariance_nonneg 0).trans (hCD 0)
  have hlog3 : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = M + Real.logb 2 3 := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := by rw [hM₀]; positivity
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = K * (2 : ℝ) ^ (c / 2) := ⟨_, rfl⟩
  have hK'0 : 0 < K' := by rw [hK']; positivity
  refine ⟨4 * K' + K' ^ 2 + 2 * M₀ ^ 2 + 2 * CD + 6 * KV + 9, by positivity,
    max N0 (max (NV + 2) (max NM (max N1 (max N4 2)))), fun R hR ↦ ?_⟩
  have hR2 : 2 ≤ R := by omega
  have hn : ((2 * R + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by push_cast; ring
  have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hsplit : (2 : ℝ) ^ (-c * R) =
      (2 : ℝ) ^ (c / 2) * (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add (by norm_num), hn]
    congr 1
    ring
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((2 * R + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((2 * R + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hq1 : q ≤ 1 := by rw [hq]; exact rpow_neg_quarter_le_one (by omega)
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact one_le_rpow_quarter (by omega)
  rw [← hQ]
  have hcR := classCoefficient_pos R
  have hcR' := classCoefficient_pos (R - 1)
  -- the model mean
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (classCoefficient R * (R / 2 + classKernelRankMean R) +
      classCoefficient (R - 1) * (Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1))) /
        (classCoefficient R + classCoefficient (R - 1)) := ⟨_, rfl⟩
  have hmB : |m| ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hm, ← oddClassModelMean_logb R (by omega)]
    exact oddClassOrderModelMean_abs_le R (by omega) _ _ (fun M h1 h2 ↦ abs_logb_le_sq h1 h2)
  have hd12 : |(R / 2 + classKernelRankMean R) -
      (Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1))| ≤ M₀ := by
    have := hstep R (by omega)
    rw [hM₀]
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have hm1 : |(R / 2 + classKernelRankMean R) - m| ≤ M₀ := by
    rw [abs_sub_comm, hm]
    exact (classMixture_sub_left_le hcR hcR').trans hd12
  have hm2 : |(Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1)) - m| ≤ M₀ := by
    rw [abs_sub_comm, hm]
    exact (classMixture_sub_right_le_one hcR hcR').trans hd12
  have hm1' := sq_le_sq_of_abs_le hm1
  have hm2' := sq_le_sq_of_abs_le hm2
  -- the first moment
  have h1 := htr R (by omega) (fun M ↦ Real.logb 2 (M : ℝ)) (((2 * R + 1 : ℕ) : ℝ) ^ 2)
    (fun M hM1 hM2 ↦ abs_logb_le_sq hM1 hM2)
  rw [oddClassModelMean_logb R (by omega), ← hm] at h1
  have he1 : K * ((2 * R + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) ≤ K' * q := by
    have := hN1 (2 * R + 1) (by omega)
    rw [← hq] at this
    rw [hsplit, hK']
    calc K * ((2 * R + 1 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ (c / 2) * (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ))) =
          K * (2 : ℝ) ^ (c / 2) * (((2 * R + 1 : ℕ) : ℝ) ^ 2 *
            (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- the second moment about `m`
  have h2 := htr R (by omega) (fun M ↦ (Real.logb 2 (M : ℝ) - m) ^ 2)
    (4 * ((2 * R + 1 : ℕ) : ℝ) ^ 4) (fun M hM1 hM2 ↦ abs_logb_sub_sq_le hmB hM1 hM2)
  rw [oddClassModelMean_logb_sq R (by omega)] at h2
  have he2 : K * (4 * ((2 * R + 1 : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (-c * R) ≤ 4 * K' * q := by
    have := hN4 (2 * R + 1) (by omega)
    rw [← hq] at this
    rw [hsplit, hK']
    calc K * (4 * ((2 * R + 1 : ℕ) : ℝ) ^ 4) *
          ((2 : ℝ) ^ (c / 2) * (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ))) =
          4 * (K * (2 : ℝ) ^ (c / 2)) * (((2 * R + 1 : ℕ) : ℝ) ^ 4 *
            (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- the model second moment against `7η²/96`
  rw [sqrt_div_six]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (24 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hη]
  have hη1 : 1 ≤ η := by
    rw [hη]
    exact (one_le_rpow_quarter (by omega)).trans (rpow_quarter_le_eta24 _)
  have hη4 : η ^ 4 - weightedScale 1 R ^ 4 = 24 := by
    rw [hη, eta24_pow_four, classScale_pow_four, hn]
    ring
  have hη4' : η ^ 4 - weightedScale 1 (R - 1) ^ 4 = 72 := by
    rw [hη, eta24_pow_four, classScale_pow_four, hcast, hn]
    ring
  have hsq := sq_sub_sq_le_of_pow_four (by linarith) (weightedScale_nonneg 1 R) hη4
  have hsq' := sq_sub_sq_le_of_pow_four (by linarith) (weightedScale_nonneg 1 (R - 1)) hη4'
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 24)] at hsq
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 72)] at hsq'
  have hη2 : 1 ≤ η ^ 2 := one_le_pow₀ hη1
  obtain ⟨h5a, h5b⟩ := abs_le.mp (hsq.trans (div_le_self (by norm_num) hη2))
  obtain ⟨h6a, h6b⟩ := abs_le.mp (hsq'.trans (div_le_self (by norm_num) hη2))
  obtain ⟨h7a, h7b⟩ := abs_le.mp (hV R (by omega))
  obtain ⟨h8a, h8b⟩ := abs_le.mp (hV (R - 1) (by omega))
  have hξ : weightedScale 1 R ≤ 3 * Q := by rw [hQ]; exact classScale_le_rpow (by omega)
  have hξ' : weightedScale 1 (R - 1) ≤ 3 * Q := by rw [hQ]; exact classScale_le_rpow (by omega)
  have hKVξ : KV * weightedScale 1 R ≤ 3 * KV * Q := by
    calc KV * weightedScale 1 R ≤ KV * (3 * Q) := mul_le_mul_of_nonneg_left hξ hKV.le
      _ = _ := by ring
  have hKVξ' : KV * weightedScale 1 (R - 1) ≤ 3 * KV * Q := by
    calc KV * weightedScale 1 (R - 1) ≤ KV * (3 * Q) := mul_le_mul_of_nonneg_left hξ' hKV.le
      _ = _ := by ring
  have hD0 := dimensionVariance_nonneg R
  have hD1 := hCD R
  have hX1 : |((R / 2 + classKernelRankMean R - m) ^ 2 + classKernelRankVariance R +
      dimensionVariance R) - 7 / 8 * (η ^ 2 / 12)| ≤ M₀ ^ 2 + 3 * KV * Q + 2 + CD := by
    have := sq_nonneg (R / 2 + classKernelRankMean R - m)
    rw [abs_le]
    constructor <;> linarith
  have hX2 : |((Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1) - m) ^ 2 +
      classKernelRankVariance (R - 1) + dimensionVariance R) - 7 / 8 * (η ^ 2 / 12)| ≤
      M₀ ^ 2 + 3 * KV * Q + 6 + CD := by
    have := sq_nonneg (Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1) - m)
    rw [abs_le]
    constructor <;> linarith
  have hmix := classMixture_sub_le (Y := 7 / 8 * (η ^ 2 / 12)) hcR hcR'
    (X₁ := (R / 2 + classKernelRankMean R - m) ^ 2 + classKernelRankVariance R +
      dimensionVariance R)
    (X₂ := (Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1) - m) ^ 2 +
      classKernelRankVariance (R - 1) + dimensionVariance R)
  -- the variance from the second moment
  rw [classInvariantSum_variance (2 * R + 1) (fun M ↦ Real.logb 2 (M : ℝ)) m]
  obtain ⟨A1, hA1⟩ : ∃ A : ℝ, A = classInvariantSum (2 * R + 1)
      (orderInvariant fun M ↦ Real.logb 2 M) / subgroupClassCount (2 * R + 1) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℝ, A = classInvariantSum (2 * R + 1)
      (orderInvariant fun M ↦ (Real.logb 2 M - m) ^ 2) / subgroupClassCount (2 * R + 1) :=
    ⟨_, rfl⟩
  rw [← hA1] at h1 ⊢
  rw [← hA2] at h2 ⊢
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (classCoefficient R *
      ((R / 2 + classKernelRankMean R - m) ^ 2 + classKernelRankVariance R +
        dimensionVariance R) +
      classCoefficient (R - 1) * ((Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1) - m) ^ 2 +
        classKernelRankVariance (R - 1) + dimensionVariance R)) /
      (classCoefficient R + classCoefficient (R - 1)) := ⟨_, rfl⟩
  rw [← hS] at h2 hmix
  have hd : (A1 - m) ^ 2 ≤ K' ^ 2 := by
    apply sq_le_sq_of_abs_le
    have : K' * q ≤ K' := mul_le_of_le_one_right hK'0.le hq1
    linarith
  obtain ⟨h9a, h9b⟩ := abs_le.mp (h2.trans he2)
  obtain ⟨h10a, h10b⟩ := abs_le.mp (hmix.trans (add_le_add hX1 hX2))
  have hd0 : 0 ≤ (A1 - m) ^ 2 := sq_nonneg _
  have hKq : 4 * K' * q ≤ 4 * K' * Q := mul_le_mul_of_nonneg_left (hq1.trans hQ1) (by positivity)
  have hK2 : K' ^ 2 ≤ K' ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg K') hQ1
  have hCDQ : CD ≤ CD * Q := le_mul_of_one_le_right hCD0 hQ1
  have hM₀Q : M₀ ^ 2 ≤ M₀ ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg M₀) hQ1
  have hQ0 : 0 ≤ Q := by linarith
  rw [abs_le]
  constructor <;> linarith

/-- If the class form of T1 holds, the class variance of `log₂ |G|` over the conjugacy classes of
subgroups `G` of `S_n` is `(7/8)√(n/6) + O(n^{1/4})`. -/
theorem classOrderLogVariance_of_classT1 (hT : ClassT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |classInvariantSum n (orderInvariant fun M ↦ (Real.logb 2 M -
            classInvariantSum n (orderInvariant fun M ↦ Real.logb 2 M) /
              subgroupClassCount n) ^ 2) / subgroupClassCount n -
          7 / 8 * Real.sqrt ((n : ℝ) / 6)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨Ce, hCe, Ne, he⟩ := classOrderLogVariance_even_of_classT1 hT
  obtain ⟨Co, hCo, No, ho⟩ := classOrderLogVariance_odd_of_classT1 hT
  refine ⟨max Ce Co, lt_max_of_lt_left hCe, 2 * Ne + 2 * No + 1, fun n hn ↦ ?_⟩
  have hQ : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  obtain ⟨R, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact (he R (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)
  · exact (ho R (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ)

/-! ### The class mean of `log₂ |Z(G)|` at even degree -/

theorem classInvariantSum_logb_center (n : ℕ) :
    classInvariantSum n (fun G _ ↦ Real.logb 2 (Nat.card (Subgroup.center G))) =
      classInvariantSum n (orderInvariant fun M ↦ Real.logb 2 M) -
        classInvariantSum n binaryQuotientRankReal + classInvariantSum n centerDefect := by
  classical
  haveI := finite_subgroup_perm (X := Fin n)
  letI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  unfold classInvariantSum
  simp only [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  unfold orderInvariant binaryQuotientRankReal centerDefect
  ring

/-- If the class form of T1 holds, then for even `n` the mean of `log₂ |Z(G)|` over the conjugacy
classes of subgroups `G` of `S_n` is `n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 - 35/24 + O(n^{-1/4})`. -/
theorem classCenterLogMean_even_of_classT1 (hT : ClassT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |classInvariantSum n (fun G _ ↦ Real.logb 2 (Nat.card (Subgroup.center G))) /
            subgroupClassCount n -
          ((n : ℝ) / 8 + 5 / 4 * Real.sqrt ((n : ℝ) / 6) -
            (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) / 4 - 35 / 24)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨CG, hCG, NG, hG⟩ := classOrderLogMean_even_of_classT1 hT
  obtain ⟨cd, Kd, hcd, hKd, Nd, hd⟩ := classBinaryQuotientRankMean_even_of_classT1 hT
  obtain ⟨c₃, K₃, hc₃, hK₃, N₃, h3⟩ := even_classInvariantMean_atypical_of_classT1 hT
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
  rw [classInvariantSum_logb_center, add_div, sub_div, abs_le]
  constructor <;> linarith

end SymmetricSubgroupAsymptotics
