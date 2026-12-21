module

public import SymmetricSubgroupAsymptotics.GroupTheory.OrderModelMoments

@[expose] public section

/-!
# The mean and the variance of `log₂ |H|`

Let `H` be a uniform random subgroup of `S_n`. If T1 holds, then
- `E[log₂ |H|] = 3n/8 + √(n/12) - (48n)^{1/4}/8 + γ_n + O(n^{-1/4})`, where `γ_n = -2/3` for
  even `n` and `γ_n = log₂ 3 - 31/24` for odd `n` (`orderLogMean_even_of_T1`,
  `orderLogMean_odd_of_T1`);
- `Var(log₂ |H|) = √(n/12) + O(n^{1/4})` (`orderLogVariance_of_T1`).

The proofs transfer the mean and the second moment to the model
(`GroupTheory/OrderTransfer.lean`) and evaluate them there (`GroupTheory/OrderModelMoments.lean`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Filter

namespace SymmetricSubgroupAsymptotics

/-! ### Real-analysis lemmas -/

theorem abs_logb_le_sq {n M : ℕ} (h1 : 1 ≤ M) (h2 : M ≤ n.factorial) :
    |Real.logb 2 (M : ℝ)| ≤ (n : ℝ) ^ 2 := by
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast h1
  have h0 : 0 ≤ Real.logb 2 (M : ℝ) := Real.logb_nonneg (by norm_num) hM
  rw [abs_of_nonneg h0]
  have hle : M ≤ 2 ^ (n * n) := by
    calc M ≤ n.factorial := h2
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  have hle' : (M : ℝ) ≤ (2 : ℝ) ^ (n * n) := by exact_mod_cast hle
  calc Real.logb 2 (M : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (n * n)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hle'
    _ = (n : ℝ) ^ 2 := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        push_cast
        ring

theorem rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `n^{1/4} ≤ ξ_R` when `n ≤ 96R`. -/
theorem rpow_quarter_le_saddleScale {n R : ℕ} (h : n ≤ 96 * R) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ saddleScale R := by
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  apply (pow_le_pow_iff_left₀ hn (saddleScale_nonneg R) (show 4 ≠ 0 by decide)).mp
  rw [rpow_quarter_pow_four (Nat.cast_nonneg n), saddleScale_pow_four]
  exact_mod_cast h

theorem one_div_saddleScale_le {n R : ℕ} (hn : 0 < n) (h : n ≤ 96 * R) :
    1 / saddleScale R ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
  exact one_div_le_one_div_of_le hn0 (rpow_quarter_le_saddleScale h)

theorem saddleScale_le_rpow {n R : ℕ} (h : 2 * R ≤ n) :
    saddleScale R ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn : (0 : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  apply (pow_le_pow_iff_left₀ (saddleScale_nonneg R) hn (show 4 ≠ 0 by decide)).mp
  rw [mul_pow, rpow_quarter_pow_four (Nat.cast_nonneg n), saddleScale_pow_four]
  have : (2 * R : ℝ) ≤ n := by exact_mod_cast h
  nlinarith

theorem one_le_rpow_quarter {n : ℕ} (hn : 0 < n) : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- `√(n/12) = η²/24` with `η = (48n)^{1/4}`. -/
theorem sqrt_div_twelve (n : ℕ) :
    Real.sqrt ((n : ℝ) / 12) = ((48 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 / 24 := by
  have h4 := rpow_quarter_pow_four (by positivity : (0 : ℝ) ≤ 48 * n)
  have hsq : (((48 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 / 24) ^ 2 = (n : ℝ) / 12 := by
    have : (((48 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 / 24) ^ 2 =
        ((48 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 / 576 := by ring
    rw [this, h4]
    ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

theorem sq_sub_sq_le_of_pow_four {x y D : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x ^ 4 - y ^ 4 = D) : |x ^ 2 - y ^ 2| ≤ |D| / x ^ 2 := by
  have hs : 0 < x ^ 2 + y ^ 2 := by positivity
  have h2 : (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) = D := by rw [← h]; ring
  have h3 : |x ^ 2 - y ^ 2| * (x ^ 2 + y ^ 2) = |D| := by
    rw [← h2, abs_mul, abs_of_pos hs]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg (x ^ 2 - y ^ 2), sq_nonneg y,
    mul_nonneg (abs_nonneg (x ^ 2 - y ^ 2)) (sq_nonneg y)]

theorem sub_le_of_pow_four {x y D : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ^ 4 - y ^ 4 = D) :
    |x - y| ≤ |D| / x ^ 3 := by
  have h1 := sq_sub_sq_le_of_pow_four hx hy h
  have hs : 0 < x + y := by positivity
  have h2 : |x - y| * (x + y) = |x ^ 2 - y ^ 2| := by
    rw [← abs_of_pos hs, ← abs_mul]
    congr 1
    ring
  rw [le_div_iff₀ (by positivity)]
  have h3 : |x - y| * x ^ 3 ≤ |x - y| * (x + y) * x ^ 2 := by
    have : x ^ 3 ≤ (x + y) * x ^ 2 := by nlinarith [mul_nonneg hy (sq_nonneg x)]
    calc |x - y| * x ^ 3 ≤ |x - y| * ((x + y) * x ^ 2) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  rw [h2] at h3
  have h4 : |x ^ 2 - y ^ 2| * x ^ 2 ≤ |D| := by
    rwa [le_div_iff₀ (by positivity)] at h1
  linarith

theorem eventually_pow_mul_exp_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ k * (2 : ℝ) ^ (-c * (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_exponential_le_inv_rpow hc ((k : ℝ) + 1 / 4))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := hN n (by omega)
  have hpow : (n : ℝ) ^ ((k : ℝ) + 1 / 4) = (n : ℝ) ^ k * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_add hn0, Real.rpow_natCast]
  rw [hpow] at h
  rw [Real.rpow_neg hn0.le]
  have hk : (n : ℝ) ^ k ≠ 0 := by positivity
  calc (n : ℝ) ^ k * (2 : ℝ) ^ (-c * (n : ℝ)) ≤
        (n : ℝ) ^ k * (1 / ((n : ℝ) ^ k * (n : ℝ) ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
        rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

/-- The variance of a function on a finite nonempty type, from its second moment about `a`. -/
theorem finsum_variance_eq {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) (a : ℝ) :
    (∑ᶠ x, (f x - (∑ᶠ y, f y) / Nat.card α) ^ 2) / Nat.card α =
      (∑ᶠ x, (f x - a) ^ 2) / Nat.card α - ((∑ᶠ y, f y) / Nat.card α - a) ^ 2 := by
  haveI : Fintype α := Fintype.ofFinite α
  have hs : (0 : ℝ) < Nat.card α := by exact_mod_cast Nat.card_pos
  have hsum : ∀ m : ℝ, ∑ x, (f x - m) ^ 2 =
      ∑ x, (f x - a) ^ 2 + (-2 * (m - a)) * ∑ x, f x + (Nat.card α : ℝ) * (m ^ 2 - a ^ 2) := by
    intro m
    have key : ∀ x, (f x - m) ^ 2 = (f x - a) ^ 2 + (-2 * (m - a)) * f x + (m ^ 2 - a ^ 2) := by
      intro x
      ring
    rw [Finset.sum_congr rfl (fun x _ ↦ key x), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
  simp only [finsum_eq_sum_of_fintype]
  rw [hsum ((∑ y, f y) / Nat.card α)]
  field_simp
  ring

/-! ### The mean at even degree -/

/-- If T1 holds, then for even `n` the mean of `log₂ |H|` over the subgroups `H` of `S_n` is
`3n/8 + √(n/12) - (48n)^{1/4}/8 - 2/3 + O(n^{-1/4})`. -/
theorem orderLogMean_even_of_T1 (hT1 : T1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card H)) / subgroupCount n -
          (3 * (n : ℝ) / 8 + Real.sqrt ((n : ℝ) / 12) - (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 8 -
            2 / 3)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨c, K, hc, hK, N0, htr⟩ := even_orderMean_transfer_of_T1 hT1
  obtain ⟨KE, hKE, NE, hNE, hE⟩ := kernelRankMean_error
  obtain ⟨N1, hN1⟩ := eventually_pow_mul_exp_le (by positivity : 0 < c / 2) 2
  refine ⟨K + KE, by positivity, max (2 * N0) (max (2 * NE) (max N1 2)), fun n hn hev ↦ ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R, n = 2 * R := by
    obtain ⟨R, hR⟩ := hev
    exact ⟨R, by omega⟩
  have hR0 : N0 ≤ R := by omega
  have hRE : NE ≤ R := by omega
  have hn2 : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
  -- the transfer
  have h1 := htr R hR0 (fun M ↦ Real.logb 2 (M : ℝ)) (((2 * R : ℕ) : ℝ) ^ 2)
    (fun M hM1 hM2 ↦ abs_logb_le_sq hM1 hM2)
  rw [evenOrderModelMean_logb] at h1
  beta_reduce at h1
  have hexp : K * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) ≤
      K * ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have := hN1 (2 * R) (by omega)
    rw [show -(c / 2) * ((2 * R : ℕ) : ℝ) = -c * R by rw [hn2]; ring] at this
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hK.le
  -- the saddle expansion
  have h2 := hE R hRE
  have hξ := one_div_saddleScale_le (n := 2 * R) (R := R) (by omega) (by omega)
  have hscale : (48 * ((2 * R : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = saddleScale R := by
    unfold saddleScale
    congr 1
    push_cast
    ring
  have hsqrt : Real.sqrt (((2 * R : ℕ) : ℝ) / 12) = saddleScale R ^ 2 / 24 := by
    rw [sqrt_div_twelve, hscale]
  have hK2 : KE / saddleScale R ≤ KE * ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hξ hKE.le
  rw [hsqrt, hscale]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))),
      Real.logb 2 (Nat.card H)) / subgroupCount (2 * R) := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  have htri := abs_sub_le A (R / 2 + kernelRankMean R)
    (3 * ((2 * R : ℕ) : ℝ) / 8 + saddleScale R ^ 2 / 24 - saddleScale R / 8 - 2 / 3)
  have heq : (R / 2 + kernelRankMean R) -
      (3 * ((2 * R : ℕ) : ℝ) / 8 + saddleScale R ^ 2 / 24 - saddleScale R / 8 - 2 / 3) =
      kernelRankMean R - ((R : ℝ) / 4 + saddleScale R ^ 2 / 24 - saddleScale R / 8 - 2 / 3) := by
    rw [hn2]
    ring
  rw [heq] at htri
  have hpos : 0 ≤ ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  nlinarith

/-! ### The mean at odd degree -/

theorem rpow_quarter_le_eta (n : ℕ) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ (48 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
  Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (by norm_num)

theorem one_div_eta_le {n : ℕ} (hn : 0 < n) :
    1 / (48 * (n : ℝ)) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
  exact one_div_le_one_div_of_le hn0 (rpow_quarter_le_eta n)

theorem eta_pow_four (n : ℕ) : ((48 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = 48 * n :=
  rpow_quarter_pow_four (by positivity)

/-- `ξ_R^4 - ξ_{R-1}^4 = 96`. -/
theorem saddleScale_pow_four_sub {R : ℕ} (hR : 0 < R) :
    saddleScale R ^ 4 - saddleScale (R - 1) ^ 4 = 96 := by
  rw [saddleScale_pow_four, saddleScale_pow_four, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The mean of `d8 + e8` changes by `O(1)` from rank `R - 1` to rank `R`. -/
theorem kernelRankMean_step_bound :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      |kernelRankMean R - kernelRankMean (R - 1)| ≤ M := by
  obtain ⟨KE, hKE, NE, hNE, hE⟩ := kernelRankMean_error
  refine ⟨2 * KE + 17, by positivity, NE + 2, fun R hR ↦ ?_⟩
  have hξ1 := one_le_saddleScale R (by omega)
  have hξ1' := one_le_saddleScale (R - 1) (by omega)
  obtain ⟨h1a, h1b⟩ := abs_le.mp (hE R (by omega))
  obtain ⟨h2a, h2b⟩ := abs_le.mp (hE (R - 1) (by omega))
  have hd := saddleScale_pow_four_sub (R := R) (by omega)
  have hsq := sq_sub_sq_le_of_pow_four (by linarith) (saddleScale_nonneg (R - 1)) hd
  have hlin := sub_le_of_pow_four (by linarith) (saddleScale_nonneg (R - 1)) hd
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 96)] at hsq hlin
  have h96a : 96 / saddleScale R ^ 2 ≤ 96 := div_le_self (by norm_num) (one_le_pow₀ hξ1)
  have h96b : 96 / saddleScale R ^ 3 ≤ 96 := div_le_self (by norm_num) (one_le_pow₀ hξ1)
  obtain ⟨h3a, h3b⟩ := abs_le.mp (hsq.trans h96a)
  obtain ⟨h4a, h4b⟩ := abs_le.mp (hlin.trans h96b)
  have hK1 : KE / saddleScale R ≤ KE := div_le_self hKE.le hξ1
  have hK2 : KE / saddleScale (R - 1) ≤ KE := div_le_self hKE.le hξ1'
  have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcast] at h2a h2b
  rw [abs_le]
  constructor <;> linarith

/-- `c_R / c_{R-1} ≤ 4 / ξ_R` for large `R`. -/
theorem coefficient_ratio_le :
    ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      (criticalCoefficient R : ℝ) / criticalCoefficient (R - 1) ≤ 4 / saddleScale R := by
  obtain ⟨K, hK, N0, hN0, h⟩ := criticalCoefficient_ratio_pow_error
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * K)
  refine ⟨max N0 (max 683 M), fun R hR ↦ ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hρ := half_scale_le_saddleRadius R (by omega)
  have hξ := saddleScale_pos R (by omega)
  have hρ0 : 0 < saddleRadius R := by linarith
  have h1 := h R (by omega) 1 (by norm_num)
  simp only [pow_one] at h1
  have hKR : K / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR0]
    have : (M : ℝ) ≤ R := by exact_mod_cast (show M ≤ R by omega)
    linarith
  have hKρ : K * saddleRadius R / R ≤ saddleRadius R / 2 := by
    have := mul_le_mul_of_nonneg_left hKR hρ0.le
    calc K * saddleRadius R / R = saddleRadius R * (K / R) := by ring
      _ ≤ saddleRadius R * (1 / 2) := this
      _ = _ := by ring
  have hlow : saddleScale R / 4 ≤ (criticalCoefficient (R - 1) : ℝ) / criticalCoefficient R := by
    have h1a := (abs_le.mp h1).1
    linarith
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hc' : (0 : ℝ) < criticalCoefficient (R - 1) := by
    exact_mod_cast criticalCoefficient_pos (R - 1)
  rw [div_le_div_iff₀ hc' hξ]
  rw [le_div_iff₀ hc] at hlow
  linarith

/-- The mean of a mixture of two values is close to the second one when the first weight is
small. -/
theorem mixture_sub_right_le {c c' X₁ X₂ : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    |(c * X₁ + c' * X₂ / 6) / (c + c' / 6) - X₂| ≤ 6 * (c / c') * |X₁ - X₂| := by
  have hden : 0 < c + c' / 6 := by positivity
  have hid : (c * X₁ + c' * X₂ / 6) / (c + c' / 6) - X₂ = c * (X₁ - X₂) / (c + c' / 6) := by
    field_simp
    ring
  rw [hid, abs_div, abs_mul, abs_of_pos hc, abs_of_pos hden, div_le_iff₀ hden]
  have e : 6 * (c / c') * |X₁ - X₂| * (c + c' / 6) =
      6 * (c / c') * |X₁ - X₂| * c + c * |X₁ - X₂| := by
    field_simp
  have : 0 ≤ 6 * (c / c') * |X₁ - X₂| * c := by positivity
  linarith

theorem mixture_sub_left_le {c c' X₁ X₂ : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    |(c * X₁ + c' * X₂ / 6) / (c + c' / 6) - X₁| ≤ |X₁ - X₂| := by
  have hden : 0 < c + c' / 6 := by positivity
  have hid : (c * X₁ + c' * X₂ / 6) / (c + c' / 6) - X₁ =
      -((c' / 6) / (c + c' / 6) * (X₁ - X₂)) := by
    field_simp
    ring
  have hw : (c' / 6) / (c + c' / 6) ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  rw [hid, abs_neg, abs_mul, abs_of_pos (by positivity)]
  calc (c' / 6) / (c + c' / 6) * |X₁ - X₂| ≤ 1 * |X₁ - X₂| :=
        mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = _ := one_mul _

theorem mixture_sub_right_le_one {c c' X₁ X₂ : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    |(c * X₁ + c' * X₂ / 6) / (c + c' / 6) - X₂| ≤ |X₁ - X₂| := by
  have hden : 0 < c + c' / 6 := by positivity
  have hid : (c * X₁ + c' * X₂ / 6) / (c + c' / 6) - X₂ = c / (c + c' / 6) * (X₁ - X₂) := by
    field_simp
    ring
  have hw : c / (c + c' / 6) ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  calc c / (c + c' / 6) * |X₁ - X₂| ≤ 1 * |X₁ - X₂| :=
        mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = _ := one_mul _

theorem mixture_sub_le {c c' X₁ X₂ Y : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    |(c * X₁ + c' * X₂ / 6) / (c + c' / 6) - Y| ≤ |X₁ - Y| + |X₂ - Y| := by
  have hden : 0 < c + c' / 6 := by positivity
  have hid : (c * X₁ + c' * X₂ / 6) / (c + c' / 6) - Y =
      c / (c + c' / 6) * (X₁ - Y) + (c' / 6) / (c + c' / 6) * (X₂ - Y) := by
    field_simp
    ring
  have hw1 : c / (c + c' / 6) ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  have hw2 : (c' / 6) / (c + c' / 6) ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c / (c + c' / 6)),
    abs_of_pos (by positivity : 0 < (c' / 6) / (c + c' / 6))]
  have h1 := mul_le_mul_of_nonneg_right hw1 (abs_nonneg (X₁ - Y))
  have h2 := mul_le_mul_of_nonneg_right hw2 (abs_nonneg (X₂ - Y))
  linarith

/-- If T1 holds, then for odd `n` the mean of `log₂ |H|` over the subgroups `H` of `S_n` is
`3n/8 + √(n/12) - (48n)^{1/4}/8 + log₂ 3 - 31/24 + O(n^{-1/4})`. -/
theorem orderLogMean_odd_of_T1 (hT1 : T1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card H)) / subgroupCount n -
          (3 * (n : ℝ) / 8 + Real.sqrt ((n : ℝ) / 12) - (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 8 +
            Real.logb 2 3 - 31 / 24)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨c, K, hc, hK, N0, htr⟩ := odd_orderMean_transfer_of_T1 hT1
  obtain ⟨KE, hKE, NE, hNE, hE⟩ := kernelRankMean_error
  obtain ⟨M, hM, NM, hstep⟩ := kernelRankMean_step_bound
  obtain ⟨NC, hratio⟩ := coefficient_ratio_le
  obtain ⟨N1, hN1⟩ := eventually_pow_mul_exp_le (by positivity : 0 < c / 2) 2
  have hlog3 : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  refine ⟨K * (2 : ℝ) ^ (c / 2) + 24 * (M + Real.logb 2 3) + 24 + KE, by positivity,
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
  rw [oddOrderModelMean_logb] at h1
  beta_reduce at h1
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
  have hcR : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hcR' : (0 : ℝ) < criticalCoefficient (R - 1) := by
    exact_mod_cast criticalCoefficient_pos (R - 1)
  have hmix := mixture_sub_right_le (X₁ := R / 2 + kernelRankMean R)
    (X₂ := Real.logb 2 3 + R / 2 + kernelRankMean (R - 1)) hcR hcR'
  have hξ := one_div_saddleScale_le (n := 2 * R + 1) (R := R) (by omega) (by omega)
  have hξ' := one_div_saddleScale_le (n := 2 * R + 1) (R := R - 1) (by omega) (by omega)
  have hr : (criticalCoefficient R : ℝ) / criticalCoefficient (R - 1) ≤ 4 * q := by
    refine (hratio R hRC).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hξ (by norm_num)
  have hd : |(R / 2 + kernelRankMean R) - (Real.logb 2 3 + R / 2 + kernelRankMean (R - 1))| ≤
      M + Real.logb 2 3 := by
    have := hstep R hRM
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have hmix' : 6 * ((criticalCoefficient R : ℝ) / criticalCoefficient (R - 1)) *
      |(R / 2 + kernelRankMean R) - (Real.logb 2 3 + R / 2 + kernelRankMean (R - 1))| ≤
      24 * (M + Real.logb 2 3) * q := by
    calc _ ≤ 6 * (4 * q) * (M + Real.logb 2 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hd (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  -- the saddle expansion at rank `R - 1`
  obtain ⟨h2a, h2b⟩ := abs_le.mp (hE (R - 1) hRE)
  rw [hcast] at h2a h2b
  have hKE' : KE / saddleScale (R - 1) ≤ KE * q := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hξ' hKE.le
  -- `η = (48n)^{1/4}` against `ξ_{R-1}`
  rw [sqrt_div_twelve]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hη]
  have hη1 : 1 ≤ η := by
    rw [hη]
    exact (one_le_rpow_quarter (by omega)).trans (rpow_quarter_le_eta _)
  have hηq : 1 / η ≤ q := by
    rw [hη]
    exact one_div_eta_le (by omega)
  have hη4 : η ^ 4 - saddleScale (R - 1) ^ 4 = 144 := by
    rw [hη, eta_pow_four, saddleScale_pow_four, hcast, hn]
    ring
  have hsq := sq_sub_sq_le_of_pow_four (by linarith) (saddleScale_nonneg (R - 1)) hη4
  have hlin := sub_le_of_pow_four (by linarith) (saddleScale_nonneg (R - 1)) hη4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 144)] at hsq hlin
  have hη2 : 144 / η ^ 2 ≤ 144 * q := by
    have : 144 / η ^ 2 ≤ 144 / η :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
    refine this.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hηq (by norm_num)
  have hη3 : 144 / η ^ 3 ≤ 144 * q := by
    have : 144 / η ^ 3 ≤ 144 / η :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (by nlinarith [one_le_pow₀ hη1 (n := 2)])
    refine this.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hηq (by norm_num)
  obtain ⟨h3a, h3b⟩ := abs_le.mp (hsq.trans hη2)
  obtain ⟨h4a, h4b⟩ := abs_le.mp (hlin.trans hη3)
  -- assemble
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R + 1))),
      Real.logb 2 (Nat.card H)) / subgroupCount (2 * R + 1) := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((criticalCoefficient R : ℝ) * (R / 2 + kernelRankMean R) +
      (criticalCoefficient (R - 1) : ℝ) * (Real.logb 2 3 + R / 2 + kernelRankMean (R - 1)) / 6) /
        ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) := ⟨_, rfl⟩
  rw [← hm] at h1 hmix
  obtain ⟨h5a, h5b⟩ := abs_le.mp (h1.trans hexp)
  obtain ⟨h6a, h6b⟩ := abs_le.mp (hmix.trans hmix')
  rw [abs_le]
  constructor <;> linarith

/-! ### The variance -/

theorem sq_le_sq_of_abs_le {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h 2

theorem abs_logb_sub_sq_le {n M : ℕ} {m : ℝ} (hm : |m| ≤ (n : ℝ) ^ 2) (h1 : 1 ≤ M)
    (h2 : M ≤ n.factorial) : |(Real.logb 2 (M : ℝ) - m) ^ 2| ≤ 4 * (n : ℝ) ^ 4 := by
  have hl := abs_logb_le_sq h1 h2
  have h : |Real.logb 2 (M : ℝ) - m| ≤ 2 * (n : ℝ) ^ 2 := (abs_sub _ _).trans (by linarith)
  rw [abs_of_nonneg (sq_nonneg _)]
  calc (Real.logb 2 (M : ℝ) - m) ^ 2 ≤ (2 * (n : ℝ) ^ 2) ^ 2 := sq_le_sq_of_abs_le h
    _ = _ := by ring

theorem rpow_neg_quarter_le_one {n : ℕ} (hn : 0 < n) : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

/-- If T1 holds, the variance of `log₂ |H|` over the subgroups `H` of `S_{2R}` is
`√(n/12) + O(n^{1/4})` with `n = 2R`. -/
theorem orderLogVariance_even_of_T1 (hT1 : T1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), (Real.logb 2 (Nat.card H) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin (2 * R))), Real.logb 2 (Nat.card K)) /
              subgroupCount (2 * R)) ^ 2) / subgroupCount (2 * R) -
          Real.sqrt (((2 * R : ℕ) : ℝ) / 12)| ≤ C * ((2 * R : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨c, K, hc, hK, N0, htr⟩ := even_orderMean_transfer_of_T1 hT1
  obtain ⟨KV, hKV, NV, hNV, hV⟩ := kernelRankVariance_error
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
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = R / 2 + kernelRankMean R := ⟨_, rfl⟩
  have hmB : |m| ≤ ((2 * R : ℕ) : ℝ) ^ 2 := by
    rw [hm, ← evenOrderModelMean_logb]
    exact evenOrderModelMean_abs_le R _ _ (fun M h1 h2 ↦ abs_logb_le_sq h1 h2)
  -- the first moment
  have h1 := htr R (by omega) (fun M ↦ Real.logb 2 (M : ℝ)) (((2 * R : ℕ) : ℝ) ^ 2)
    (fun M hM1 hM2 ↦ abs_logb_le_sq hM1 hM2)
  rw [evenOrderModelMean_logb, ← hm] at h1
  beta_reduce at h1
  have he1 : K * ((2 * R : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-c * R) ≤ K * q := by
    have := hN1 (2 * R) (by omega)
    rw [hexp, ← hq] at this
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hK.le
  -- the second moment about `m`
  have h2 := htr R (by omega) (fun M ↦ (Real.logb 2 (M : ℝ) - m) ^ 2)
    (4 * ((2 * R : ℕ) : ℝ) ^ 4) (fun M hM1 hM2 ↦ abs_logb_sub_sq_le hmB hM1 hM2)
  rw [evenOrderModelMean_logb_sq, ← hm, sub_self, zero_pow two_ne_zero, zero_add] at h2
  beta_reduce at h2
  have he2 : K * (4 * ((2 * R : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (-c * R) ≤ 4 * K * q := by
    have := hN4 (2 * R) (by omega)
    rw [hexp, ← hq] at this
    calc K * (4 * ((2 * R : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (-c * R) =
          4 * K * (((2 * R : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (-c * R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- the variance from the second moment
  have hvar : (∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), (Real.logb 2 (Nat.card H) -
        (∑ᶠ K : Subgroup (Equiv.Perm (Fin (2 * R))), Real.logb 2 (Nat.card K)) /
          subgroupCount (2 * R)) ^ 2) / subgroupCount (2 * R) =
      (∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), (Real.logb 2 (Nat.card H) - m) ^ 2) /
          subgroupCount (2 * R) -
        ((∑ᶠ K : Subgroup (Equiv.Perm (Fin (2 * R))), Real.logb 2 (Nat.card K)) /
          subgroupCount (2 * R) - m) ^ 2 :=
    finsum_variance_eq (fun H : Subgroup (Equiv.Perm (Fin (2 * R))) ↦ Real.logb 2 (Nat.card H)) m
  rw [hvar]
  obtain ⟨A1, hA1⟩ : ∃ A : ℝ, A = (∑ᶠ K : Subgroup (Equiv.Perm (Fin (2 * R))),
      Real.logb 2 (Nat.card K)) / subgroupCount (2 * R) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℝ, A = (∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))),
      (Real.logb 2 (Nat.card H) - m) ^ 2) / subgroupCount (2 * R) := ⟨_, rfl⟩
  rw [← hA1] at h1 ⊢
  rw [← hA2] at h2 ⊢
  have hd : (A1 - m) ^ 2 ≤ K ^ 2 := by
    apply sq_le_sq_of_abs_le
    have : K * q ≤ K := mul_le_of_le_one_right hK.le hq1
    linarith
  -- the saddle expansion
  have hscale : (48 * ((2 * R : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = saddleScale R := by
    unfold saddleScale
    congr 1
    push_cast
    ring
  rw [sqrt_div_twelve, hscale]
  obtain ⟨h3a, h3b⟩ := abs_le.mp (hV R (by omega))
  have hξ : saddleScale R ≤ 3 * Q := by rw [hQ]; exact saddleScale_le_rpow le_rfl
  have hKVξ : KV * saddleScale R ≤ 3 * KV * Q := by
    calc KV * saddleScale R ≤ KV * (3 * Q) := mul_le_mul_of_nonneg_left hξ hKV.le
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

/-- If T1 holds, the variance of `log₂ |H|` over the subgroups `H` of `S_{2R+1}` is
`√(n/12) + O(n^{1/4})` with `n = 2R + 1`. -/
theorem orderLogVariance_odd_of_T1 (hT1 : T1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R + 1))), (Real.logb 2 (Nat.card H) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin (2 * R + 1))), Real.logb 2 (Nat.card K)) /
              subgroupCount (2 * R + 1)) ^ 2) / subgroupCount (2 * R + 1) -
          Real.sqrt (((2 * R + 1 : ℕ) : ℝ) / 12)| ≤
        C * ((2 * R + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨c, K, hc, hK, N0, htr⟩ := odd_orderMean_transfer_of_T1 hT1
  obtain ⟨KV, hKV, NV, hNV, hV⟩ := kernelRankVariance_error
  obtain ⟨CD, hCD⟩ := dimensionVariance_le
  obtain ⟨M, hM, NM, hstep⟩ := kernelRankMean_step_bound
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
  have hcR : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hcR' : (0 : ℝ) < criticalCoefficient (R - 1) := by
    exact_mod_cast criticalCoefficient_pos (R - 1)
  -- the model mean
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((criticalCoefficient R : ℝ) * (R / 2 + kernelRankMean R) +
      (criticalCoefficient (R - 1) : ℝ) * (Real.logb 2 3 + R / 2 + kernelRankMean (R - 1)) / 6) /
        ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) := ⟨_, rfl⟩
  have hmB : |m| ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hm, ← oddOrderModelMean_logb]
    exact oddOrderModelMean_abs_le R (by omega) _ _ (fun M h1 h2 ↦ abs_logb_le_sq h1 h2)
  have hd12 : |(R / 2 + kernelRankMean R) - (Real.logb 2 3 + R / 2 + kernelRankMean (R - 1))| ≤
      M₀ := by
    have := hstep R (by omega)
    rw [hM₀]
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have hm1 : |(R / 2 + kernelRankMean R) - m| ≤ M₀ := by
    rw [abs_sub_comm, hm]
    exact (mixture_sub_left_le hcR hcR').trans hd12
  have hm2 : |(Real.logb 2 3 + R / 2 + kernelRankMean (R - 1)) - m| ≤ M₀ := by
    rw [abs_sub_comm, hm]
    exact (mixture_sub_right_le_one hcR hcR').trans hd12
  have hm1' := sq_le_sq_of_abs_le hm1
  have hm2' := sq_le_sq_of_abs_le hm2
  -- the first moment
  have h1 := htr R (by omega) (fun M ↦ Real.logb 2 (M : ℝ)) (((2 * R + 1 : ℕ) : ℝ) ^ 2)
    (fun M hM1 hM2 ↦ abs_logb_le_sq hM1 hM2)
  rw [oddOrderModelMean_logb, ← hm] at h1
  beta_reduce at h1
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
  rw [oddOrderModelMean_logb_sq] at h2
  beta_reduce at h2
  have he2 : K * (4 * ((2 * R + 1 : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (-c * R) ≤ 4 * K' * q := by
    have := hN4 (2 * R + 1) (by omega)
    rw [← hq] at this
    rw [hsplit, hK']
    calc K * (4 * ((2 * R + 1 : ℕ) : ℝ) ^ 4) *
          ((2 : ℝ) ^ (c / 2) * (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ))) =
          4 * (K * (2 : ℝ) ^ (c / 2)) * (((2 * R + 1 : ℕ) : ℝ) ^ 4 *
            (2 : ℝ) ^ (-(c / 2) * ((2 * R + 1 : ℕ) : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- the model second moment against `η²/24`
  rw [sqrt_div_twelve]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hη]
  have hη1 : 1 ≤ η := by
    rw [hη]
    exact (one_le_rpow_quarter (by omega)).trans (rpow_quarter_le_eta _)
  have hη4 : η ^ 4 - saddleScale R ^ 4 = 48 := by
    rw [hη, eta_pow_four, saddleScale_pow_four, hn]
    ring
  have hη4' : η ^ 4 - saddleScale (R - 1) ^ 4 = 144 := by
    rw [hη, eta_pow_four, saddleScale_pow_four, hcast, hn]
    ring
  have hsq := sq_sub_sq_le_of_pow_four (by linarith) (saddleScale_nonneg R) hη4
  have hsq' := sq_sub_sq_le_of_pow_four (by linarith) (saddleScale_nonneg (R - 1)) hη4'
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 48)] at hsq
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 144)] at hsq'
  have hη2 : 1 ≤ η ^ 2 := one_le_pow₀ hη1
  obtain ⟨h5a, h5b⟩ := abs_le.mp (hsq.trans (div_le_self (by norm_num) hη2))
  obtain ⟨h6a, h6b⟩ := abs_le.mp (hsq'.trans (div_le_self (by norm_num) hη2))
  obtain ⟨h7a, h7b⟩ := abs_le.mp (hV R (by omega))
  obtain ⟨h8a, h8b⟩ := abs_le.mp (hV (R - 1) (by omega))
  have hξ : saddleScale R ≤ 3 * Q := by rw [hQ]; exact saddleScale_le_rpow (by omega)
  have hξ' : saddleScale (R - 1) ≤ 3 * Q := by rw [hQ]; exact saddleScale_le_rpow (by omega)
  have hKVξ : KV * saddleScale R ≤ 3 * KV * Q := by
    calc KV * saddleScale R ≤ KV * (3 * Q) := mul_le_mul_of_nonneg_left hξ hKV.le
      _ = _ := by ring
  have hKVξ' : KV * saddleScale (R - 1) ≤ 3 * KV * Q := by
    calc KV * saddleScale (R - 1) ≤ KV * (3 * Q) := mul_le_mul_of_nonneg_left hξ' hKV.le
      _ = _ := by ring
  have hD0 := dimensionVariance_nonneg R
  have hD1 := hCD R
  have hX1 : |((R / 2 + kernelRankMean R - m) ^ 2 + kernelRankVariance R + dimensionVariance R) -
      η ^ 2 / 24| ≤ M₀ ^ 2 + 3 * KV * Q + 2 + CD := by
    have := sq_nonneg (R / 2 + kernelRankMean R - m)
    rw [abs_le]
    constructor <;> linarith
  have hX2 : |((Real.logb 2 3 + R / 2 + kernelRankMean (R - 1) - m) ^ 2 +
      kernelRankVariance (R - 1) + dimensionVariance R) - η ^ 2 / 24| ≤
      M₀ ^ 2 + 3 * KV * Q + 6 + CD := by
    have := sq_nonneg (Real.logb 2 3 + R / 2 + kernelRankMean (R - 1) - m)
    rw [abs_le]
    constructor <;> linarith
  have hmix := mixture_sub_le (Y := η ^ 2 / 24) hcR hcR'
    (X₁ := (R / 2 + kernelRankMean R - m) ^ 2 + kernelRankVariance R + dimensionVariance R)
    (X₂ := (Real.logb 2 3 + R / 2 + kernelRankMean (R - 1) - m) ^ 2 +
      kernelRankVariance (R - 1) + dimensionVariance R)
  -- the variance from the second moment
  have hvar : (∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R + 1))), (Real.logb 2 (Nat.card H) -
        (∑ᶠ K : Subgroup (Equiv.Perm (Fin (2 * R + 1))), Real.logb 2 (Nat.card K)) /
          subgroupCount (2 * R + 1)) ^ 2) / subgroupCount (2 * R + 1) =
      (∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R + 1))), (Real.logb 2 (Nat.card H) - m) ^ 2) /
          subgroupCount (2 * R + 1) -
        ((∑ᶠ K : Subgroup (Equiv.Perm (Fin (2 * R + 1))), Real.logb 2 (Nat.card K)) /
          subgroupCount (2 * R + 1) - m) ^ 2 :=
    finsum_variance_eq
      (fun H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) ↦ Real.logb 2 (Nat.card H)) m
  rw [hvar]
  obtain ⟨A1, hA1⟩ : ∃ A : ℝ, A = (∑ᶠ K : Subgroup (Equiv.Perm (Fin (2 * R + 1))),
      Real.logb 2 (Nat.card K)) / subgroupCount (2 * R + 1) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℝ, A = (∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R + 1))),
      (Real.logb 2 (Nat.card H) - m) ^ 2) / subgroupCount (2 * R + 1) := ⟨_, rfl⟩
  rw [← hA1] at h1 ⊢
  rw [← hA2] at h2 ⊢
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((criticalCoefficient R : ℝ) *
      ((R / 2 + kernelRankMean R - m) ^ 2 + kernelRankVariance R + dimensionVariance R) +
      (criticalCoefficient (R - 1) : ℝ) * ((Real.logb 2 3 + R / 2 + kernelRankMean (R - 1) - m) ^ 2 +
        kernelRankVariance (R - 1) + dimensionVariance R) / 6) /
      ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) := ⟨_, rfl⟩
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

/-- If T1 holds, the variance of `log₂ |H|` over the subgroups `H` of `S_n` is
`√(n/12) + O(n^{1/4})`. -/
theorem orderLogVariance_of_T1 (hT1 : T1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Real.logb 2 (Nat.card H) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card K)) /
              subgroupCount n) ^ 2) / subgroupCount n - Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨Ce, hCe, Ne, he⟩ := orderLogVariance_even_of_T1 hT1
  obtain ⟨Co, hCo, No, ho⟩ := orderLogVariance_odd_of_T1 hT1
  refine ⟨max Ce Co, lt_max_of_lt_left hCe, 2 * Ne + 2 * No + 1, fun n hn ↦ ?_⟩
  have hQ : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  obtain ⟨R, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact (he R (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)
  · exact (ho R (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ)

end SymmetricSubgroupAsymptotics

end
