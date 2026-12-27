module

public import SymmetricSubgroupAsymptotics.Analysis.GaussianAsymptotics
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedBenchmark
public import SymmetricSubgroupAsymptotics.OrderMoments.QuarticSaddleExpansion

@[expose] public section

/-!
# The weighted Gaussian sums `G_m(1)` and `G_m(2)`

By the `q`-Pascal rule, `G_m(s+1) = G_{m+1}(s) - 2^s G_m(s)` (`weightedGaussianSum_succ`), so
`G_m(1) = g_{m+1} - g_m` and `G_m(2) = g_{m+2} - 3g_{m+1} + 2g_m`, where `g_m = G_m(0)`.
Since `g_n = κ_{n mod 2} 2^{⌊n/2⌋⌈n/2⌉}(1 + O(1/n))` (`Analysis.GaussianAsymptotics`),
`log(G_m(1)/g_m) = ((2m+1)/4) log 2 + (-1)^m log(θ_{1/2}/θ_0) + O(1/m)` and
`log(G_m(2)/g_m) = (m+1) log 2 + O(1/m)`, where `θ_z = ∑_u 2^{-(u+z)²}`
(`log_weightedGaussianSum_one`, `log_weightedGaussianSum_two`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-! ### The `q`-Pascal rule -/

private def framePart (r k : ℕ) : ℚ := ∏ i ∈ Finset.range k, ((2 : ℚ) ^ r - 2 ^ i)

private theorem framePart_succ_succ (r k : ℕ) :
    framePart (r + 1) (k + 1) = (2 ^ (r + 1) - 1) * 2 ^ k * framePart r k := by
  unfold framePart
  rw [Finset.prod_range_succ']
  have h : ∀ i ∈ Finset.range k,
      ((2 : ℚ) ^ (r + 1) - 2 ^ (i + 1)) = 2 * ((2 : ℚ) ^ r - 2 ^ i) := by
    intro i _
    ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

private theorem framePart_succ (r k : ℕ) :
    framePart r (k + 1) = framePart r k * (2 ^ r - 2 ^ k) := by
  unfold framePart
  rw [Finset.prod_range_succ]

private theorem framePart_self_ne_zero (k : ℕ) : framePart k k ≠ 0 := by
  unfold framePart
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have : (2 : ℚ) ^ i < 2 ^ k := pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.mp hi)
  exact sub_ne_zero.mpr this.ne'

private theorem binaryGaussianCoefficient_eq_div (r k : ℕ) :
    binaryGaussianCoefficient r k = framePart r k / framePart k k := by
  unfold binaryGaussianCoefficient framePart
  rw [Finset.prod_div_distrib]

theorem binaryGaussianCoefficient_eq_zero_of_lt {r k : ℕ} (h : r < k) :
    binaryGaussianCoefficient r k = 0 := by
  unfold binaryGaussianCoefficient
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

/-- `[r+1, k+1]_2 = [r, k]_2 + 2^{k+1} [r, k+1]_2`. -/
theorem binaryGaussianCoefficient_succ_succ (r k : ℕ) :
    binaryGaussianCoefficient (r + 1) (k + 1) =
      binaryGaussianCoefficient r k + 2 ^ (k + 1) * binaryGaussianCoefficient r (k + 1) := by
  rw [binaryGaussianCoefficient_eq_div, binaryGaussianCoefficient_eq_div,
    binaryGaussianCoefficient_eq_div, framePart_succ_succ, framePart_succ_succ, framePart_succ]
  have hD := framePart_self_ne_zero k
  have h2 : (2 : ℚ) ^ (k + 1) - 1 ≠ 0 := by
    have : (1 : ℚ) < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
    exact (sub_pos.mpr this).ne'
  field_simp
  ring

/-- `G_r(s+1) = G_{r+1}(s) - 2^s G_r(s)`. -/
theorem weightedGaussianSum_succ (s r : ℕ) :
    weightedGaussianSum (s + 1) r =
      weightedGaussianSum s (r + 1) - 2 ^ s * weightedGaussianSum s r := by
  unfold weightedGaussianSum
  have hA : ∑ k ∈ Finset.range (r + 1 + 1), binaryGaussianCoefficient (r + 1) k * 2 ^ (s * k) =
      1 + ∑ k ∈ Finset.range (r + 1),
        binaryGaussianCoefficient (r + 1) (k + 1) * 2 ^ (s * (k + 1)) := by
    rw [Finset.sum_range_succ', binaryGaussianCoefficient_zero]
    simp only [mul_zero, pow_zero, mul_one]
    ring
  have hB : ∑ k ∈ Finset.range (r + 1),
        binaryGaussianCoefficient (r + 1) (k + 1) * 2 ^ (s * (k + 1)) =
      2 ^ s * ∑ k ∈ Finset.range (r + 1), binaryGaussianCoefficient r k * 2 ^ (s * k) +
        ∑ k ∈ Finset.range (r + 1),
          binaryGaussianCoefficient r (k + 1) * 2 ^ ((s + 1) * (k + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [binaryGaussianCoefficient_succ_succ]
    ring
  have hC : ∑ k ∈ Finset.range (r + 1), binaryGaussianCoefficient r k * 2 ^ ((s + 1) * k) =
      1 + ∑ k ∈ Finset.range r,
        binaryGaussianCoefficient r (k + 1) * 2 ^ ((s + 1) * (k + 1)) := by
    rw [Finset.sum_range_succ', binaryGaussianCoefficient_zero]
    simp only [mul_zero, pow_zero, mul_one]
    ring
  have hD : ∑ k ∈ Finset.range (r + 1),
        binaryGaussianCoefficient r (k + 1) * 2 ^ ((s + 1) * (k + 1)) =
      ∑ k ∈ Finset.range r, binaryGaussianCoefficient r (k + 1) * 2 ^ ((s + 1) * (k + 1)) := by
    rw [Finset.sum_range_succ, binaryGaussianCoefficient_eq_zero_of_lt (by omega : r < r + 1)]
    simp
  rw [hA, hB, hC, hD]
  ring

/-- `G_r(1) = g_{r+1} - g_r`. -/
theorem weightedGaussianSum_one (r : ℕ) :
    weightedGaussianSum 1 r = binaryGaussianSum (r + 1) - binaryGaussianSum r := by
  have h := weightedGaussianSum_succ 0 r
  simp only [weightedGaussianSum_zero, pow_zero, one_mul] at h
  exact h

/-- `G_r(2) = g_{r+2} - 3 g_{r+1} + 2 g_r`. -/
theorem weightedGaussianSum_two (r : ℕ) :
    weightedGaussianSum 2 r =
      binaryGaussianSum (r + 2) - 3 * binaryGaussianSum (r + 1) + 2 * binaryGaussianSum r := by
  have h : weightedGaussianSum 2 r = _ := weightedGaussianSum_succ 1 r
  rw [h, weightedGaussianSum_one, weightedGaussianSum_one]
  ring

/-! ### The theta constants -/

/-- `θ_z = ∑_{u ∈ ℤ} 2^{-(u+z)²}`. -/
def binaryTheta (z : ℝ) : ℝ := ∑' u : ℤ, (2 : ℝ) ^ (-(((u : ℝ) + z) ^ 2))

theorem binaryTheta_zero : binaryTheta 0 = ∑' j : ℤ, thetaEvenTerm j := by
  unfold binaryTheta thetaEvenTerm
  simp

theorem tsum_thetaOddTerm :
    ∑' j : ℤ, thetaOddTerm j = (2 : ℝ) ^ (1 / 4 : ℝ) * binaryTheta (1 / 2) := by
  have h : ∀ j : ℤ, thetaOddTerm j =
      (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-((((j - 1 : ℤ) : ℝ) + 1 / 2) ^ 2)) := by
    intro j
    unfold thetaOddTerm
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  rw [tsum_congr h, tsum_mul_left]
  congr 1
  exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun u : ℤ ↦ (2 : ℝ) ^ (-(((u : ℝ) + 1 / 2) ^ 2)))

private theorem tsum_thetaEvenTerm_pos : 0 < ∑' j : ℤ, thetaEvenTerm j := by
  have h := kappaEven_pos
  unfold kappaEven at h
  exact pos_of_mul_pos_right h (inv_nonneg.mpr euler_positive.le)

private theorem tsum_thetaOddTerm_pos : 0 < ∑' j : ℤ, thetaOddTerm j := by
  have h := kappaOdd_pos
  unfold kappaOdd at h
  exact pos_of_mul_pos_right h (inv_nonneg.mpr euler_positive.le)

theorem binaryTheta_zero_pos : 0 < binaryTheta 0 := by
  rw [binaryTheta_zero]
  exact tsum_thetaEvenTerm_pos

theorem binaryTheta_half_pos : 0 < binaryTheta (1 / 2) := by
  have h := tsum_thetaOddTerm_pos
  rw [tsum_thetaOddTerm] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- `log κ_odd - log κ_even = (1/4) log 2 + log(θ_{1/2}/θ_0)`. -/
theorem log_kappaOdd_sub_log_kappaEven :
    Real.log kappaOdd - Real.log kappaEven =
      (1 / 4) * Real.log 2 + Real.log (binaryTheta (1 / 2) / binaryTheta 0) := by
  have hφ := euler_positive
  have h0 := binaryTheta_zero_pos
  have h12 := binaryTheta_half_pos
  rw [← Real.log_div kappaOdd_pos.ne' kappaEven_pos.ne']
  have hratio : kappaOdd / kappaEven =
      (2 : ℝ) ^ (1 / 4 : ℝ) * (binaryTheta (1 / 2) / binaryTheta 0) := by
    unfold kappaOdd kappaEven
    rw [tsum_thetaOddTerm, ← binaryTheta_zero, mul_div_mul_left _ _ (inv_ne_zero hφ.ne'),
      mul_div_assoc]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h3 : (0 : ℝ) < binaryTheta (1 / 2) / binaryTheta 0 := by positivity
  rw [hratio, Real.log_mul h2.ne' h3.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

/-! ### The normalized Gaussian sums -/

/-- `κ_{n mod 2} 2^{⌊n/2⌋⌈n/2⌉}`. -/
def gaussNorm (n : ℕ) : ℝ :=
  (if n % 2 = 0 then kappaEven else kappaOdd) * 2 ^ ((n / 2) * ((n + 1) / 2))

theorem gaussNorm_pos (n : ℕ) : 0 < gaussNorm n := by
  unfold gaussNorm
  have := kappaEven_pos
  have := kappaOdd_pos
  split_ifs <;> positivity

theorem gaussNorm_even (k : ℕ) : gaussNorm (2 * k) = kappaEven * 2 ^ (k * k) := by
  unfold gaussNorm
  have h0 : 2 * k % 2 = 0 := by omega
  have h1 : 2 * k / 2 = k := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h0, h1, h2, if_pos rfl]

theorem gaussNorm_odd (k : ℕ) : gaussNorm (2 * k + 1) = kappaOdd * 2 ^ (k * (k + 1)) := by
  unfold gaussNorm
  have h0 : (2 * k + 1) % 2 = 1 := by omega
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h0, h1, h2, if_neg (by norm_num)]

theorem gaussNorm_even_succ (k : ℕ) :
    gaussNorm (2 * k + 1 + 1) = kappaEven * 2 ^ ((k + 1) * (k + 1)) := by
  have h := gaussNorm_even (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at h
  exact h

theorem gaussNorm_add_two (m : ℕ) : gaussNorm (m + 2) = 2 ^ (m + 1) * gaussNorm m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [show 2 * k + 2 = 2 * (k + 1) by ring, gaussNorm_even, gaussNorm_even]
    ring
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, gaussNorm_odd, gaussNorm_odd]
    ring

/-- `((2m+1)/4) log 2 + (-1)^m log(θ_{1/2}/θ_0)`. -/
def gaussianOneMain (m : ℕ) : ℝ :=
  (2 * m + 1) / 4 * Real.log 2 + (-1 : ℝ) ^ m * Real.log (binaryTheta (1 / 2) / binaryTheta 0)

theorem log_gaussNorm_succ_sub (m : ℕ) :
    Real.log (gaussNorm (m + 1)) - Real.log (gaussNorm m) = gaussianOneMain m := by
  have hO := kappaOdd_pos
  have hE := kappaEven_pos
  have hκ := log_kappaOdd_sub_log_kappaEven
  unfold gaussianOneMain
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have ha : (2 : ℝ) ^ (k * (k + 1)) ≠ 0 := by positivity
    have hb : (2 : ℝ) ^ (k * k) ≠ 0 := by positivity
    rw [gaussNorm_odd, gaussNorm_even, Real.log_mul hO.ne' ha, Real.log_mul hE.ne' hb,
      Real.log_pow, Real.log_pow, pow_mul, neg_one_sq, one_pow]
    push_cast
    linear_combination hκ
  · have ha : (2 : ℝ) ^ ((k + 1) * (k + 1)) ≠ 0 := by positivity
    have hb : (2 : ℝ) ^ (k * (k + 1)) ≠ 0 := by positivity
    rw [gaussNorm_even_succ, gaussNorm_odd, Real.log_mul hE.ne' ha, Real.log_mul hO.ne' hb,
      Real.log_pow, Real.log_pow, pow_succ, pow_mul, neg_one_sq, one_pow]
    push_cast
    linear_combination -hκ

/-- `κ_{m mod 2} 2^{...} / κ_{(m+1) mod 2} 2^{...} ≤ K_κ 2^{-⌊(m+1)/2⌋}`. -/
theorem gaussNorm_div_succ_le (m : ℕ) :
    gaussNorm m / gaussNorm (m + 1) ≤
      (kappaEven / kappaOdd + kappaOdd / kappaEven) * (1 / 2) ^ ((m + 1) / 2) := by
  have hO := kappaOdd_pos
  have hE := kappaEven_pos
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have hpow : (2 : ℝ) ^ (k * (k + 1)) = 2 ^ (k * k) * 2 ^ k := by
      rw [← pow_add]
      congr 1
    have hid : gaussNorm (2 * k) / gaussNorm (2 * k + 1) =
        kappaEven / kappaOdd * (1 / 2) ^ k := by
      rw [gaussNorm_even, gaussNorm_odd, hpow, one_div_pow]
      field_simp
    rw [hid, h1, add_mul]
    have : 0 ≤ kappaOdd / kappaEven * (1 / 2 : ℝ) ^ k := by positivity
    linarith
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hpow : (2 : ℝ) ^ ((k + 1) * (k + 1)) = 2 ^ (k * (k + 1)) * 2 ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      ring
    have hid : gaussNorm (2 * k + 1) / gaussNorm (2 * k + 1 + 1) =
        kappaOdd / kappaEven * (1 / 2) ^ (k + 1) := by
      rw [gaussNorm_odd, gaussNorm_even_succ, hpow, one_div_pow]
      field_simp
    rw [hid, h1, add_mul]
    have : 0 ≤ kappaEven / kappaOdd * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith

private theorem succ_sq_le_two_pow (k : ℕ) : (k + 1) ^ 2 ≤ 16 * 2 ^ (k / 2) := by
  have h1 : k / 2 / 2 < 2 ^ (k / 2 / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (k / 2 / 2) * 2 ^ (k / 2 / 2) ≤ 2 ^ (k / 2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : k + 1 ≤ 4 * (k / 2 / 2 + 1) := by omega
  calc (k + 1) ^ 2 ≤ (4 * (k / 2 / 2 + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 16 * ((k / 2 / 2 + 1) * (k / 2 / 2 + 1)) := by ring
    _ ≤ 16 * (2 ^ (k / 2 / 2) * 2 ^ (k / 2 / 2)) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ 16 * 2 ^ (k / 2) := Nat.mul_le_mul_left _ h2

/-- `(1/2)^{⌊k/2⌋} ≤ 16/(k+1)²`. -/
theorem half_pow_half_le (k : ℕ) : (1 / 2 : ℝ) ^ (k / 2) ≤ 16 / ((k : ℝ) + 1) ^ 2 := by
  have h := succ_sq_le_two_pow k
  have h' : ((k : ℝ) + 1) ^ 2 ≤ 16 * 2 ^ (k / 2) := by exact_mod_cast h
  rw [one_div_pow, le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

private theorem gaussian_error_helper {A D κ n : ℝ} (k : ℕ) (hD : 0 ≤ D) (hκ : 0 < κ)
    (hA : A ≤ ((k : ℝ) + 1) * D) (hn0 : 0 < n + 1) (hn : n + 1 ≤ 2 * ((k : ℝ) + 1)) :
    A * (1 / 2 : ℝ) ^ (k / 2) / κ ≤ 32 * D * (1 / κ) / (n + 1) := by
  have hkD : 0 ≤ ((k : ℝ) + 1) * D := by positivity
  have key : ((k : ℝ) + 1) * D * (16 / ((k : ℝ) + 1) ^ 2) ≤ 32 * D / (n + 1) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  have h1 : A * (1 / 2 : ℝ) ^ (k / 2) ≤ 32 * D / (n + 1) :=
    (mul_le_mul hA (half_pow_half_le k) (by positivity) hkD).trans key
  calc A * (1 / 2 : ℝ) ^ (k / 2) / κ ≤ 32 * D / (n + 1) / κ :=
        div_le_div_of_nonneg_right h1 hκ.le
    _ = 32 * D * (1 / κ) / (n + 1) := by ring

/-- `g_n = κ_{n mod 2} 2^{⌊n/2⌋⌈n/2⌉}(1 + O(1/n))`. -/
theorem binaryGaussianSum_div_gaussNorm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      |(binaryGaussianSum n : ℝ) / gaussNorm n - 1| ≤ C / ((n : ℝ) + 1) := by
  have hO := kappaOdd_pos
  have hE := kappaEven_pos
  have hφ := euler_positive
  have hg := gaussianErrorConstant_pos
  set D := 2 * gaussianErrorConstant + 8 / eulerProduct with hDdef
  have hD : 0 ≤ D := by positivity
  have hsum : 0 ≤ 1 / kappaEven + 1 / kappaOdd := by positivity
  refine ⟨32 * D * (1 / kappaEven + 1 / kappaOdd), by positivity, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 2 ≤ k := by omega
    have h := binaryGaussianSum_even_relative_error k hk
    rw [gaussNorm_even, ← sq]
    refine h.trans ((gaussian_error_helper k hD hE ?_ hn0 ?_).trans ?_)
    · rw [hDdef]
      push_cast
      have : (0 : ℝ) ≤ k * (8 / eulerProduct) := by positivity
      nlinarith
    · push_cast
      linarith
    · apply div_le_div_of_nonneg_right _ hn0.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (0 : ℝ) ≤ 1 / kappaOdd := by positivity
      linarith
  · have hk : 2 ≤ k := by omega
    have h := binaryGaussianSum_odd_relative_error k hk
    rw [gaussNorm_odd]
    refine h.trans ((gaussian_error_helper k hD hO ?_ hn0 ?_).trans ?_)
    · rw [hDdef]
      push_cast
      have : (0 : ℝ) ≤ k * (8 / eulerProduct) := by positivity
      nlinarith
    · push_cast
      linarith
    · apply div_le_div_of_nonneg_right _ hn0.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (0 : ℝ) ≤ 1 / kappaEven := by positivity
      linarith

/-! ### The two ratios -/

/-- `log(G_m(1)/g_m) = ((2m+1)/4) log 2 + (-1)^m log(θ_{1/2}/θ_0) + O(1/m)`. -/
theorem log_weightedGaussianSum_one :
    ∃ K : ℝ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      |Real.log (weightedGaussianSum 1 m : ℝ) - Real.log (binaryGaussianSum m : ℝ) -
        gaussianOneMain m| ≤ K / ((m : ℝ) + 1) := by
  obtain ⟨C, hC, hg⟩ := binaryGaussianSum_div_gaussNorm
  set Kκ := kappaEven / kappaOdd + kappaOdd / kappaEven
  have hKκ : 0 ≤ Kκ := by have := kappaEven_pos; have := kappaOdd_pos; positivity
  refine ⟨4 * C + 96 * Kκ, max 4 (max ⌈2 * C⌉₊ ⌈96 * Kκ⌉₊), ?_⟩
  intro m hm
  have hm4 : 4 ≤ m := (le_max_left _ _).trans hm
  have hmC : 2 * C ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have hmK : 96 * Kκ ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- normalized sums
  have hnorm : ∀ j : ℕ, m ≤ j →
      |(binaryGaussianSum j : ℝ) / gaussNorm j - 1| ≤ C / ((m : ℝ) + 1) ∧
        |(binaryGaussianSum j : ℝ) / gaussNorm j - 1| ≤ 1 / 2 := by
    intro j hj
    have h := hg j (hm4.trans hj)
    have hjm : (m : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
    have h1 : C / ((j : ℝ) + 1) ≤ C / ((m : ℝ) + 1) := div_le_div_of_nonneg_left hC hm1 hjm
    refine ⟨h.trans h1, (h.trans h1).trans ?_⟩
    rw [div_le_iff₀ hm1]
    linarith
  have hgpos : ∀ j : ℕ, (0 : ℝ) < binaryGaussianSum j := fun j ↦ by
    exact_mod_cast binaryGaussianSum_pos j
  have hlogn : ∀ j : ℕ, m ≤ j → |Real.log (binaryGaussianSum j : ℝ) - Real.log (gaussNorm j)| ≤
      2 * C / ((m : ℝ) + 1) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hnorm j hj
    rw [← Real.log_div (hgpos j).ne' (gaussNorm_pos j).ne']
    have := abs_log_le_two_mul_abs_sub_one (y := (binaryGaussianSum j : ℝ) / gaussNorm j)
      (by linarith [(abs_le.mp h2).1])
    calc _ ≤ 2 * |(binaryGaussianSum j : ℝ) / gaussNorm j - 1| := this
      _ ≤ 2 * (C / ((m : ℝ) + 1)) := by linarith
      _ = 2 * C / ((m : ℝ) + 1) := by ring
  -- the small ratio `x = g_m / g_{m+1}`
  set x := (binaryGaussianSum m : ℝ) / binaryGaussianSum (m + 1) with hxdef
  have hx0 : 0 ≤ x := by have := hgpos m; have := hgpos (m + 1); positivity
  have hxle : x ≤ 48 * Kκ / ((m : ℝ) + 1) := by
    obtain ⟨_, ha⟩ := hnorm m le_rfl
    obtain ⟨_, hb⟩ := hnorm (m + 1) (Nat.le_succ m)
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    have hN0 := gaussNorm_pos m
    have hN1 := gaussNorm_pos (m + 1)
    have hg0 := hgpos m
    have hg1 := hgpos (m + 1)
    have hxeq : x = (gaussNorm m / gaussNorm (m + 1)) *
        (((binaryGaussianSum m : ℝ) / gaussNorm m) /
          ((binaryGaussianSum (m + 1) : ℝ) / gaussNorm (m + 1))) := by
      rw [hxdef]
      field_simp
    have hq : ((binaryGaussianSum m : ℝ) / gaussNorm m) /
        ((binaryGaussianSum (m + 1) : ℝ) / gaussNorm (m + 1)) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hr := gaussNorm_div_succ_le m
    have hhalf := half_pow_half_le (m + 1)
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hhalf
    have hsq : 16 / ((m : ℝ) + 2) ^ 2 ≤ 16 / ((m : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) hm1
      nlinarith
    calc x ≤ (Kκ * (1 / 2) ^ ((m + 1) / 2)) * 3 := by
          rw [hxeq]
          apply mul_le_mul hr hq (by positivity) (by positivity)
      _ ≤ (Kκ * (16 / ((m : ℝ) + 1))) * 3 := by
          gcongr
          exact hhalf.trans hsq
      _ = 48 * Kκ / ((m : ℝ) + 1) := by ring
  have hx12 : x ≤ 1 / 2 := by
    refine hxle.trans ?_
    rw [div_le_iff₀ hm1]
    linarith
  have hG1 : (weightedGaussianSum 1 m : ℝ) = binaryGaussianSum (m + 1) * (1 - x) := by
    rw [weightedGaussianSum_one, hxdef]
    push_cast
    field_simp [(hgpos (m + 1)).ne']
  have hlog : Real.log (weightedGaussianSum 1 m : ℝ) - Real.log (binaryGaussianSum m : ℝ) -
      gaussianOneMain m =
      (Real.log (binaryGaussianSum (m + 1) : ℝ) - Real.log (gaussNorm (m + 1))) -
        (Real.log (binaryGaussianSum m : ℝ) - Real.log (gaussNorm m)) + Real.log (1 - x) := by
    have h1x : 0 < 1 - x := by linarith
    rw [hG1, Real.log_mul (hgpos (m + 1)).ne' h1x.ne', ← log_gaussNorm_succ_sub m]
    ring
  rw [hlog]
  have h1 := hlogn (m + 1) (Nat.le_succ m)
  have h2 := hlogn m le_rfl
  have h3 : |Real.log (1 - x)| ≤ 96 * Kκ / ((m : ℝ) + 1) := by
    have := abs_log_le_two_mul_abs_sub_one (y := 1 - x) (by linarith)
    rw [show 1 - x - 1 = -x by ring, abs_neg, abs_of_nonneg hx0] at this
    calc _ ≤ 2 * x := this
      _ ≤ 2 * (48 * Kκ / ((m : ℝ) + 1)) := by linarith
      _ = _ := by ring
  have hsum : (4 * C + 96 * Kκ) / ((m : ℝ) + 1) =
      2 * C / ((m : ℝ) + 1) + 2 * C / ((m : ℝ) + 1) + 96 * Kκ / ((m : ℝ) + 1) := by ring
  rw [hsum]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith

/-- `log(G_m(2)/g_m) = (m+1) log 2 + O(1/m)`. -/
theorem log_weightedGaussianSum_two :
    ∃ K : ℝ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      |Real.log (weightedGaussianSum 2 m : ℝ) - Real.log (binaryGaussianSum m : ℝ) -
        (m + 1) * Real.log 2| ≤ K / ((m : ℝ) + 1) := by
  obtain ⟨C, hC, hg⟩ := binaryGaussianSum_div_gaussNorm
  set Kκ := kappaEven / kappaOdd + kappaOdd / kappaEven
  have hKκ : 0 ≤ Kκ := by have := kappaEven_pos; have := kappaOdd_pos; positivity
  refine ⟨4 * C + 480 * Kκ, max 4 (max ⌈2 * C⌉₊ ⌈480 * Kκ⌉₊), ?_⟩
  intro m hm
  have hm4 : 4 ≤ m := (le_max_left _ _).trans hm
  have hmC : 2 * C ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have hmK : 480 * Kκ ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnorm : ∀ j : ℕ, m ≤ j →
      |(binaryGaussianSum j : ℝ) / gaussNorm j - 1| ≤ C / ((m : ℝ) + 1) ∧
        |(binaryGaussianSum j : ℝ) / gaussNorm j - 1| ≤ 1 / 2 := by
    intro j hj
    have h := hg j (hm4.trans hj)
    have hjm : (m : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
    have h1 : C / ((j : ℝ) + 1) ≤ C / ((m : ℝ) + 1) := div_le_div_of_nonneg_left hC hm1 hjm
    refine ⟨h.trans h1, (h.trans h1).trans ?_⟩
    rw [div_le_iff₀ hm1]
    linarith
  have hgpos : ∀ j : ℕ, (0 : ℝ) < binaryGaussianSum j := fun j ↦ by
    exact_mod_cast binaryGaussianSum_pos j
  have hlogn : ∀ j : ℕ, m ≤ j → |Real.log (binaryGaussianSum j : ℝ) - Real.log (gaussNorm j)| ≤
      2 * C / ((m : ℝ) + 1) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hnorm j hj
    rw [← Real.log_div (hgpos j).ne' (gaussNorm_pos j).ne']
    have := abs_log_le_two_mul_abs_sub_one (y := (binaryGaussianSum j : ℝ) / gaussNorm j)
      (by linarith [(abs_le.mp h2).1])
    calc _ ≤ 2 * |(binaryGaussianSum j : ℝ) / gaussNorm j - 1| := this
      _ ≤ 2 * (C / ((m : ℝ) + 1)) := by linarith
      _ = 2 * C / ((m : ℝ) + 1) := by ring
  -- the small ratios `x_j = g_j / g_{j+1}` for `j = m, m+1`
  have hsmall : ∀ j : ℕ, m ≤ j →
      (binaryGaussianSum j : ℝ) / binaryGaussianSum (j + 1) ≤ 48 * Kκ / ((m : ℝ) + 1) := by
    intro j hj
    obtain ⟨_, ha⟩ := hnorm j hj
    obtain ⟨_, hb⟩ := hnorm (j + 1) (hj.trans (Nat.le_succ j))
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    have hN0 := gaussNorm_pos j
    have hN1 := gaussNorm_pos (j + 1)
    have hg0 := hgpos j
    have hg1 := hgpos (j + 1)
    have hxeq : (binaryGaussianSum j : ℝ) / binaryGaussianSum (j + 1) =
        (gaussNorm j / gaussNorm (j + 1)) *
        (((binaryGaussianSum j : ℝ) / gaussNorm j) /
          ((binaryGaussianSum (j + 1) : ℝ) / gaussNorm (j + 1))) := by
      field_simp
    have hq : ((binaryGaussianSum j : ℝ) / gaussNorm j) /
        ((binaryGaussianSum (j + 1) : ℝ) / gaussNorm (j + 1)) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hr := gaussNorm_div_succ_le j
    have hhalf := half_pow_half_le (j + 1)
    have hjm : (m : ℝ) ≤ j := by exact_mod_cast hj
    have hsq : 16 / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 16 / ((m : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) hm1
      push_cast
      nlinarith
    calc (binaryGaussianSum j : ℝ) / binaryGaussianSum (j + 1) ≤
          (Kκ * (1 / 2) ^ ((j + 1) / 2)) * 3 := by
          rw [hxeq]
          apply mul_le_mul hr hq (by positivity) (by positivity)
      _ ≤ (Kκ * (16 / ((m : ℝ) + 1))) * 3 := by
          gcongr
          exact hhalf.trans hsq
      _ = 48 * Kκ / ((m : ℝ) + 1) := by ring
  set x := (binaryGaussianSum m : ℝ) / binaryGaussianSum (m + 1) with hxdef
  set y := (binaryGaussianSum (m + 1) : ℝ) / binaryGaussianSum (m + 2) with hydef
  have hx0 : 0 ≤ x := by have := hgpos m; have := hgpos (m + 1); positivity
  have hy0 : 0 ≤ y := by have := hgpos (m + 1); have := hgpos (m + 2); positivity
  have hxle := hsmall m le_rfl
  have hyle := hsmall (m + 1) (Nat.le_succ m)
  have hx1 : x ≤ 1 := hxle.trans (by rw [div_le_iff₀ hm1]; linarith)
  set t := -3 * y + 2 * (x * y) with htdef
  have hxy : x * y ≤ y := mul_le_of_le_one_left hy0 hx1
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have ht : |t| ≤ 5 * (48 * Kκ / ((m : ℝ) + 1)) := by
    rw [abs_le]
    constructor <;> nlinarith
  have ht12 : |t| ≤ 1 / 2 := ht.trans (by rw [← mul_div_assoc, div_le_iff₀ hm1]; linarith)
  have hG2 : (weightedGaussianSum 2 m : ℝ) = binaryGaussianSum (m + 2) * (1 + t) := by
    rw [weightedGaussianSum_two, htdef, hxdef, hydef]
    push_cast
    field_simp [(hgpos (m + 1)).ne', (hgpos (m + 2)).ne']
    ring
  have hnorm2 : Real.log (gaussNorm (m + 2)) - Real.log (gaussNorm m) = (m + 1) * Real.log 2 := by
    rw [gaussNorm_add_two, Real.log_mul (by positivity) (gaussNorm_pos m).ne', Real.log_pow]
    push_cast
    ring
  have hlog : Real.log (weightedGaussianSum 2 m : ℝ) - Real.log (binaryGaussianSum m : ℝ) -
      (m + 1) * Real.log 2 =
      (Real.log (binaryGaussianSum (m + 2) : ℝ) - Real.log (gaussNorm (m + 2))) -
        (Real.log (binaryGaussianSum m : ℝ) - Real.log (gaussNorm m)) + Real.log (1 + t) := by
    have h1t : 0 < 1 + t := by linarith [(abs_le.mp ht12).1]
    rw [hG2, Real.log_mul (hgpos (m + 2)).ne' h1t.ne', ← hnorm2]
    ring
  rw [hlog]
  have h1 := hlogn (m + 2) (by omega)
  have h2 := hlogn m le_rfl
  have h3 : |Real.log (1 + t)| ≤ 480 * Kκ / ((m : ℝ) + 1) := by
    have := abs_log_le_two_mul_abs_sub_one (y := 1 + t) (by linarith [(abs_le.mp ht12).1])
    rw [show 1 + t - 1 = t by ring] at this
    calc _ ≤ 2 * |t| := this
      _ ≤ 2 * (5 * (48 * Kκ / ((m : ℝ) + 1))) := by linarith
      _ = _ := by ring
  have hsum : (4 * C + 480 * Kκ) / ((m : ℝ) + 1) =
      2 * C / ((m : ℝ) + 1) + 2 * C / ((m : ℝ) + 1) + 480 * Kκ / ((m : ℝ) + 1) := by ring
  rw [hsum]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith

end SymmetricSubgroupAsymptotics.OrderMoments
