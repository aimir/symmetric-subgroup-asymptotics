module

public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentCorollary

@[expose] public section

/-!
# The ratio `θ_{1/2}/θ_0`

With `θ_z = ∑_{u ∈ ℤ} 2^{-(u+z)²}`, the ratio `θ_{1/2}/θ_0` differs from `1` by less than
`3·10⁻⁶` (`abs_binaryTheta_ratio_sub_one_lt`, `abs_theta_ratio_sub_one_lt`).

The sums `θ_0 = ∑_{j ∈ ℤ} 2^{-j²}` and `2^{1/4} θ_{1/2} = ∑_{j ∈ ℤ} 2^{-j(j-1)}`
(`tsum_thetaOddTerm`) are split at `0` into sums over `ℕ`, and each of these lies between a
partial sum and that partial sum plus a geometric tail (`tsum_nat_bounds`). With
`1.1892071 ≤ 2^{1/4} ≤ 1.1892072`, the resulting rational bounds put the ratio strictly between
`1 - 3·10⁻⁶` and `1 + 3·10⁻⁶`.
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- A nonnegative series whose terms from the `k`-th on are at most `B 2^{-n}` lies between its
partial sum `∑_{n<k}` and that partial sum plus `2B`. -/
theorem tsum_nat_bounds {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n) (hs : Summable g) (k : ℕ) {B : ℝ}
    (hB : ∀ n, g (n + k) ≤ B * (1 / 2 : ℝ) ^ n) :
    ∑ n ∈ Finset.range k, g n ≤ ∑' n, g n ∧
      ∑' n, g n ≤ ∑ n ∈ Finset.range k, g n + 2 * B := by
  have hsplit := hs.sum_add_tsum_nat_add k
  have hgeo : Summable (fun n : ℕ ↦ B * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail : Summable (fun n ↦ g (n + k)) :=
    hgeo.of_nonneg_of_le (fun n ↦ hg0 (n + k)) hB
  have h0 : 0 ≤ ∑' n, g (n + k) := tsum_nonneg fun n ↦ hg0 (n + k)
  have hle := htail.tsum_le_tsum hB hgeo
  rw [tsum_mul_left, tsum_geometric_two] at hle
  constructor <;> linarith

private theorem two_rpow_neg_natCast (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = (1 / 2 : ℝ) ^ k := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

theorem thetaEvenTerm_natCast (n : ℕ) : thetaEvenTerm n = (1 / 2 : ℝ) ^ (n ^ 2) := by
  unfold thetaEvenTerm
  rw [← two_rpow_neg_natCast]
  congr 1
  push_cast
  try ring

theorem thetaEvenTerm_neg_succ (n : ℕ) :
    thetaEvenTerm (-((n : ℤ) + 1)) = (1 / 2 : ℝ) ^ ((n + 1) ^ 2) := by
  unfold thetaEvenTerm
  rw [← two_rpow_neg_natCast]
  congr 1
  push_cast
  try ring

theorem thetaOddTerm_natCast (n : ℕ) : thetaOddTerm n = (1 / 2 : ℝ) ^ (n * (n - 1)) := by
  unfold thetaOddTerm
  rw [← two_rpow_neg_natCast]
  congr 1
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    try ring

theorem thetaOddTerm_neg_succ (n : ℕ) :
    thetaOddTerm (-((n : ℤ) + 1)) = (1 / 2 : ℝ) ^ ((n + 1) * (n + 2)) := by
  unfold thetaOddTerm
  rw [← two_rpow_neg_natCast]
  congr 1
  push_cast
  try ring

private theorem le_rpow_quarter_of_pow_four_le {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 4 ≤ x) :
    y ≤ x ^ (1 / 4 : ℝ) := by
  calc y = (y ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
        norm_num
    _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- `θ_{1/2}/θ_0` differs from `1` by less than `3·10⁻⁶`. -/
theorem abs_binaryTheta_ratio_sub_one_lt :
    |binaryTheta (1 / 2) / binaryTheta 0 - 1| < 3 / 10 ^ 6 := by
  -- The four sums over `ℕ`.
  have hsE : Summable (fun n : ℕ ↦ thetaEvenTerm n) :=
    theta_even_summable.comp_injective Nat.cast_injective
  have hsE' : Summable (fun n : ℕ ↦ thetaEvenTerm (-((n : ℤ) + 1))) :=
    theta_even_summable.comp_injective (by
      intro a b h
      have h' : (a : ℤ) = b := by linarith
      exact_mod_cast h')
  have hsO : Summable (fun n : ℕ ↦ thetaOddTerm n) :=
    theta_odd_summable.comp_injective Nat.cast_injective
  have hsO' : Summable (fun n : ℕ ↦ thetaOddTerm (-((n : ℤ) + 1))) :=
    theta_odd_summable.comp_injective (by
      intro a b h
      have h' : (a : ℤ) = b := by linarith
      exact_mod_cast h')
  have hE1 := tsum_nat_bounds (fun n ↦ (thetaEvenTerm_pos _).le) hsE 5 (B := (1 / 2 : ℝ) ^ 25)
    (fun n ↦ by
      show thetaEvenTerm ((n + 5 : ℕ) : ℤ) ≤ _
      rw [thetaEvenTerm_natCast, ← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
  have hE2 := tsum_nat_bounds (fun n ↦ (thetaEvenTerm_pos _).le) hsE' 4 (B := (1 / 2 : ℝ) ^ 25)
    (fun n ↦ by
      show thetaEvenTerm (-(((n + 4 : ℕ) : ℤ) + 1)) ≤ _
      rw [thetaEvenTerm_neg_succ, ← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
  have hO1 := tsum_nat_bounds (fun n ↦ (thetaOddTerm_pos _).le) hsO 6 (B := (1 / 2 : ℝ) ^ 30)
    (fun n ↦ by
      show thetaOddTerm ((n + 6 : ℕ) : ℤ) ≤ _
      rw [thetaOddTerm_natCast, ← pow_add]
      have h5 : n + 6 - 1 = n + 5 := by omega
      rw [h5]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
  have hO2 := tsum_nat_bounds (fun n ↦ (thetaOddTerm_pos _).le) hsO' 4 (B := (1 / 2 : ℝ) ^ 30)
    (fun n ↦ by
      show thetaOddTerm (-(((n + 4 : ℕ) : ℤ) + 1)) ≤ _
      rw [thetaOddTerm_neg_succ, ← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
  -- The partial sums.
  have pE1 : ∑ n ∈ Finset.range 5, thetaEvenTerm n = 102529 / 65536 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, thetaEvenTerm_natCast]
    norm_num
  have pE2 : ∑ n ∈ Finset.range 4, thetaEvenTerm (-((n : ℤ) + 1)) = 36993 / 65536 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, thetaEvenTerm_neg_succ]
    norm_num
  have pO1 : ∑ n ∈ Finset.range 6, thetaOddTerm n = 2375937 / 1048576 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, thetaOddTerm_natCast]
    norm_num
  have pO2 : ∑ n ∈ Finset.range 4, thetaOddTerm (-((n : ℤ) + 1)) = 278785 / 1048576 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, thetaOddTerm_neg_succ]
    norm_num
  rw [pE1] at hE1
  rw [pE2] at hE2
  rw [pO1] at hO1
  rw [pO2] at hO2
  obtain ⟨hE1a, hE1b⟩ := hE1
  obtain ⟨hE2a, hE2b⟩ := hE2
  obtain ⟨hO1a, hO1b⟩ := hO1
  obtain ⟨hO2a, hO2b⟩ := hO2
  -- The two theta constants.
  have hTe : binaryTheta 0 =
      ∑' n : ℕ, thetaEvenTerm n + ∑' n : ℕ, thetaEvenTerm (-((n : ℤ) + 1)) := by
    rw [binaryTheta_zero, tsum_of_nat_of_neg_add_one hsE hsE']
  have hTo : (2 : ℝ) ^ (1 / 4 : ℝ) * binaryTheta (1 / 2) =
      ∑' n : ℕ, thetaOddTerm n + ∑' n : ℕ, thetaOddTerm (-((n : ℤ) + 1)) := by
    rw [← tsum_thetaOddTerm, tsum_of_nat_of_neg_add_one hsO hsO']
  -- `2^{1/4}`.
  have hxu : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 11892072 / 10 ^ 7 :=
    rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num) (by norm_num)
  have hxl : (11892071 / 10 ^ 7 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
    le_rpow_quarter_of_pow_four_le (by norm_num) (by norm_num)
  have hx : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hA := binaryTheta_zero_pos
  have hxA : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) * binaryTheta 0 := mul_pos hx hA
  have hAu : binaryTheta 0 ≤
      102529 / 65536 + 2 * (1 / 2) ^ 25 + (36993 / 65536 + 2 * (1 / 2) ^ 25) := by
    linarith
  have hAl : (102529 / 65536 + 36993 / 65536 : ℝ) ≤ binaryTheta 0 := by linarith
  have k1 : (2 : ℝ) ^ (1 / 4 : ℝ) * binaryTheta 0 ≤
      11892072 / 10 ^ 7 *
        (102529 / 65536 + 2 * (1 / 2) ^ 25 + (36993 / 65536 + 2 * (1 / 2) ^ 25)) :=
    mul_le_mul hxu hAu hA.le (by norm_num)
  have k2 : (11892071 / 10 ^ 7 : ℝ) * (102529 / 65536 + 36993 / 65536) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * binaryTheta 0 :=
    mul_le_mul hxl hAl (by norm_num) hx.le
  rw [← mul_div_mul_left (binaryTheta (1 / 2)) (binaryTheta 0) hx.ne', hTo, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hxA]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hxA]
    linarith

/-- `θ_{1/2}/θ_0` differs from `1` by less than `3·10⁻⁶`, with the sums written out. -/
theorem abs_theta_ratio_sub_one_lt :
    |(∑' u : ℤ, (2 : ℝ) ^ (-(((u : ℝ) + 1 / 2) ^ 2))) / (∑' u : ℤ, (2 : ℝ) ^ (-((u : ℝ) ^ 2))) -
        1| < 3 / 10 ^ 6 := by
  rw [theta_ratio_eq]
  exact abs_binaryTheta_ratio_sub_one_lt

end SymmetricSubgroupAsymptotics.OrderMoments
