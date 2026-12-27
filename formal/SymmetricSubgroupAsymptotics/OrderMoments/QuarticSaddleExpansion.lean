module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import SymmetricSubgroupAsymptotics.OrderMoments.QuarticSaddle

@[expose] public section

/-!
# The saddle exponent of `exp(x/2 + b x² + c x⁴)` to `O(1/L)`

Let `ρ` be the saddle of rank `r`, and let `L > 0` satisfy `4cL⁴ = r`. The function
`f(x) = P(x) - r log x` is minimal at `ρ`, and `f(ρ) ≥ f(x) + (ρ - x) f'(x)` for every `x > 0`
(`quartic_saddle_min`, `quartic_saddle_lower`). At `x* = L - b/(8cL)` the derivative is bounded,
and `|ρ - x*| = O(L⁻²)`. A Taylor expansion of `f(x*)` then gives
`f(ρ) = L/2 + bL² + r/4 - r log L - b²/(8c) + O(1/L)` (`quartic_saddle_exponent_bound`).
The variance satisfies `log(2πV(ρ)) = log(8πr) + O(1/L)` (`quartic_saddle_variance_bound`), and
`|ρ - L| = O(1/L)` (`quartic_saddle_radius_bound`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics.OrderMoments

variable {b c : ℝ}

private theorem log_one_sub_quadratic {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    |Real.log (1 - u) + u + u ^ 2 / 2| ≤ 2 * u ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |u| < 1 by rw [abs_of_nonneg hu]; linarith) 2
  norm_num [Finset.sum_range_succ, abs_of_nonneg hu] at h
  have hb : u ^ 3 / (1 - u) ≤ 2 * u ^ 3 := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - u)).mpr
    nlinarith [mul_nonneg (pow_nonneg hu 3) (show 0 ≤ 1 - 2 * u by linarith)]
  calc
    |Real.log (1 - u) + u + u ^ 2 / 2| = |u + u ^ 2 / 2 + Real.log (1-u)| := by congr 1; ring
    _ ≤ u ^ 3 / (1-u) := h
    _ ≤ 2 * u ^ 3 := hb

/-- `|log y| ≤ 2|y - 1|` for `y ≥ 1/2`. -/
theorem abs_log_le_two_mul_abs_sub_one {y : ℝ} (hy : 1 / 2 ≤ y) :
    |Real.log y| ≤ 2 * |y - 1| := by
  have hy0 : 0 < y := by linarith
  have hup := Real.log_le_sub_one_of_pos hy0
  have hlow := Real.one_sub_inv_le_log_of_pos hy0
  rcases le_total 1 y with h | h
  · have hl : 0 ≤ Real.log y := Real.log_nonneg h
    rw [abs_of_nonneg hl, abs_of_nonneg (by linarith)]
    linarith
  · have hl : Real.log y ≤ 0 := Real.log_nonpos hy0.le h
    rw [abs_of_nonpos hl, abs_of_nonpos (by linarith)]
    have hinv : y⁻¹ - 1 ≤ 2 * (1 - y) := by
      rw [inv_eq_one_div, div_sub_one hy0.ne', div_le_iff₀ hy0]
      nlinarith
    linarith

private theorem div_pow_le_div {X L : ℝ} (hX : 0 ≤ X) (hL1 : 1 ≤ L) {k : ℕ} (hk : k ≠ 0) :
    X / L ^ k ≤ X / L :=
  div_le_div_of_nonneg_left hX (by linarith) (le_self_pow₀ hL1 hk)

/-- `f(x) = P(x) - r log x` is minimal at the saddle. -/
theorem quartic_saddle_min (hb : 0 ≤ b) (hc : 0 ≤ c) {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    quarticPolynomial b c (quarticRadius b c r) - r * Real.log (quarticRadius b c r) ≤
      quarticPolynomial b c x - r * Real.log x := by
  set ρ := quarticRadius b c r
  have hρ : 0 < ρ := quarticRadius_pos hb hc r hr
  have hm : quarticMean b c ρ = r := quarticMean_quarticRadius hb hc r hr
  have hlog : Real.log (x / ρ) ≤ x / ρ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx.ne' hρ.ne'] at hlog
  have h1 : (r : ℝ) * Real.log x - r * Real.log ρ ≤ (r : ℝ) * (x / ρ - 1) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r)
  have hid : (r : ℝ) * (x / ρ - 1) = (x - ρ) * (1 / 2 + 2 * b * ρ + 4 * c * ρ ^ 3) := by
    rw [← hm]
    unfold quarticMean
    field_simp
  have hconv : 0 ≤ quarticPolynomial b c x - quarticPolynomial b c ρ -
      (x - ρ) * (1 / 2 + 2 * b * ρ + 4 * c * ρ ^ 3) := by
    have : quarticPolynomial b c x - quarticPolynomial b c ρ -
        (x - ρ) * (1 / 2 + 2 * b * ρ + 4 * c * ρ ^ 3) =
        b * (x - ρ) ^ 2 + c * ((x - ρ) ^ 2 * (x ^ 2 + 2 * ρ * x + 3 * ρ ^ 2)) := by
      unfold quarticPolynomial
      ring
    rw [this]
    positivity
  linarith

/-- The tangent-line lower bound `f(ρ) ≥ f(x) + (ρ - x) f'(x)`. -/
theorem quartic_saddle_lower (hb : 0 ≤ b) (hc : 0 ≤ c) {r : ℕ} (hr : 0 < r) {x : ℝ}
    (hx : 0 < x) :
    quarticPolynomial b c x - r * Real.log x +
        (quarticRadius b c r - x) * ((quarticMean b c x - r) / x) ≤
      quarticPolynomial b c (quarticRadius b c r) - r * Real.log (quarticRadius b c r) := by
  set ρ := quarticRadius b c r
  have hρ : 0 < ρ := quarticRadius_pos hb hc r hr
  have hlog : Real.log (ρ / x) ≤ ρ / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hρ.ne' hx.ne'] at hlog
  have h1 : (r : ℝ) * Real.log ρ - r * Real.log x ≤ (r : ℝ) * (ρ / x - 1) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r)
  have hid : (r : ℝ) * (ρ / x - 1) = (ρ - x) * (r / x) := by
    field_simp
  have hid2 : (ρ - x) * ((quarticMean b c x - r) / x) =
      (ρ - x) * (1 / 2 + 2 * b * x + 4 * c * x ^ 3) - (ρ - x) * (r / x) := by
    unfold quarticMean
    field_simp
  have hconv : 0 ≤ quarticPolynomial b c ρ - quarticPolynomial b c x -
      (ρ - x) * (1 / 2 + 2 * b * x + 4 * c * x ^ 3) := by
    have : quarticPolynomial b c ρ - quarticPolynomial b c x -
        (ρ - x) * (1 / 2 + 2 * b * x + 4 * c * x ^ 3) =
        b * (ρ - x) ^ 2 + c * ((ρ - x) ^ 2 * (ρ ^ 2 + 2 * x * ρ + 3 * x ^ 2)) := by
      unfold quarticPolynomial
      ring
    rw [this]
    positivity
  linarith

/-- `|x - ρ| ≤ |M(x) - r| / (4c x³)`. -/
theorem abs_sub_quarticRadius_le (hb : 0 ≤ b) (hc : 0 < c) {r : ℕ} (hr : 0 < r) {x : ℝ}
    (hx : 0 < x) :
    |x - quarticRadius b c r| ≤ |quarticMean b c x - r| / (4 * c * x ^ 3) := by
  set ρ := quarticRadius b c r
  have hρ : 0 < ρ := quarticRadius_pos hb hc.le r hr
  have hm : quarticMean b c ρ = r := quarticMean_quarticRadius hb hc.le r hr
  have hid : quarticMean b c x - r =
      (x - ρ) * (1 / 2 + 2 * b * (x + ρ) + 4 * c * ((x + ρ) * (x ^ 2 + ρ ^ 2))) := by
    rw [← hm]
    unfold quarticMean
    ring
  have hcube : x ^ 3 ≤ (x + ρ) * (x ^ 2 + ρ ^ 2) := by
    have : 0 ≤ x * ρ ^ 2 + ρ * x ^ 2 + ρ ^ 3 := by positivity
    nlinarith
  have hB : 4 * c * x ^ 3 ≤ 1 / 2 + 2 * b * (x + ρ) + 4 * c * ((x + ρ) * (x ^ 2 + ρ ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 4 * c)
    have h2 : 0 ≤ 1 / 2 + 2 * b * (x + ρ) := by positivity
    linarith
  rw [hid, abs_mul, le_div_iff₀ (by positivity)]
  rw [abs_of_pos (by positivity : 0 < 1 / 2 + 2 * b * (x + ρ) +
    4 * c * ((x + ρ) * (x ^ 2 + ρ ^ 2)))]
  exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)

/-- The bound `|M(x*) - r| ≤ A L` at `x* = L - b/(8cL)`. -/
def quarticDefectConstant (b c : ℝ) : ℝ :=
  1 / 2 + b / (16 * c) + b ^ 2 / (8 * c) + b ^ 4 / (1024 * c ^ 3)

/-- The constant of `quartic_saddle_exponent_bound`. -/
def quarticExponentConstant (b c : ℝ) : ℝ :=
  4 * quarticDefectConstant b c ^ 2 / c + b / (16 * c) + 5 * b ^ 3 / (128 * c ^ 2) +
    b ^ 4 / (4096 * c ^ 3)

/-- The constant of `quartic_saddle_radius_bound`. -/
def quarticRadiusConstant (b c : ℝ) : ℝ :=
  2 * quarticDefectConstant b c / c + b / (8 * c)

private theorem quarticDefectConstant_nonneg (hb : 0 ≤ b) (hc : 0 < c) :
    0 ≤ quarticDefectConstant b c := by
  unfold quarticDefectConstant
  positivity

/-- The approximate saddle `x* = L - b/(8cL)`: it lies in `[L/2, L]`, `|M(x*) - r| ≤ AL`, and
`|x* - ρ| ≤ 2A/(cL²)`. -/
private theorem approximate_saddle (hb : 0 ≤ b) (hc : 0 < c) (r : ℕ) (hr : 0 < r) {L : ℝ}
    (hL : 4 * c * L ^ 4 = r) (hL1 : 1 ≤ L) (hLb : b ≤ 4 * c * L ^ 2) :
    L / 2 ≤ L - b / (8 * c * L) ∧ 0 ≤ b / (8 * c * L) ∧
      |quarticMean b c (L - b / (8 * c * L)) - r| ≤ quarticDefectConstant b c * L ∧
      |(L - b / (8 * c * L)) - quarticRadius b c r| ≤
        2 * quarticDefectConstant b c / (c * L ^ 2) := by
  set δ := b / (8 * c * L) with hδdef
  set x := L - δ
  set A := quarticDefectConstant b c
  have hA : 0 ≤ A := quarticDefectConstant_nonneg hb hc
  have hLpos : 0 < L := by linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hδL : δ ≤ L / 2 := by
    rw [hδdef, div_le_iff₀ (by positivity)]
    nlinarith
  have hx : L / 2 ≤ x := by simp only [x]; linarith
  have hxpos : 0 < x := by linarith
  have hdef : quarticMean b c x - r = L / 2 - (b / (16 * c)) / L - b ^ 2 / (8 * c) +
      (b ^ 4 / (1024 * c ^ 3)) / L ^ 4 := by
    rw [← hL]
    simp only [x, δ, quarticMean]
    field_simp
    ring
  have hdefabs : |quarticMean b c x - r| ≤ A * L := by
    rw [hdef]
    have hp0 : 0 ≤ (b / (16 * c)) / L := by positivity
    have hq0 : 0 ≤ b ^ 2 / (8 * c) := by positivity
    have hs0 : 0 ≤ (b ^ 4 / (1024 * c ^ 3)) / L ^ 4 := by positivity
    have hp : (b / (16 * c)) / L ≤ (b / (16 * c)) * L := by
      calc (b / (16 * c)) / L ≤ b / (16 * c) := div_le_self (by positivity) hL1
        _ ≤ (b / (16 * c)) * L := le_mul_of_one_le_right (by positivity) hL1
    have hq : b ^ 2 / (8 * c) ≤ b ^ 2 / (8 * c) * L := le_mul_of_one_le_right hq0 hL1
    have hs : (b ^ 4 / (1024 * c ^ 3)) / L ^ 4 ≤ (b ^ 4 / (1024 * c ^ 3)) * L := by
      calc (b ^ 4 / (1024 * c ^ 3)) / L ^ 4 ≤ b ^ 4 / (1024 * c ^ 3) :=
            div_le_self (by positivity) (one_le_pow₀ hL1)
        _ ≤ (b ^ 4 / (1024 * c ^ 3)) * L := le_mul_of_one_le_right (by positivity) hL1
    have hA : A * L = L / 2 + (b / (16 * c)) * L + b ^ 2 / (8 * c) * L +
        (b ^ 4 / (1024 * c ^ 3)) * L := by
      simp only [A, quarticDefectConstant]
      ring
    rw [hA, abs_le]
    constructor <;> linarith
  have hrad := abs_sub_quarticRadius_le hb hc hr hxpos
  have hx3 : L ^ 3 / 8 ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hx 3
    calc L ^ 3 / 8 = (L / 2) ^ 3 := by ring
      _ ≤ x ^ 3 := this
  have hrad' : |x - quarticRadius b c r| ≤ 2 * A / (c * L ^ 2) := by
    calc |x - quarticRadius b c r| ≤ |quarticMean b c x - r| / (4 * c * x ^ 3) := hrad
      _ ≤ (A * L) / (4 * c * (L ^ 3 / 8)) := by
        apply div_le_div₀ (mul_nonneg hA hLpos.le) hdefabs (by positivity)
        exact mul_le_mul_of_nonneg_left hx3 (by positivity)
      _ = 2 * A / (c * L ^ 2) := by
        field_simp
        ring
  exact ⟨hx, hδ0, hdefabs, hrad'⟩

/-- `|ρ - L| = O(1/L)`. -/
theorem quartic_saddle_radius_bound (hb : 0 ≤ b) (hc : 0 < c) (r : ℕ) (hr : 0 < r) {L : ℝ}
    (hL : 4 * c * L ^ 4 = r) (hL1 : 1 ≤ L) (hLb : b ≤ 4 * c * L ^ 2) :
    |quarticRadius b c r - L| ≤ quarticRadiusConstant b c / L := by
  obtain ⟨_, hδ0, _, hrad⟩ := approximate_saddle hb hc r hr hL hL1 hLb
  have hLpos : 0 < L := by linarith
  have hA := quarticDefectConstant_nonneg hb hc
  have h1 : 2 * quarticDefectConstant b c / (c * L ^ 2) ≤
      (2 * quarticDefectConstant b c / c) / L := by
    rw [show 2 * quarticDefectConstant b c / (c * L ^ 2) =
      (2 * quarticDefectConstant b c / c) / L ^ 2 by field_simp]
    exact div_pow_le_div (by positivity) hL1 (by norm_num)
  have h2 : b / (8 * c * L) = (b / (8 * c)) / L := by field_simp
  have htri : |quarticRadius b c r - L| ≤
      |(L - b / (8 * c * L)) - quarticRadius b c r| + b / (8 * c * L) := by
    have := abs_sub_le (quarticRadius b c r) (L - b / (8 * c * L)) L
    rw [abs_sub_comm (quarticRadius b c r) (L - b / (8 * c * L))] at this
    have hL' : |L - b / (8 * c * L) - L| = b / (8 * c * L) := by
      rw [show L - b / (8 * c * L) - L = -(b / (8 * c * L)) by ring, abs_neg,
        abs_of_nonneg hδ0]
    linarith
  unfold quarticRadiusConstant
  rw [add_div]
  linarith

/-- `f(ρ) = L/2 + bL² + r/4 - r log L - b²/(8c) + O(1/L)`. -/
theorem quartic_saddle_exponent_bound (hb : 0 ≤ b) (hc : 0 < c) (r : ℕ) (hr : 0 < r) {L : ℝ}
    (hL : 4 * c * L ^ 4 = r) (hL1 : 1 ≤ L) (hLb : b ≤ 4 * c * L ^ 2) :
    |quarticPolynomial b c (quarticRadius b c r) - r * Real.log (quarticRadius b c r) -
        (L / 2 + b * L ^ 2 + r / 4 - r * Real.log L - b ^ 2 / (8 * c))| ≤
      quarticExponentConstant b c / L := by
  obtain ⟨hx, hδ0, hdefabs, hrad⟩ := approximate_saddle hb hc r hr hL hL1 hLb
  set δ := b / (8 * c * L) with hδdef
  set x := L - δ
  set A := quarticDefectConstant b c
  set ρ := quarticRadius b c r
  have hLpos : 0 < L := by linarith
  have hxpos : 0 < x := by linarith
  have hA : 0 ≤ A := quarticDefectConstant_nonneg hb hc
  -- the sandwich
  have hmin := quartic_saddle_min hb hc.le hr hxpos
  have hlow := quartic_saddle_lower hb hc.le hr hxpos
  have hsand : |(quarticPolynomial b c ρ - r * Real.log ρ) -
      (quarticPolynomial b c x - r * Real.log x)| ≤ 4 * A ^ 2 / (c * L ^ 2) := by
    have hprod : |(ρ - x) * ((quarticMean b c x - r) / x)| ≤ 4 * A ^ 2 / (c * L ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos hxpos, abs_sub_comm]
      calc
        _ ≤ (2 * A / (c * L ^ 2)) * ((A * L) / (L / 2)) := by
          apply mul_le_mul hrad _ (by positivity) (by positivity)
          exact div_le_div₀ (mul_nonneg hA hLpos.le) hdefabs (by positivity) hx
        _ = 4 * A ^ 2 / (c * L ^ 2) := by
          field_simp
          ring
    rw [abs_le]
    have := neg_abs_le ((ρ - x) * ((quarticMean b c x - r) / x))
    constructor <;> linarith
  -- the Taylor expansion at `x*`
  set u := b / (8 * c * L ^ 2) with hudef
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    rw [hudef, div_le_iff₀ (by positivity)]
    nlinarith
  have hxu : x = L * (1 - u) := by
    simp only [x, δ, u]
    field_simp
  have hlogx : Real.log x = Real.log L + Real.log (1 - u) := by
    rw [hxu, Real.log_mul hLpos.ne' (by linarith)]
  have hpoly : quarticPolynomial b c x - (L / 2 + b * L ^ 2 + r / 4) + r * (u + u ^ 2 / 2) +
      b ^ 2 / (8 * c) =
      -((b / (16 * c)) / L) + (b ^ 3 / (64 * c ^ 2)) / L ^ 2 -
        (b ^ 3 / (128 * c ^ 2)) / L ^ 2 + (b ^ 4 / (4096 * c ^ 3)) / L ^ 4 := by
    rw [← hL]
    simp only [x, δ, u, quarticPolynomial]
    field_simp
    ring
  have hkey : (quarticPolynomial b c x - r * Real.log x) -
      (L / 2 + b * L ^ 2 + r / 4 - r * Real.log L - b ^ 2 / (8 * c)) =
      (-((b / (16 * c)) / L) + (b ^ 3 / (64 * c ^ 2)) / L ^ 2 -
        (b ^ 3 / (128 * c ^ 2)) / L ^ 2 + (b ^ 4 / (4096 * c ^ 3)) / L ^ 4) -
        r * (Real.log (1 - u) + u + u ^ 2 / 2) := by
    rw [hlogx]
    linear_combination hpoly
  have hlogu := log_one_sub_quadratic hu0 hu1
  have hrE : (r : ℝ) * (2 * u ^ 3) = (b ^ 3 / (64 * c ^ 2)) / L ^ 2 := by
    rw [← hL]
    simp only [u]
    field_simp
    ring
  have hrlog : |(r : ℝ) * (Real.log (1 - u) + u + u ^ 2 / 2)| ≤
      (b ^ 3 / (64 * c ^ 2)) / L ^ 2 := by
    rw [abs_mul, Nat.abs_cast, ← hrE]
    exact mul_le_mul_of_nonneg_left hlogu (Nat.cast_nonneg r)
  have hT : |(quarticPolynomial b c x - r * Real.log x) -
      (L / 2 + b * L ^ 2 + r / 4 - r * Real.log L - b ^ 2 / (8 * c))| ≤
      (b / (16 * c)) / L + (b ^ 3 / (64 * c ^ 2)) / L ^ 2 + (b ^ 3 / (128 * c ^ 2)) / L ^ 2 +
        (b ^ 4 / (4096 * c ^ 3)) / L ^ 4 + (b ^ 3 / (64 * c ^ 2)) / L ^ 2 := by
    rw [hkey]
    have h1 : 0 ≤ (b / (16 * c)) / L := by positivity
    have h2 : 0 ≤ (b ^ 3 / (64 * c ^ 2)) / L ^ 2 := by positivity
    have h3 : 0 ≤ (b ^ 3 / (128 * c ^ 2)) / L ^ 2 := by positivity
    have h4 : 0 ≤ (b ^ 4 / (4096 * c ^ 3)) / L ^ 4 := by positivity
    rw [abs_le] at hrlog ⊢
    constructor <;> linarith [hrlog.1, hrlog.2]
  -- collect the powers of `1/L`
  have e1 := div_pow_le_div (X := b ^ 3 / (64 * c ^ 2)) (by positivity) hL1
    (show (2 : ℕ) ≠ 0 by norm_num)
  have e2 := div_pow_le_div (X := b ^ 3 / (128 * c ^ 2)) (by positivity) hL1
    (show (2 : ℕ) ≠ 0 by norm_num)
  have e3 := div_pow_le_div (X := b ^ 4 / (4096 * c ^ 3)) (by positivity) hL1
    (show (4 : ℕ) ≠ 0 by norm_num)
  have e4 := div_pow_le_div (X := 4 * A ^ 2 / c) (by positivity) hL1
    (show (2 : ℕ) ≠ 0 by norm_num)
  have e4' : 4 * A ^ 2 / (c * L ^ 2) = (4 * A ^ 2 / c) / L ^ 2 := by field_simp
  have hsum : quarticExponentConstant b c / L =
      (4 * A ^ 2 / c) / L + (b / (16 * c)) / L +
        ((b ^ 3 / (64 * c ^ 2)) / L + (b ^ 3 / (128 * c ^ 2)) / L +
          (b ^ 3 / (64 * c ^ 2)) / L) + (b ^ 4 / (4096 * c ^ 3)) / L := by
    simp only [quarticExponentConstant, A]
    field_simp
    ring
  rw [hsum]
  have htri := abs_sub_le (quarticPolynomial b c ρ - r * Real.log ρ)
    (quarticPolynomial b c x - r * Real.log x)
    (L / 2 + b * L ^ 2 + r / 4 - r * Real.log L - b ^ 2 / (8 * c))
  linarith

/-- `log(2πV(ρ)) = log(8πr) + O(1/L)`. -/
theorem quartic_saddle_variance_bound (hb : 0 ≤ b) (hc : 0 < c) (r : ℕ) (hr : 0 < r) {L : ℝ}
    (hL : 4 * c * L ^ 4 = r) (hL1 : 1 ≤ L) (hLv : 3 / 2 + 4 * b ≤ 8 * c * L ^ 2) :
    |Real.log (2 * Real.pi * quarticVariance b c (quarticRadius b c r)) -
        Real.log (8 * Real.pi * r)| ≤ ((3 / 2 + 4 * b) / (8 * c)) / L := by
  set ρ := quarticRadius b c r
  have hρ : 0 < ρ := quarticRadius_pos hb hc.le r hr
  have hm : quarticMean b c ρ = r := quarticMean_quarticRadius hb hc.le r hr
  have hLpos : 0 < L := by linarith
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hV : quarticVariance b c ρ = 4 * r - (3 * ρ / 2 + 4 * b * ρ ^ 2) := by
    rw [← hm]
    unfold quarticVariance quarticMean
    ring
  have hρL : ρ ≤ L := by
    have h4 : ρ ^ 4 ≤ L ^ 4 := by
      have : 4 * c * ρ ^ 4 ≤ 4 * c * L ^ 4 := by
        rw [hL, ← hm]
        unfold quarticMean
        have : 0 ≤ ρ / 2 + 2 * b * ρ ^ 2 := by positivity
        linarith
      exact le_of_mul_le_mul_left this (by positivity)
    exact le_of_pow_le_pow_left₀ (by norm_num) hLpos.le h4
  set w := (3 * ρ / 2 + 4 * b * ρ ^ 2) / (4 * r) with hwdef
  have hw0 : 0 ≤ w := by positivity
  have hwL : w ≤ ((3 / 2 + 4 * b) / (16 * c)) / L ^ 2 := by
    rw [hwdef, ← hL]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hρ2 : ρ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hρ.le hρL 2
    have hLL : L ≤ L ^ 2 := by nlinarith
    have h1 : 3 * ρ / 2 + 4 * b * ρ ^ 2 ≤ (3 / 2 + 4 * b) * L ^ 2 := by
      have := mul_le_mul_of_nonneg_left hρ2 (by positivity : 0 ≤ 4 * b)
      nlinarith
    calc (3 * ρ / 2 + 4 * b * ρ ^ 2) * L ^ 2 ≤ ((3 / 2 + 4 * b) * L ^ 2) * L ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (3 / 2 + 4 * b) / (16 * c) * (4 * (4 * c * L ^ 4)) := by
        field_simp
        ring
  have hw12 : w ≤ 1 / 2 := by
    refine hwL.trans ?_
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have hratio : 2 * Real.pi * quarticVariance b c ρ / (8 * Real.pi * r) = 1 - w := by
    rw [hV, hwdef]
    field_simp
    ring
  have hVpos : 0 < quarticVariance b c ρ := quarticVariance_pos hb hc.le hρ
  rw [← Real.log_div (by positivity) (by positivity), hratio]
  have hlog := abs_log_le_two_mul_abs_sub_one (y := 1 - w) (by linarith)
  rw [show 1 - w - 1 = -w by ring, abs_neg, abs_of_nonneg hw0] at hlog
  have hfin : 2 * (((3 / 2 + 4 * b) / (16 * c)) / L ^ 2) ≤ ((3 / 2 + 4 * b) / (8 * c)) / L := by
    rw [show 2 * (((3 / 2 + 4 * b) / (16 * c)) / L ^ 2) = ((3 / 2 + 4 * b) / (8 * c)) / L ^ 2 by
      field_simp; ring]
    exact div_pow_le_div (by positivity) hL1 (by norm_num)
  linarith

end SymmetricSubgroupAsymptotics.OrderMoments
