module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import SymmetricSubgroupAsymptotics.Counting.CriticalProfileMoments
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedBenchmark

@[expose] public section

/-!
# The critical profile weights with the order factor

Weight a critical profile `p` by `w(p) 2^{s t}`, where `w(p)` is its weight and
`t = d8 + e8`. These weights sum to the coefficient of `x^R` in
`exp(x/2 + (1/24 + 2^s/8) x² + 2^s x⁴/384)` (`orderProfileSum_eq`).

The noncanonical model subgroups add the factor `2^{-(c2/2 + v4 + e8)}`. That sum is at most
`A 2^{-3R/16}` times the full sum (`perturbedOrderCoefficient_le`). The proof compares a Cauchy
bound at the radius `x`, with `x⁴ = 768 k / 2^s` and `k = ⌊R/4⌋`, against the single profile with
`k` orbits with action `2^{1+4}_+`, using Stirling's bound `k! ≤ e √k (k/e)^k`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-! ### The weighted profile identity -/

private theorem mem_profileIndices' (r : ℕ) (i : CriticalProfiles.ProfileIndex) :
    i ∈ CriticalProfiles.profileIndices r ↔
      i.1.1.1 ≤ r ∧ i.1.1.2 ≤ r ∧ i.1.2 ≤ r ∧ i.2 ≤ i.1.1.2 := by
  simp [CriticalProfiles.profileIndices]
  omega

private theorem profileOfIndex_injOn (r : ℕ) :
    Set.InjOn CriticalProfiles.profileOfIndex
      (CriticalProfiles.profileIndices r : Set CriticalProfiles.ProfileIndex) := by
  intro i hi j hj hij
  have hi' := (mem_profileIndices' r i).mp hi
  have hj' := (mem_profileIndices' r j).mp hj
  have ha := congrArg CriticalProfile.c2 hij
  have hv := congrArg CriticalProfile.v4 hij
  have hb := congrArg CriticalProfile.d8 hij
  have he := congrArg CriticalProfile.e8 hij
  dsimp [CriticalProfiles.profileOfIndex] at ha hv hb he
  have hk : i.1.1.2 = j.1.1.2 := by omega
  exact Sigma.ext (Prod.ext (Prod.ext ha hk) he) (by simpa using hv)

private theorem orderWeight_split_term (s a v k e : ℕ) (hv : v ≤ k) :
    (CriticalProfile.weight ⟨a, v, k - v, e⟩ : ℚ) * 2 ^ (s * ((k - v) + e)) =
      (1 / 2) ^ a / a.factorial * ((1 / 24) ^ v / v.factorial *
        ((2 ^ s / 8) ^ (k - v) / (k - v).factorial)) * ((2 ^ s / 384) ^ e / e.factorial) := by
  rw [mul_add, pow_add, pow_mul, pow_mul]
  simp only [CriticalProfile.weight, div_pow, one_pow]
  field_simp

private theorem orderWeight_split_sum (s a k e : ℕ) :
    ∑ v ∈ Finset.range (k + 1),
        (CriticalProfile.weight ⟨a, v, k - v, e⟩ : ℚ) * 2 ^ (s * ((k - v) + e)) =
      quarticTerm (1 / 2) (1 / 24 + 2 ^ s / 8) (2 ^ s / 384) a k e := by
  rw [Finset.sum_congr rfl (fun v hv => orderWeight_split_term s a v k e
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv))), ← Finset.sum_mul, ← Finset.mul_sum,
    factorial_binomial_convolution]
  rfl

/-- The profile weights with the order factor `2^{s t}` sum to the weighted critical
coefficient. -/
theorem orderProfileSum_eq (s r : ℕ) :
    ∑ p ∈ criticalProfiles r, (p.weight : ℚ) * 2 ^ (s * p.kernelRank) =
      weightedCriticalCoefficient s r := by
  unfold criticalProfiles
  rw [Finset.sum_filter, Finset.sum_image (profileOfIndex_injOn r)]
  unfold CriticalProfiles.profileIndices
  simp only [Finset.product_eq_sprod]
  rw [Finset.sum_sigma, Finset.sum_product]
  simp_rw [Finset.sum_product]
  unfold weightedCriticalCoefficient quarticCoefficient quarticSummand
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = ∑ v ∈ Finset.range (k + 1), if a + 2 * k + 4 * e = r then
          (CriticalProfile.weight ⟨a, v, k - v, e⟩ : ℚ) * 2 ^ (s * ((k - v) + e)) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      have hvk : v ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      have hrank : CriticalProfile.rank ⟨a, v, k - v, e⟩ = a + 2 * k + 4 * e := by
        dsimp [CriticalProfile.rank]
        omega
      simp only [CriticalProfiles.profileOfIndex, hrank, CriticalProfile.kernelRank]
    _ = _ := by rw [Finset.sum_ite_irrel, orderWeight_split_sum, Finset.sum_const_zero]

/-- The weight of a profile with the order factor `2^{s t}`. -/
def orderProfileWeight (s : ℕ) (p : CriticalProfile) : ℝ :=
  (p.weight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank)

theorem orderProfileWeight_nonneg (s : ℕ) (p : CriticalProfile) : 0 ≤ orderProfileWeight s p := by
  unfold orderProfileWeight CriticalProfile.weight
  positivity

/-- The sum of the weights `w(p) 2^{s t}` over the profiles of rank `r`. -/
def orderProfileCoefficient (s r : ℕ) : ℝ :=
  ∑ p ∈ criticalProfiles r, orderProfileWeight s p

theorem orderProfileCoefficient_eq (s r : ℕ) :
    orderProfileCoefficient s r = (weightedCriticalCoefficient s r : ℝ) := by
  rw [← orderProfileSum_eq]
  unfold orderProfileCoefficient orderProfileWeight
  push_cast
  rfl

/-- The sum with the factor `2^{-(c2/2 + v4 + e8)}` of the noncanonical model subgroups. -/
def perturbedOrderCoefficient (s r : ℕ) : ℝ :=
  ∑ p ∈ criticalProfiles r, orderProfileWeight s p * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))

theorem perturbedOrderCoefficient_nonneg (s r : ℕ) : 0 ≤ perturbedOrderCoefficient s r :=
  Finset.sum_nonneg fun p _ => mul_nonneg (orderProfileWeight_nonneg s p) (by positivity)

theorem perturbedOrderCoefficient_le_coefficient (s r : ℕ) :
    perturbedOrderCoefficient s r ≤ orderProfileCoefficient s r := by
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_of_le_one_right (orderProfileWeight_nonneg s p)
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  have : (0 : ℝ) ≤ (p.c2 : ℝ) / 2 + p.v4 + p.e8 := by positivity
  linarith

/-! ### A Cauchy bound -/

private def profileOfBox (i : (ℕ × ℕ) × (ℕ × ℕ)) : CriticalProfile :=
  ⟨i.1.1, i.1.2, i.2.1, i.2.2⟩

private theorem profileOfBox_injective : Function.Injective profileOfBox := by
  rintro ⟨⟨a, v⟩, b, d⟩ ⟨⟨a', v'⟩, b', d'⟩ h
  simp only [profileOfBox, CriticalProfile.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The four-colour exponential majorant of a profile sum. -/
theorem profile_sum_le_exp (r : ℕ) {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) :
    ∑ p ∈ criticalProfiles r, α ^ p.c2 / (p.c2.factorial : ℝ) *
        (β ^ p.v4 / (p.v4.factorial : ℝ)) * (γ ^ p.d8 / (p.d8.factorial : ℝ)) *
          (δ ^ p.e8 / (p.e8.factorial : ℝ)) ≤
      Real.exp (α + β + γ + δ) := by
  set B := (Finset.range (r + 1) ×ˢ Finset.range (r + 1)) ×ˢ
    (Finset.range (r + 1) ×ˢ Finset.range (r + 1))
  have hsub : criticalProfiles r ⊆ B.image profileOfBox := by
    intro p hp
    have hr := (mem_criticalProfiles r p).mp hp
    refine Finset.mem_image.mpr ⟨((p.c2, p.v4), (p.d8, p.e8)), ?_, rfl⟩
    simp only [B, Finset.mem_product, Finset.mem_range]
    unfold CriticalProfile.rank at hr
    omega
  calc
    _ ≤ ∑ p ∈ B.image profileOfBox, α ^ p.c2 / (p.c2.factorial : ℝ) *
        (β ^ p.v4 / (p.v4.factorial : ℝ)) * (γ ^ p.d8 / (p.d8.factorial : ℝ)) *
          (δ ^ p.e8 / (p.e8.factorial : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = (∑ a ∈ Finset.range (r + 1), α ^ a / (a.factorial : ℝ)) *
        (∑ v ∈ Finset.range (r + 1), β ^ v / (v.factorial : ℝ)) *
        (∑ b ∈ Finset.range (r + 1), γ ^ b / (b.factorial : ℝ)) *
        (∑ d ∈ Finset.range (r + 1), δ ^ d / (d.factorial : ℝ)) := by
      rw [Finset.sum_image (fun x _ y _ h => profileOfBox_injective h)]
      simp only [B, Finset.sum_product, profileOfBox]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ Real.exp α * Real.exp β * Real.exp γ * Real.exp δ := by
      gcongr
      · exact Real.sum_le_exp_of_nonneg hα _
      · exact Real.sum_le_exp_of_nonneg hβ _
      · exact Real.sum_le_exp_of_nonneg hγ _
      · exact Real.sum_le_exp_of_nonneg hδ _
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]

private theorem gap_factor (p : CriticalProfile) :
    (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) =
      (Real.sqrt 2)⁻¹ ^ p.c2 * (2 : ℝ)⁻¹ ^ p.v4 * (2 : ℝ)⁻¹ ^ p.e8 := by
  rw [show -((p.c2 : ℝ) / 2 + p.v4 + p.e8) =
    (-1 / 2 : ℝ) * p.c2 + (-(p.v4 : ℝ)) + (-(p.e8 : ℝ)) by ring]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Real.rpow_natCast, inv_pow]
  congr 2
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  simp only [inv_pow]

private theorem perturbed_term_eq (s : ℕ) (x : ℝ) (p : CriticalProfile) :
    orderProfileWeight s p * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) * x ^ p.rank =
      (x / (2 * Real.sqrt 2)) ^ p.c2 / (p.c2.factorial : ℝ) *
        ((x ^ 2 / 48) ^ p.v4 / (p.v4.factorial : ℝ)) *
        ((2 ^ s * x ^ 2 / 8) ^ p.d8 / (p.d8.factorial : ℝ)) *
        ((2 ^ s * x ^ 4 / 768) ^ p.e8 / (p.e8.factorial : ℝ)) := by
  rw [gap_factor]
  unfold orderProfileWeight CriticalProfile.weight CriticalProfile.rank CriticalProfile.kernelRank
  push_cast
  simp only [mul_add, pow_add, pow_mul, div_pow, mul_pow, inv_pow]
  have h48 : (48 : ℝ) ^ p.v4 = 24 ^ p.v4 * 2 ^ p.v4 := by rw [← mul_pow]; norm_num
  have h768 : (768 : ℝ) ^ p.e8 = 384 ^ p.e8 * 2 ^ p.e8 := by rw [← mul_pow]; norm_num
  rw [h48, h768]
  field_simp

/-- The Cauchy bound for the perturbed sum. -/
theorem perturbedOrderCoefficient_mul_pow_le_exp (s r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    perturbedOrderCoefficient s r * x ^ r ≤
      Real.exp (x / (2 * Real.sqrt 2) + x ^ 2 / 48 + 2 ^ s * x ^ 2 / 8 +
        2 ^ s * x ^ 4 / 768) := by
  unfold perturbedOrderCoefficient
  rw [Finset.sum_mul]
  calc
    _ = ∑ p ∈ criticalProfiles r, (x / (2 * Real.sqrt 2)) ^ p.c2 / (p.c2.factorial : ℝ) *
        ((x ^ 2 / 48) ^ p.v4 / (p.v4.factorial : ℝ)) *
        ((2 ^ s * x ^ 2 / 8) ^ p.d8 / (p.d8.factorial : ℝ)) *
        ((2 ^ s * x ^ 4 / 768) ^ p.e8 / (p.e8.factorial : ℝ)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← (mem_criticalProfiles r p).mp hp]
      exact perturbed_term_eq s x p
    _ ≤ _ := profile_sum_le_exp r (by positivity) (by positivity) (by positivity) (by positivity)

/-! ### A lower bound from one profile -/

/-- The single profile with `⌊r/4⌋` orbits with action `2^{1+4}_+`. -/
theorem orderProfileCoefficient_ge (s r : ℕ) :
    ((2 : ℝ) ^ s / 384) ^ (r / 4) / ((r / 4).factorial : ℝ) / 48 ≤
      orderProfileCoefficient s r := by
  set p0 : CriticalProfile := ⟨r % 4, 0, 0, r / 4⟩
  have hp0 : p0 ∈ criticalProfiles r := by
    rw [mem_criticalProfiles]
    simp only [p0, CriticalProfile.rank]
    omega
  have hρ : 2 ^ (r % 4) * (r % 4).factorial ≤ 48 := by
    have h := Nat.mod_lt r (by norm_num : 4 > 0)
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r % 4 := ⟨_, rfl⟩
    rw [← hρ] at h ⊢
    interval_cases ρ <;> decide
  have hρ' : (2 : ℝ) ^ (r % 4) * ((r % 4).factorial : ℝ) ≤ 48 := by exact_mod_cast hρ
  have hw : orderProfileWeight s p0 =
      ((2 : ℝ) ^ s) ^ (r / 4) / ((2 : ℝ) ^ (r % 4) * ((r % 4).factorial : ℝ) *
        ((384 : ℝ) ^ (r / 4) * ((r / 4).factorial : ℝ))) := by
    unfold orderProfileWeight CriticalProfile.weight CriticalProfile.kernelRank
    simp only [p0, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add]
    push_cast
    rw [pow_mul]
    field_simp
  calc
    _ = ((2 : ℝ) ^ s) ^ (r / 4) / (48 * ((384 : ℝ) ^ (r / 4) * ((r / 4).factorial : ℝ))) := by
      rw [div_pow]
      field_simp
    _ ≤ orderProfileWeight s p0 := by
      rw [hw]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hρ' (by positivity)
    _ ≤ _ := Finset.single_le_sum (f := orderProfileWeight s)
      (fun p _ => orderProfileWeight_nonneg s p) hp0

/-! ### Elementary analytic bounds -/

/-- Stirling's upper bound `k! ≤ e √k (k/e)^k`, in the form `e^k k! ≤ e √k k^k`. -/
theorem exp_mul_factorial_le (k : ℕ) (hk : 1 ≤ k) :
    Real.exp k * (k.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt k * (k : ℝ) ^ k := by
  have h : Stirling.stirlingSeq k ≤ Real.exp 1 / Real.sqrt 2 := by
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le (k - 1))
    simpa [Function.comp, Nat.sub_add_cancel hk] using this
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  unfold Stirling.stirlingSeq at h
  rw [div_le_iff₀ hpos] at h
  have hsq : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt k :=
    Real.sqrt_mul (by norm_num) _
  rw [hsq] at h
  have hs2 : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hek : Real.exp (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k = (k : ℝ) ^ k := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
    field_simp
  calc
    Real.exp k * (k.factorial : ℝ) ≤ Real.exp k * (Real.exp 1 / Real.sqrt 2 *
        (Real.sqrt 2 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp 1 * Real.sqrt k * (Real.exp k * ((k : ℝ) / Real.exp 1) ^ k) := by
      field_simp
    _ = _ := by rw [hek]

/-- `exp(K √k) √k ≤ exp(2 (K+1)²) exp(k/8)`. -/
theorem exp_mul_sqrt_le (K k : ℝ) (hK : 0 ≤ K) (hk : 0 ≤ k) :
    Real.exp (K * Real.sqrt k) * Real.sqrt k ≤
      Real.exp (2 * (K + 1) ^ 2) * Real.exp (k / 8) := by
  have hs := Real.sqrt_nonneg k
  have hsq := Real.sq_sqrt hk
  have h1 : Real.sqrt k ≤ Real.exp (Real.sqrt k) := by
    linarith [Real.add_one_le_exp (Real.sqrt k)]
  calc
    _ ≤ Real.exp (K * Real.sqrt k) * Real.exp (Real.sqrt k) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp ((K + 1) * Real.sqrt k) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (2 * (K + 1) ^ 2 + k / 8) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ((K + 1) - Real.sqrt k / 4)]
    _ = _ := Real.exp_add _ _

/-- `exp(k/8) ≤ 2^{k/4}`, since `log 2 > 1/2`. -/
theorem exp_div_eight_le (k : ℝ) (hk : 0 ≤ k) : Real.exp (k / 8) ≤ (2 : ℝ) ^ (k / 4) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have := Real.log_two_gt_d9
  nlinarith

/-! ### The perturbed ratio -/

/-- The analytic core: a Cauchy bound at the radius `x`, with `x⁴ = 2k/γ`, against the lower
bound `γ^k / (48 k!)`. -/
theorem cauchy_against_single_term {P C γ B c m : ℝ} {k ρ : ℕ} (hP0 : 0 ≤ P) (hγ : 0 < γ)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hc2 : c ^ 2 = 2 / γ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hmc : m ≤ Real.sqrt c) (hk1 : 1 ≤ k) (hρ : ρ ≤ 3)
    (hcauchy : ∀ x : ℝ, 0 ≤ x →
      P * x ^ (4 * k + ρ) ≤ Real.exp (x / (2 * Real.sqrt 2) + B * x ^ 2 + γ * x ^ 4 / 2))
    (hlow : γ ^ k / (k.factorial : ℝ) / 48 ≤ C) :
    P ≤ 48 * Real.exp 1 / m ^ 3 * Real.exp 1 * Real.exp (2 * ((1 + B) * c + 1) ^ 2) *
      (2 : ℝ) ^ (-(3 * (k : ℝ)) / 4) * C := by
  set K := (1 + B) * c
  have hK : 0 ≤ K := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨y, hy_eq⟩ : ∃ y : ℝ, y = c * Real.sqrt k := ⟨_, rfl⟩
  have hy : 0 ≤ y := by rw [hy_eq]; positivity
  obtain ⟨x, hx_eq⟩ : ∃ x : ℝ, x = Real.sqrt y := ⟨_, rfl⟩
  have hx : 0 ≤ x := by rw [hx_eq]; exact Real.sqrt_nonneg _
  have hx2 : x ^ 2 = y := by rw [hx_eq]; exact Real.sq_sqrt hy
  have hy2 : y ^ 2 = 2 * k / γ := by
    rw [hy_eq, mul_pow, hc2, Real.sq_sqrt hk0.le]
    ring
  have hx4 : x ^ 4 = 2 * k / γ := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2, hy2]
  have hxm : m ≤ x := by
    have hsk : 1 ≤ Real.sqrt (k : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hk1)
    have hcy : c ≤ y := by rw [hy_eq]; exact le_mul_of_one_le_right hc hsk
    rw [hx_eq]
    exact hmc.trans (Real.sqrt_le_sqrt hcy)
  have hxρ : m ^ 3 ≤ x ^ ρ :=
    (pow_le_pow_of_le_one hm.le hm1 hρ).trans (pow_le_pow_left₀ hm.le hxm ρ)
  -- the exponent at `x`
  have hexp : x / (2 * Real.sqrt 2) + B * x ^ 2 + γ * x ^ 4 / 2 ≤ 1 + K * Real.sqrt k + k := by
    have hxy : x ≤ 1 + y := by
      rcases le_or_gt y 1 with h | h
      · have : x ≤ 1 := by rw [hx_eq]; exact Real.sqrt_le_one.mpr h
        linarith
      · have : x ≤ y := by rw [hx_eq]; exact (Real.sqrt_le_left hy).mpr (by nlinarith)
        linarith
    have hs2 : 1 ≤ 2 * Real.sqrt 2 := by
      have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith
    have hlin : x / (2 * Real.sqrt 2) ≤ x := div_le_self hx hs2
    have hquart : γ * x ^ 4 / 2 = k := by
      rw [hx4]
      field_simp
    have hKy : K * Real.sqrt k = (1 + B) * y := by rw [hy_eq]; ring
    rw [hx2, hquart, hKy]
    nlinarith
  have hP : P * x ^ (4 * k + ρ) ≤ Real.exp 1 * Real.exp (K * Real.sqrt k) * Real.exp k := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact (hcauchy x hx).trans (Real.exp_le_exp.mpr hexp)
  obtain ⟨Q, hQ_eq⟩ : ∃ Q : ℝ, Q = (2 * k / γ) ^ k := ⟨_, rfl⟩
  have hQ : 0 < Q := by rw [hQ_eq]; positivity
  have hxr : x ^ (4 * k + ρ) = Q * x ^ ρ := by rw [pow_add, pow_mul, hx4, hQ_eq]
  have hQγ : Q * γ ^ k = 2 ^ k * (k : ℝ) ^ k := by
    rw [hQ_eq, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  set E := Real.exp (2 * (K + 1) ^ 2)
  set D := (2 : ℝ) ^ (-(3 * (k : ℝ)) / 4)
  have hD : 0 < D := by positivity
  have hpow : (2 : ℝ) ^ ((k : ℝ) / 4) = D * 2 ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hf : (0 : ℝ) < k.factorial := by positivity
  -- `γ^k ≤ 48 k! C`
  have hγk : γ ^ k ≤ 48 * (k.factorial : ℝ) * C := by
    rw [div_div, div_le_iff₀ (by positivity)] at hlow
    linarith
  -- Stirling and the elementary bounds
  have hst := exp_mul_factorial_le k hk1
  have hsq := exp_mul_sqrt_le K k hK hk0.le
  have h8 := exp_div_eight_le k hk0.le
  have h1 : P * Q * m ^ 3 * k.factorial ≤
      Real.exp 1 * Real.exp (K * Real.sqrt k) * Real.exp k * k.factorial := by
    apply mul_le_mul_of_nonneg_right _ hf.le
    calc
      P * Q * m ^ 3 ≤ P * Q * x ^ ρ := mul_le_mul_of_nonneg_left hxρ (by positivity)
      _ = P * x ^ (4 * k + ρ) := by rw [hxr]; ring
      _ ≤ _ := hP
  have h2 : Real.exp 1 * Real.exp (K * Real.sqrt k) * Real.exp k * k.factorial ≤
      Real.exp 1 * Real.exp 1 * E * (2 : ℝ) ^ ((k : ℝ) / 4) * (k : ℝ) ^ k := by
    calc
      _ = Real.exp 1 * Real.exp (K * Real.sqrt k) * (Real.exp k * k.factorial) := by ring
      _ ≤ Real.exp 1 * Real.exp (K * Real.sqrt k) *
          (Real.exp 1 * Real.sqrt k * (k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hst (by positivity)
      _ = Real.exp 1 * Real.exp 1 * (Real.exp (K * Real.sqrt k) * Real.sqrt k) *
          (k : ℝ) ^ k := by ring
      _ ≤ Real.exp 1 * Real.exp 1 * (E * (2 : ℝ) ^ ((k : ℝ) / 4)) * (k : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsq.trans (mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le)
      _ = _ := by ring
  have h3 : Real.exp 1 * Real.exp 1 * E * (2 : ℝ) ^ ((k : ℝ) / 4) * (k : ℝ) ^ k ≤
      (48 * Real.exp 1 / m ^ 3 * Real.exp 1 * E * D * C) * (Q * k.factorial * m ^ 3) := by
    calc
      _ = Real.exp 1 * Real.exp 1 * E * D * (Q * γ ^ k) := by rw [hpow, hQγ]; ring
      _ ≤ Real.exp 1 * Real.exp 1 * E * D * (Q * (48 * (k.factorial : ℝ) * C)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγk hQ.le) (by positivity)
      _ = _ := by field_simp
  have hpos : 0 < Q * k.factorial * m ^ 3 := by positivity
  have hfinal : P * (Q * k.factorial * m ^ 3) ≤
      (48 * Real.exp 1 / m ^ 3 * Real.exp 1 * E * D * C) * (Q * k.factorial * m ^ 3) := by
    calc
      P * (Q * k.factorial * m ^ 3) = P * Q * m ^ 3 * k.factorial := by ring
      _ ≤ _ := h1.trans (h2.trans h3)
  exact le_of_mul_le_mul_right hfinal hpos

/-- The noncanonical profile factor costs a factor `A 2^{-3r/16}`. -/
theorem perturbedOrderCoefficient_le (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℕ,
      perturbedOrderCoefficient s r ≤
        A * (2 : ℝ) ^ (-(3 * (r : ℝ)) / 16) * orderProfileCoefficient s r := by
  obtain ⟨γ, hγ_eq⟩ : ∃ γ : ℝ, γ = (2 : ℝ) ^ s / 384 := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγ_eq]; positivity
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = 1 / 48 + 2 ^ s / 8 := ⟨_, rfl⟩
  have hB : 0 ≤ B := by rw [hB_eq]; positivity
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = Real.sqrt (2 / γ) := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hc_eq]; exact Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 2 / γ := by rw [hc_eq]; exact Real.sq_sqrt (by positivity)
  have hcpos : 0 < c := by rw [hc_eq]; exact Real.sqrt_pos.mpr (by positivity)
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = min 1 (Real.sqrt c) := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hm_eq]; exact lt_min one_pos (Real.sqrt_pos.mpr hcpos)
  have hm1 : m ≤ 1 := by rw [hm_eq]; exact min_le_left _ _
  have hmc : m ≤ Real.sqrt c := by rw [hm_eq]; exact min_le_right _ _
  obtain ⟨A1, hA1_eq⟩ : ∃ A1 : ℝ, A1 = 48 * Real.exp 1 / m ^ 3 * Real.exp 1 *
      Real.exp (2 * ((1 + B) * c + 1) ^ 2) := ⟨_, rfl⟩
  have hA1 : 0 < A1 := by rw [hA1_eq]; positivity
  have h9 : 0 < (2 : ℝ) ^ ((9 : ℝ) / 16) := by positivity
  refine ⟨(A1 + 1) * (2 : ℝ) ^ ((9 : ℝ) / 16), by positivity, ?_⟩
  intro r
  have hC0 : 0 ≤ orderProfileCoefficient s r :=
    Finset.sum_nonneg fun p _ => orderProfileWeight_nonneg s p
  have hdr : 0 ≤ (2 : ℝ) ^ (-(3 * (r : ℝ)) / 16) := by positivity
  by_cases hr : 4 ≤ r
  · set k := r / 4 with hkdef
    have hk1 : 1 ≤ k := by omega
    have hρ3 : r % 4 ≤ 3 := by omega
    have hr4 : 4 * k + r % 4 = r := Nat.div_add_mod r 4
    have hcauchy : ∀ x : ℝ, 0 ≤ x → perturbedOrderCoefficient s r * x ^ (4 * k + r % 4) ≤
        Real.exp (x / (2 * Real.sqrt 2) + B * x ^ 2 + γ * x ^ 4 / 2) := by
      intro x hx
      rw [hr4]
      have h := perturbedOrderCoefficient_mul_pow_le_exp s r hx
      have he : x / (2 * Real.sqrt 2) + x ^ 2 / 48 + 2 ^ s * x ^ 2 / 8 + 2 ^ s * x ^ 4 / 768 =
          x / (2 * Real.sqrt 2) + B * x ^ 2 + γ * x ^ 4 / 2 := by
        rw [hB_eq, hγ_eq]
        ring
      rwa [he] at h
    have hlow : γ ^ k / (k.factorial : ℝ) / 48 ≤ orderProfileCoefficient s r := by
      rw [hγ_eq]
      exact orderProfileCoefficient_ge s r
    have hkey := cauchy_against_single_term (perturbedOrderCoefficient_nonneg s r) hγ hB hc hc2
      hm hm1 hmc hk1 hρ3 hcauchy hlow
    rw [← hA1_eq] at hkey
    have hkr : (2 : ℝ) ^ (-(3 * (k : ℝ)) / 4) ≤
        (2 : ℝ) ^ ((9 : ℝ) / 16) * (2 : ℝ) ^ (-(3 * (r : ℝ)) / 16) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h1 : (r : ℝ) = 4 * k + (r % 4 : ℕ) := by exact_mod_cast hr4.symm
      have h2 : ((r % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hρ3
      linarith
    calc
      _ ≤ A1 * (2 : ℝ) ^ (-(3 * (k : ℝ)) / 4) * orderProfileCoefficient s r := hkey
      _ ≤ A1 * ((2 : ℝ) ^ ((9 : ℝ) / 16) * (2 : ℝ) ^ (-(3 * (r : ℝ)) / 16)) *
          orderProfileCoefficient s r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkr hA1.le) hC0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hC0
        have := mul_nonneg h9.le hdr
        nlinarith
  · have hsmall : (1 : ℝ) ≤ (2 : ℝ) ^ ((9 : ℝ) / 16) * (2 : ℝ) ^ (-(3 * (r : ℝ)) / 16) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.one_le_rpow (by norm_num)
      have : (r : ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
      linarith
    calc
      perturbedOrderCoefficient s r ≤ orderProfileCoefficient s r :=
        perturbedOrderCoefficient_le_coefficient s r
      _ ≤ (2 : ℝ) ^ ((9 : ℝ) / 16) * (2 : ℝ) ^ (-(3 * (r : ℝ)) / 16) *
          orderProfileCoefficient s r := le_mul_of_one_le_left hC0 hsmall
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hC0
        have := mul_nonneg h9.le hdr
        nlinarith

end SymmetricSubgroupAsymptotics.OrderMoments

end
