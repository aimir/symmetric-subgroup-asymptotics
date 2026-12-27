module

public import SymmetricSubgroupAsymptotics.OrderMoments.PacketOrderNumerics
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.GrowingQuotientClassEstimate

@[expose] public section

/-!
# The degree-three packet as class sums: the numerical rows

The class forms of the rows of `PacketOrderNumerics`. A positive profile with `c` regular `C₃`
orbits and a tail of degree `m` has the coefficient of the order row with the class pointing ratio
`B̃_s(m)/B̃_s(m + 3c)` in place of the weighted one. Both ratios have the same quadratic bound
(`classWidthPointingRatio_quadratic_le`), so the class row decays as the order row does.

The weighted benchmark is at most `n!` times the class benchmark
(`weightedBenchmark_le_classBenchmark`), since the class coefficients dominate the weighted ones
term by term. A pure profile has no tail and degree `n = 3c`, so its class summand is at most its
order summand, and the class scalar decays as the order scalar does.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments Non2UnipotentPrefixFiniteMenu

/-! ### The weighted benchmark against the class benchmark -/

theorem weightedCriticalCoefficient_le_class (s r : ℕ) :
    weightedCriticalCoefficient s r ≤ classCriticalCoefficient s r := by
  unfold weightedCriticalCoefficient classCriticalCoefficient
  have h1 : (0 : ℚ) ≤ 2 ^ s := by positivity
  apply quarticCoefficient_mono (by norm_num) (by positivity) (by positivity) (by norm_num)
  · linarith
  · linarith

theorem weightedParityCoefficient_le_class (s ε r : ℕ) :
    weightedParityCoefficient s ε r ≤ classParityCoefficient s ε r := by
  unfold weightedParityCoefficient classParityCoefficient
  apply add_le_add (weightedCriticalCoefficient_le_class s r)
  split_ifs
  · have h := weightedCriticalCoefficient_le_class s (r - 1)
    have hc := weightedCriticalCoefficient_nonneg s (r - 1)
    have h3 : (0 : ℚ) ≤ 3 ^ s := by positivity
    nlinarith
  · exact le_rfl

/-- `B_s(n) ≤ n! B̃_s(n)`. -/
theorem weightedBenchmark_le_classBenchmark (s n : ℕ) :
    weightedBenchmark s n ≤ (n.factorial : ℝ) * classBenchmark s n := by
  unfold weightedBenchmark classBenchmark
  have hP : (weightedParityCoefficient s (parity n) (halfDegree n) : ℝ) ≤
      classParityCoefficient s (parity n) (halfDegree n) := by
    exact_mod_cast weightedParityCoefficient_le_class s _ _
  have hG : (0 : ℝ) ≤ weightedGaussianSum s (halfDegree n) := by
    exact_mod_cast (weightedGaussianSum_pos s _).le
  have hf : (0 : ℝ) ≤ n.factorial := by positivity
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hP (mul_nonneg hf hG)

/-! ### The rows -/

/-- The class coefficient of one positive profile. -/
def packetPositiveClassCoefficient (s : ℕ) {n : ℕ} (p : RepeatedC3PositiveProfileIndex n) : ℝ :=
  classWidthPointingRatio s p.m (3 * (p.c : ℕ)) * ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
    ((((p.c : ℕ) + 1) * 3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ)

/-- The class forward row of the positive profiles, grouped by the tail degree. -/
def packetPositiveClassKernel (s n m : ℕ) : ℝ :=
  ∑ p : RepeatedC3PositiveProfileIndex n,
    if (p.m : ℕ) = m then packetPositiveClassCoefficient s p else 0

/-- The class bound of the pure profiles, normalized by the class benchmark. -/
def packetPureClassScalar (s n : ℕ) : ℝ :=
  ∑ p : RepeatedC3PureProfileIndex n,
    ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
        ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c)) /
      classBenchmark s n

theorem packetPositiveClassCoefficient_nonneg (s : ℕ) {n : ℕ}
    (p : RepeatedC3PositiveProfileIndex n) : 0 ≤ packetPositiveClassCoefficient s p := by
  unfold packetPositiveClassCoefficient
  exact mul_nonneg (mul_nonneg (classWidthPointingRatio_nonneg _ _ _) (by positivity))
    (by positivity)

theorem packetPositiveClassKernel_nonneg (s n m : ℕ) : 0 ≤ packetPositiveClassKernel s n m := by
  unfold packetPositiveClassKernel
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact packetPositiveClassCoefficient_nonneg s p
  · exact le_rfl

theorem packetPureClassScalar_nonneg (s n : ℕ) : 0 ≤ packetPureClassScalar s n := by
  unfold packetPureClassScalar
  have hB := classBenchmark_pos s n
  exact Finset.sum_nonneg fun p _ => div_nonneg (by positivity) hB.le

/-! ### The positive profiles -/

private theorem positiveLocalFactor_le (c m : ℕ) :
    (((c + 1 : ℕ) : ℝ) *
        (3 : ℝ) ^ (c * c / 4 + c + (3 * m / 20) * c)) ≤
      (((c + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (((8 : ℝ) / 5) * ((c * c / 4 : ℕ) + c) +
          (6 : ℝ) / 25 * m * c)) := by
  let a := c * c / 4 + c
  let d := 3 * m / 20
  have hd : 20 * d ≤ 3 * m := by
    dsimp [d]
    simpa only [Nat.mul_comm] using! Nat.div_mul_le_self (3 * m) 20
  have ha :
      (3 : ℝ) ^ a ≤ (2 : ℝ) ^ (((8 : ℝ) / 5) * a) := by
    calc
      _ ≤ ((2 : ℝ) ^ ((8 : ℝ) / 5)) ^ a :=
        pow_le_pow_left₀ (by norm_num) c1_three_le_binary_envelope a
      _ = _ := by
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hd0 := c1_low_power_le m d hd
  have hdc : ((3 : ℝ) ^ d) ^ c ≤
      ((2 : ℝ) ^ ((6 : ℝ) / 25 * m)) ^ c :=
    pow_le_pow_left₀ (by positivity) hd0 c
  have hdc' : (3 : ℝ) ^ (d * c) ≤
      (2 : ℝ) ^ ((6 : ℝ) / 25 * m * c) := by
    calc
      _ = ((3 : ℝ) ^ d) ^ c := by rw [pow_mul]
      _ ≤ ((2 : ℝ) ^ ((6 : ℝ) / 25 * m)) ^ c := hdc
      _ = _ := by
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hprod := mul_le_mul ha hdc' (by positivity) (by positivity)
  have hpow :
      (3 : ℝ) ^ (a + d * c) ≤
        (2 : ℝ) ^ (((8 : ℝ) / 5) * a + (6 : ℝ) / 25 * m * c) := by
    calc
      _ = (3 : ℝ) ^ a * (3 : ℝ) ^ (d * c) := by rw [pow_add]
      _ ≤ (2 : ℝ) ^ (((8 : ℝ) / 5) * a) *
          (2 : ℝ) ^ ((6 : ℝ) / 25 * m * c) := hprod
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  dsimp [a, d] at hpow
  push_cast at hpow
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem positiveExponent_le (c m : ℕ) (hc : 0 < c) :
    -(halfDegree (3 * c) : ℝ) * m / 4 -
          (halfDegree (3 * c) : ℝ) ^ 2 / 4 +
          (halfDegree (3 * c) : ℝ) / 4 + 1 / 4 +
          (8 : ℝ) / 5 * ((c * c / 4 : ℕ) + c) +
          (6 : ℝ) / 25 * m * c ≤
      11 - (c : ℝ) * (m + 3 * c) / 100 := by
  let r := halfDegree (3 * c)
  have hlo : 3 * c ≤ 2 * r + 1 := by
    dsimp [r, halfDegree]
    omega
  have hhi : 2 * r ≤ 3 * c := by
    dsimp [r, halfDegree]
    omega
  have hdivNat : (c * c / 4) * 4 ≤ c * c :=
    Nat.div_mul_le_self (c * c) 4
  have hloR : (3 : ℝ) * c ≤ 2 * r + 1 := by exact_mod_cast hlo
  have hhiR : (2 : ℝ) * r ≤ 3 * c := by exact_mod_cast hhi
  have hdivR : ((c * c / 4 : ℕ) : ℝ) * 4 ≤ (c : ℝ) ^ 2 := by
    have hdivR' : ((c * c / 4 : ℕ) : ℝ) * 4 ≤
        (c : ℝ) * c := by exact_mod_cast hdivNat
    simpa only [pow_two] using! hdivR'
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hmR : (0 : ℝ) ≤ m := by positivity
  have hrR : (0 : ℝ) ≤ r := by positivity
  have hcm : 0 ≤ ((c : ℝ) - 1) * m :=
    mul_nonneg (by linarith) hmR
  have hrm : 0 ≤ (2 * (r : ℝ) + 1 - 3 * c) * m :=
    mul_nonneg (by linarith) hmR
  have hrsq : 0 ≤
      (2 * (r : ℝ) + 1 - 3 * c) *
        (2 * r + 3 * c - 1) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have hsquare : 0 ≤ (53 * (c : ℝ) - 470) ^ 2 := sq_nonneg _
  nlinarith

/-- Any pointing ratio with the quadratic bound of `classWidthPointingRatio_quadratic_le` gives
a positive coefficient with the quadratic decay of the order one. -/
private theorem positiveCoefficient_le_of_pointing (s : ℕ) {n : ℕ}
    (p : RepeatedC3PositiveProfileIndex n) (R : ℝ)
    (hR : R ≤ weightedPointingConstant s *
      (eulerProduct⁻¹ ^ 2 * (((p.m : ℕ) + 3 * (p.c : ℕ) + 1 : ℕ) : ℝ) ^ (3 * (p.c : ℕ) + 2) *
        (2 : ℝ) ^ (-(halfDegree (3 * (p.c : ℕ)) : ℝ) * ((p.m : ℕ) : ℝ) / 4 -
          (halfDegree (3 * (p.c : ℕ)) : ℝ) ^ 2 / 4 +
            (halfDegree (3 * (p.c : ℕ)) : ℝ) / 4 + 1 / 4))) :
    R * ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
        ((((p.c : ℕ) + 1) * 3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) :
          ℝ) ≤
      weightedPointingConstant s * eulerProduct⁻¹ ^ 2 *
          (((n + 1 : ℕ) : ℝ) ^ (3 * (p.c : ℕ) + 3)) *
        (2 : ℝ) ^ (11 - (p.c : ℝ) * n / 100 + 8 / 5 * (p.c : ℝ) * s) := by
  let c := (p.c : ℕ)
  let m := (p.m : ℕ)
  let r := halfDegree (3 * c)
  let L : ℝ := (8 : ℝ) / 5 * ((c * c / 4 : ℕ) + c) + (6 : ℝ) / 25 * m * c
  let E : ℝ := -(r : ℝ) * m / 4 - (r : ℝ) ^ 2 / 4 + (r : ℝ) / 4 + 1 / 4
  let T : ℝ := 8 / 5 * (c : ℝ) * s
  have hn : m + 3 * c = n := by
    dsimp [c, m]
    have h := p.degree_eq
    omega
  have hc : 0 < c := p.c_pos
  have hK : 0 ≤ weightedPointingConstant s * eulerProduct⁻¹ ^ 2 :=
    mul_nonneg (weightedPointingConstant_nonneg s)
      (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2)
  have hpoint : R ≤
      weightedPointingConstant s * eulerProduct⁻¹ ^ 2 *
        (((m + 3 * c + 1 : ℕ) : ℝ) ^ (3 * c + 2)) * (2 : ℝ) ^ E := by
    calc
      _ ≤ _ := hR
      _ = _ := by ring
  have hlocal := positiveLocalFactor_le c m
  have hF : ((((c + 1) * 3 ^ (c * c / 4 + c + (3 * m / 20) * c) : ℕ) : ℝ)) =
      ((c + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (c * c / 4 + c + (3 * m / 20) * c) := by
    push_cast
    ring
  have hT : ((3 : ℝ) ^ c) ^ s ≤ (2 : ℝ) ^ T := by
    calc
      ((3 : ℝ) ^ c) ^ s = (3 : ℝ) ^ (c * s) := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ ((8 : ℝ) / 5)) ^ (c * s) :=
        pow_le_pow_left₀ (by norm_num) c1_three_le_binary_envelope _
      _ = (2 : ℝ) ^ T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        dsimp [T]
        push_cast
        ring_nf
  have hpoly :
      (((m + 3 * c + 1 : ℕ) : ℝ) ^ (3 * c + 2)) * ((c + 1 : ℕ) : ℝ) ≤
        (((n + 1 : ℕ) : ℝ) ^ (3 * c + 3)) := by
    rw [hn]
    have hcn : c + 1 ≤ n + 1 := by omega
    have hcnR : ((c + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcn
    calc
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ (3 * c + 2)) *
          ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hcnR (by positivity)
      _ = _ := by rw [← pow_succ]
  have hexp : E + L + T ≤ 11 - (c : ℝ) * n / 100 + T := by
    have h := positiveExponent_le c m hc
    have h' : E + L ≤ 11 - (c : ℝ) * n / 100 := by
      rw [← hn]
      push_cast
      simpa only [E, L, r, add_assoc] using! h
    linarith
  have hpow : (2 : ℝ) ^ (E + L + T) ≤ (2 : ℝ) ^ (11 - (c : ℝ) * n / 100 + T) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hmerge : (2 : ℝ) ^ E * (2 : ℝ) ^ L * (2 : ℝ) ^ T = (2 : ℝ) ^ (E + L + T) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) (E + L) T,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2) E L]
  change R * ((3 : ℝ) ^ c) ^ s *
      ((((c + 1) * 3 ^ (c * c / 4 + c + (3 * m / 20) * c) : ℕ) : ℝ)) ≤
    weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (3 * c + 3)) *
      (2 : ℝ) ^ (11 - (c : ℝ) * n / 100 + T)
  rw [hF]
  calc
    _ ≤ (weightedPointingConstant s * eulerProduct⁻¹ ^ 2 *
          (((m + 3 * c + 1 : ℕ) : ℝ) ^ (3 * c + 2)) * (2 : ℝ) ^ E) * (2 : ℝ) ^ T *
        (((c + 1 : ℕ) : ℝ) * (2 : ℝ) ^ L) :=
      mul_le_mul (mul_le_mul hpoint hT (by positivity) (by positivity [euler_positive]))
        hlocal (by positivity) (by positivity [euler_positive])
    _ = (weightedPointingConstant s * eulerProduct⁻¹ ^ 2) *
          ((((m + 3 * c + 1 : ℕ) : ℝ) ^ (3 * c + 2)) * ((c + 1 : ℕ) : ℝ)) *
        ((2 : ℝ) ^ E * (2 : ℝ) ^ L * (2 : ℝ) ^ T) := by ring
    _ = (weightedPointingConstant s * eulerProduct⁻¹ ^ 2) *
          ((((m + 3 * c + 1 : ℕ) : ℝ) ^ (3 * c + 2)) * ((c + 1 : ℕ) : ℝ)) *
        (2 : ℝ) ^ (E + L + T) := by rw [hmerge]
    _ ≤ (weightedPointingConstant s * eulerProduct⁻¹ ^ 2) *
          (((n + 1 : ℕ) : ℝ) ^ (3 * c + 3)) *
        (2 : ℝ) ^ (11 - (c : ℝ) * n / 100 + T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpoly hK) hpow (by positivity)
        (mul_nonneg hK (by positivity))

/-- The class coefficient keeps the quadratic decay of the order one. -/
theorem packetPositiveClassCoefficient_le (s : ℕ) {n : ℕ}
    (p : RepeatedC3PositiveProfileIndex n) :
    packetPositiveClassCoefficient s p ≤
      weightedPointingConstant s * eulerProduct⁻¹ ^ 2 *
          (((n + 1 : ℕ) : ℝ) ^ (3 * (p.c : ℕ) + 3)) *
        (2 : ℝ) ^ (11 - (p.c : ℝ) * n / 100 + 8 / 5 * (p.c : ℝ) * s) := by
  unfold packetPositiveClassCoefficient
  exact positiveCoefficient_le_of_pointing s p _
    (classWidthPointingRatio_quadratic_le s p.m (3 * (p.c : ℕ)))

theorem packetPositiveClassCoefficient_eventually (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : RepeatedC3PositiveProfileIndex n,
      packetPositiveClassCoefficient s p ≤
        (weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11) *
          (2 : ℝ) ^ (-(1 / 500 : ℝ) * n) := by
  let gamma : ℝ := 1 / 2000
  have hgamma : 0 < gamma := by norm_num [gamma]
  filter_upwards [eventually_succ_le_two_rpow hgamma, eventually_ge_atTop (320 * s)]
    with n hsucc hns
  intro p
  let c := (p.c : ℕ)
  have hc : 0 < c := p.c_pos
  have hk : 3 * c + 3 ≤ 6 * c := by omega
  have hK : 0 ≤ weightedPointingConstant s * eulerProduct⁻¹ ^ 2 :=
    mul_nonneg (weightedPointingConstant_nonneg s)
      (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2)
  have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ (gamma * n) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hpoly0 := pow_le_pow_left₀ (by positivity) hsucc (3 * c + 3)
  have hpoly : (((n + 1 : ℕ) : ℝ) ^ (3 * c + 3)) ≤
      (2 : ℝ) ^ ((6 : ℝ) * gamma * c * n) := by
    calc
      _ ≤ ((2 : ℝ) ^ (gamma * n)) ^ (3 * c + 3) := hpoly0
      _ ≤ ((2 : ℝ) ^ (gamma * n)) ^ (6 * c) :=
        pow_le_pow_right₀ hbase hk
      _ = (2 : ℝ) ^ ((gamma * n) * (6 * c : ℕ)) := by
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = _ := by
        push_cast
        congr 1
        ring
  have hmain :
      ((2 : ℝ) ^ ((6 : ℝ) * gamma * c * n)) *
          (2 : ℝ) ^ (11 - (c : ℝ) * n / 100 + 8 / 5 * (c : ℝ) * s) ≤
        (2 : ℝ) ^ 11 * (2 : ℝ) ^ (-(1 / 500 : ℝ) * n) := by
    have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hnsR : (320 : ℝ) * s ≤ n := by exact_mod_cast hns
    have hexp : (6 : ℝ) * gamma * c * n +
          (11 - (c : ℝ) * n / 100 + 8 / 5 * (c : ℝ) * s) ≤
        11 + (-(1 / 500 : ℝ) * n) := by
      dsimp [gamma]
      have hn0 : (0 : ℝ) ≤ n := by positivity
      have hc0 : (0 : ℝ) ≤ c := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hcR) hn0, mul_nonneg hc0 (sub_nonneg.mpr hnsR)]
    calc
      _ = (2 : ℝ) ^ ((6 : ℝ) * gamma * c * n +
          (11 - (c : ℝ) * n / 100 + 8 / 5 * (c : ℝ) * s)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ (11 + (-(1 / 500 : ℝ) * n)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = _ := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num [Real.rpow_natCast]
  apply (packetPositiveClassCoefficient_le s p).trans
  calc
    _ ≤ (weightedPointingConstant s * eulerProduct⁻¹ ^ 2) *
          (2 : ℝ) ^ ((6 : ℝ) * gamma * c * n) *
            (2 : ℝ) ^ (11 - (c : ℝ) * n / 100 + 8 / 5 * (c : ℝ) * s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hK) (by positivity)
    _ ≤ (weightedPointingConstant s * eulerProduct⁻¹ ^ 2) *
        ((2 : ℝ) ^ 11 * (2 : ℝ) ^ (-(1 / 500 : ℝ) * n)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmain hK
    _ = _ := by ring

private def positiveIndexCode (n : ℕ) :
    RepeatedC3PositiveProfileIndex n → Fin (n + 1) × Fin (n + 1) :=
  fun p => (p.c, p.m)

private theorem positiveIndexCode_injective (n : ℕ) :
    Function.Injective (positiveIndexCode n) := by
  rintro ⟨c, m, hc, hm, hd⟩ ⟨c', m', hc', hm', hd'⟩ h
  simp only [positiveIndexCode, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

private theorem positiveIndex_card_le (n : ℕ) :
    Fintype.card (RepeatedC3PositiveProfileIndex n) ≤ (n + 1) ^ 2 := by
  have h := Fintype.card_le_of_injective (positiveIndexCode n)
    (positiveIndexCode_injective n)
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using! h

theorem packetPositiveClassKernel_row_eq (s n : ℕ) :
    ∑ m ∈ Finset.range n, packetPositiveClassKernel s n m =
      ∑ p : RepeatedC3PositiveProfileIndex n, packetPositiveClassCoefficient s p := by
  unfold packetPositiveClassKernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have hpm : (p.m : ℕ) < n := by
    have hc : 0 < (p.c : ℕ) := p.c_pos
    have hn := p.degree_eq
    omega
  simp [hpm]

theorem packetPositiveClassRow_eventually (s : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, packetPositiveClassKernel s n m) ≤
        (4 * (weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11)) *
          (2 : ℝ) ^ (-(1 / 1000 : ℝ) * n) := by
  have habsorb := eventually_shifted_natpow_mul_exponential_le 1 2
    (show (0 : ℝ) < 1 / 500 by norm_num)
  filter_upwards [packetPositiveClassCoefficient_eventually s, habsorb] with n hcoeff habsorb
  have habsorb' :
      (((n + 1 : ℕ) : ℝ) ^ 2) * (2 : ℝ) ^ (-(1 / 500 : ℝ) * n) ≤
        (4 : ℝ) * (2 : ℝ) ^ (-(1 / 1000 : ℝ) * n) := by
    norm_num at habsorb ⊢
    exact habsorb
  have hC : 0 ≤ weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11 :=
    mul_nonneg (mul_nonneg (weightedPointingConstant_nonneg s)
      (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2)) (by positivity)
  rw [packetPositiveClassKernel_row_eq]
  have hsum :
      (∑ p : RepeatedC3PositiveProfileIndex n, packetPositiveClassCoefficient s p) ≤
        (Fintype.card (RepeatedC3PositiveProfileIndex n) : ℝ) *
          ((weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11) *
            (2 : ℝ) ^ (-(1 / 500 : ℝ) * n)) := by
    calc
      _ ≤ ∑ _p : RepeatedC3PositiveProfileIndex n,
          ((weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11) *
            (2 : ℝ) ^ (-(1 / 500 : ℝ) * n)) :=
        Finset.sum_le_sum (fun p _ => hcoeff p)
      _ = _ := by simp
  have hcard :
      (Fintype.card (RepeatedC3PositiveProfileIndex n) : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) := by
    exact_mod_cast positiveIndex_card_le n
  apply hsum.trans
  calc
    _ ≤ (((n + 1 : ℕ) : ℝ) ^ 2) *
        ((weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11) *
          (2 : ℝ) ^ (-(1 / 500 : ℝ) * n)) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (by positivity))
    _ = (weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11) *
        ((((n + 1 : ℕ) : ℝ) ^ 2) * (2 : ℝ) ^ (-(1 / 500 : ℝ) * n)) := by ring
    _ ≤ (weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11) *
        ((4 : ℝ) * (2 : ℝ) ^ (-(1 / 1000 : ℝ) * n)) :=
      mul_le_mul_of_nonneg_left habsorb' hC
    _ = _ := by ring

/-! ### The pure profiles -/

/-- The class scalar of the pure profiles is at most the order scalar. -/
theorem packetPureClassScalar_le (s n : ℕ) :
    packetPureClassScalar s n ≤ packetPureOrderScalar s n := by
  unfold packetPureClassScalar packetPureOrderScalar
  apply Finset.sum_le_sum
  intro p _
  have hn : 3 * (p.c : ℕ) = n := p.degree_eq
  rw [hn]
  have hB := classBenchmark_pos s n
  have hW := weightedBenchmark_pos s n
  have hle := weightedBenchmark_le_classBenchmark s n
  have hY : 0 ≤ ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
      ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c)) := by positivity
  rw [div_le_div_iff₀ hB hW]
  calc
    ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
          ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c)) *
        weightedBenchmark s n ≤
      ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
          ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c)) *
        ((n.factorial : ℝ) * classBenchmark s n) := mul_le_mul_of_nonneg_left hle hY
    _ = _ := by ring

theorem packetPureClassScalar_eventually (s : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      packetPureClassScalar s n ≤ eulerProduct⁻¹ * (2 : ℝ) ^ (-(1 / 1000 : ℝ) * n) :=
  (packetPureOrderScalar_eventually s).mono fun n h => (packetPureClassScalar_le s n).trans h

end SymmetricSubgroupAsymptotics

end
