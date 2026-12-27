module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SmallC3PacketNumerics
public import SymmetricSubgroupAsymptotics.OrderMoments.GrowingQuotientOrderEstimate
public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderKernels

@[expose] public section

/-!
# The degree-three packet weighted by order: the numerical rows

The weighted forms of `preE7SmallC3PositiveKernel` and `preE7SmallC3PureScalar`. A positive
profile with `c` regular `C₃` orbits and a tail of degree `m` has the coefficient of the
unweighted packet times `3^{cs}`, with the weighted pointing ratio in place of the unweighted
one. The quadratic decay `-c n / 100` of the unweighted exponent absorbs the extra linear term
`(8/5) c s` once `n ≥ 320 s`. The pure profiles keep their quadratic decay in `n`, which absorbs
`3^{cs} ≤ 2^{ns}` once `n ≥ 100 (s + 1)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu

/-- The weighted coefficient of one positive profile. -/
def packetPositiveOrderCoefficient (s : ℕ) {n : ℕ} (p : RepeatedC3PositiveProfileIndex n) : ℝ :=
  weightedWidthPointingRatio s p.m (3 * (p.c : ℕ)) * ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
    ((((p.c : ℕ) + 1) * 3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ)

/-- The weighted forward row of the positive profiles, grouped by the tail degree. -/
def packetPositiveOrderKernel (s n m : ℕ) : ℝ :=
  ∑ p : RepeatedC3PositiveProfileIndex n,
    if (p.m : ℕ) = m then packetPositiveOrderCoefficient s p else 0

/-- The weighted bound of the pure profiles, normalized by the weighted benchmark. -/
def packetPureOrderScalar (s n : ℕ) : ℝ :=
  ∑ p : RepeatedC3PureProfileIndex n,
    ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
        (((3 * (p.c : ℕ)).factorial : ℝ) *
          ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c))) /
      weightedBenchmark s n

theorem packetPositiveOrderCoefficient_nonneg (s : ℕ) {n : ℕ}
    (p : RepeatedC3PositiveProfileIndex n) : 0 ≤ packetPositiveOrderCoefficient s p := by
  unfold packetPositiveOrderCoefficient
  exact mul_nonneg (mul_nonneg (weightedWidthPointingRatio_nonneg _ _ _) (by positivity))
    (by positivity)

theorem packetPositiveOrderKernel_nonneg (s n m : ℕ) : 0 ≤ packetPositiveOrderKernel s n m := by
  unfold packetPositiveOrderKernel
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact packetPositiveOrderCoefficient_nonneg s p
  · exact le_rfl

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

/-- The weighted coefficient keeps the quadratic decay of the unweighted one, up to the
constant `K_s` and the linear term `(8/5) c s`. -/
theorem packetPositiveOrderCoefficient_le (s : ℕ) {n : ℕ}
    (p : RepeatedC3PositiveProfileIndex n) :
    packetPositiveOrderCoefficient s p ≤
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
  have hpoint : weightedWidthPointingRatio s m (3 * c) ≤
      weightedPointingConstant s * eulerProduct⁻¹ ^ 2 *
        (((m + 3 * c + 1 : ℕ) : ℝ) ^ (3 * c + 2)) * (2 : ℝ) ^ E := by
    have h := weightedWidthPointingRatio_quadratic_le s m (3 * c)
    calc
      _ ≤ _ := h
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
  unfold packetPositiveOrderCoefficient
  change weightedWidthPointingRatio s m (3 * c) * ((3 : ℝ) ^ c) ^ s *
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

theorem packetPositiveOrderCoefficient_eventually (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : RepeatedC3PositiveProfileIndex n,
      packetPositiveOrderCoefficient s p ≤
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
  apply (packetPositiveOrderCoefficient_le s p).trans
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

theorem packetPositiveOrderKernel_row_eq (s n : ℕ) :
    ∑ m ∈ Finset.range n, packetPositiveOrderKernel s n m =
      ∑ p : RepeatedC3PositiveProfileIndex n, packetPositiveOrderCoefficient s p := by
  unfold packetPositiveOrderKernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have hpm : (p.m : ℕ) < n := by
    have hc : 0 < (p.c : ℕ) := p.c_pos
    have hn := p.degree_eq
    omega
  simp [hpm]

theorem packetPositiveOrderRow_eventually (s : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, packetPositiveOrderKernel s n m) ≤
        (4 * (weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11)) *
          (2 : ℝ) ^ (-(1 / 1000 : ℝ) * n) := by
  have habsorb := eventually_shifted_natpow_mul_exponential_le 1 2
    (show (0 : ℝ) < 1 / 500 by norm_num)
  filter_upwards [packetPositiveOrderCoefficient_eventually s, habsorb] with n hcoeff habsorb
  have habsorb' :
      (((n + 1 : ℕ) : ℝ) ^ 2) * (2 : ℝ) ^ (-(1 / 500 : ℝ) * n) ≤
        (4 : ℝ) * (2 : ℝ) ^ (-(1 / 1000 : ℝ) * n) := by
    norm_num at habsorb ⊢
    exact habsorb
  have hC : 0 ≤ weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11 :=
    mul_nonneg (mul_nonneg (weightedPointingConstant_nonneg s)
      (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2)) (by positivity)
  rw [packetPositiveOrderKernel_row_eq]
  have hsum :
      (∑ p : RepeatedC3PositiveProfileIndex n, packetPositiveOrderCoefficient s p) ≤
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

private theorem pureLocalFactor_le (c : ℕ) :
    (((c + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (c * c / 4 + c)) ≤
      (((c + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (((8 : ℝ) / 5) * ((c * c / 4 : ℕ) + c))) := by
  have h := positiveLocalFactor_le c 0
  norm_num at h ⊢
  exact h

private theorem pureExponent_le (c n : ℕ) (hn : 3 * c = n) :
    -((n : ℝ) ^ 2) / 16 + 5 * (n : ℝ) / 8 + 1 / 4 +
        (8 : ℝ) / 5 * ((c * c / 4 : ℕ) + c) ≤
      -(13 : ℝ) * (n : ℝ) ^ 2 / 720 +
        139 * (n : ℝ) / 120 + 1 / 4 := by
  have hdivNat : (c * c / 4) * 4 ≤ c * c :=
    Nat.div_mul_le_self (c * c) 4
  have hdivR : ((c * c / 4 : ℕ) : ℝ) * 4 ≤ (c : ℝ) ^ 2 := by
    have hdivR' : ((c * c / 4 : ℕ) : ℝ) * 4 ≤
        (c : ℝ) * c := by exact_mod_cast hdivNat
    simpa only [pow_two] using! hdivR'
  have hnR : (n : ℝ) = 3 * c := by exact_mod_cast hn.symm
  nlinarith

private theorem pureSummand_le {n : ℕ}
    (p : RepeatedC3PureProfileIndex n) :
    ((n.factorial : ℝ) *
        ((((p.c : ℕ) + 1 : ℕ) : ℝ) *
          (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c))) /
          exactBenchmark n ≤
      eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (n + 1)) *
        (2 : ℝ) ^ (-(13 : ℝ) * (n : ℝ) ^ 2 / 720 +
          139 * (n : ℝ) / 120 + 1 / 4) := by
  let c := (p.c : ℕ)
  let E : ℝ := -((n : ℝ) ^ 2) / 16 + 5 * (n : ℝ) / 8 + 1 / 4
  let L : ℝ := (8 : ℝ) / 5 * ((c * c / 4 : ℕ) + c)
  have hn : 3 * c = n := p.degree_eq
  have hpoint := fusionWidthHot_pointing_denominator_le 0 n
  norm_num at hpoint
  have hlocal := pureLocalFactor_le c
  have hraw := mul_le_mul hpoint hlocal (by positivity)
    (by positivity [euler_positive])
  have hexp := pureExponent_le c n hn
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hpoly : (((n + 1 : ℕ) : ℝ) ^ n) * ((c + 1 : ℕ) : ℝ) ≤
      (((n + 1 : ℕ) : ℝ) ^ (n + 1)) := by
    have hcn : c + 1 ≤ n + 1 := by omega
    have hcnR : ((c + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcn
    calc
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ n) * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hcnR (by positivity)
      _ = _ := by rw [← pow_succ]
  have hbench := exactBenchmark_pos n
  have heq :
      ((n.factorial : ℝ) *
          (((c + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (c * c / 4 + c))) /
            exactBenchmark n =
        (((n.factorial : ℝ) / exactBenchmark n) *
          (((c + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (c * c / 4 + c))) := by
    field_simp [ne_of_gt hbench]
  rw [heq]
  apply hraw.trans
  have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  have hmerge : (2 : ℝ) ^ E * (2 : ℝ) ^ L =
      (2 : ℝ) ^ (E + L) :=
    (Real.rpow_add (by norm_num : (0 : ℝ) < 2) E L).symm
  rw [hcast]
  change
    (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) * (2 : ℝ) ^ E) *
      (((c + 1 : ℕ) : ℝ) * (2 : ℝ) ^ L) ≤ _
  calc
    _ = (eulerProduct⁻¹ *
          ((((n + 1 : ℕ) : ℝ) ^ n) * ((c + 1 : ℕ) : ℝ))) *
        ((2 : ℝ) ^ E * (2 : ℝ) ^ L) := by ac_rfl
    _ = (eulerProduct⁻¹ *
          ((((n + 1 : ℕ) : ℝ) ^ n) * ((c + 1 : ℕ) : ℝ))) *
        (2 : ℝ) ^ (E + L) := by rw [hmerge]
    _ ≤ (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (n + 1))) *
        (2 : ℝ) ^ (-(13 : ℝ) * (n : ℝ) ^ 2 / 720 +
          139 * (n : ℝ) / 120 + 1 / 4) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hpoly (inv_nonneg.mpr euler_positive.le))
        hpow (by positivity) (by positivity [euler_positive])
    _ = _ := by rfl

/-- One weighted pure summand: the factor `3^{cs}` is at most `2^{ns}`, and the weighted
benchmark is at least the unweighted one. -/
private theorem pureOrderSummand_le (s : ℕ) {n : ℕ} (p : RepeatedC3PureProfileIndex n) :
    ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
        (((3 * (p.c : ℕ)).factorial : ℝ) *
          ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c))) /
      weightedBenchmark s n ≤
      (2 : ℝ) ^ ((n : ℝ) * s) *
        (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (n + 1)) *
          (2 : ℝ) ^ (-(13 : ℝ) * (n : ℝ) ^ 2 / 720 + 139 * (n : ℝ) / 120 + 1 / 4)) := by
  have hn : 3 * (p.c : ℕ) = n := p.degree_eq
  have hold := pureSummand_le p
  have h1 : (3 : ℝ) ^ (p.c : ℕ) ≤ (2 : ℝ) ^ (3 * (p.c : ℕ)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [hn] at h1
  have hT : ((3 : ℝ) ^ (p.c : ℕ)) ^ s ≤ (2 : ℝ) ^ ((n : ℝ) * s) := by
    calc
      ((3 : ℝ) ^ (p.c : ℕ)) ^ s ≤ ((2 : ℝ) ^ n) ^ s := pow_le_pow_left₀ (by positivity) h1 s
      _ = (2 : ℝ) ^ ((n : ℝ) * s) := by
        rw [← pow_mul, ← Real.rpow_natCast]
        push_cast
        ring_nf
  have hB : ((n.factorial : ℝ) *
        ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c))) /
          weightedBenchmark s n ≤
      ((n.factorial : ℝ) *
        ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c))) /
          exactBenchmark n :=
    div_le_div_of_nonneg_left (by positivity) (exactBenchmark_pos n)
      (exactBenchmark_le_weightedBenchmark s n)
  rw [mul_div_assoc, hn]
  exact mul_le_mul hT (hB.trans hold)
    (div_nonneg (by positivity) (weightedBenchmark_pos s n).le) (by positivity)

private def pureIndexCode (n : ℕ) :
    RepeatedC3PureProfileIndex n → Fin (n + 1) := fun p => p.c

private theorem pureIndexCode_injective (n : ℕ) :
    Function.Injective (pureIndexCode n) := by
  rintro ⟨c, hc, hd⟩ ⟨c', hc', hd'⟩ h
  simp only [pureIndexCode] at h
  cases h
  rfl

private theorem pureIndex_card_le (n : ℕ) :
    Fintype.card (RepeatedC3PureProfileIndex n) ≤ n + 1 := by
  simpa only [Fintype.card_fin] using!
    Fintype.card_le_of_injective (pureIndexCode n)
      (pureIndexCode_injective n)

theorem packetPureOrderScalar_eventually (s : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      packetPureOrderScalar s n ≤ eulerProduct⁻¹ * (2 : ℝ) ^ (-(1 / 1000 : ℝ) * n) := by
  let gamma : ℝ := 1 / 1000
  have hgamma : 0 < gamma := by norm_num [gamma]
  filter_upwards [eventually_succ_le_two_rpow hgamma,
    eventually_ge_atTop (100 * (s + 1))] with n hsucc hn100
  let Q : ℝ := -(13 : ℝ) * (n : ℝ) ^ 2 / 720 + 139 * (n : ℝ) / 120 + 1 / 4
  have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ (gamma * n) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hpoly0 := pow_le_pow_left₀ (by positivity) hsucc (n + 2)
  have hpoly : (((n + 1 : ℕ) : ℝ) ^ (n + 2)) ≤
      (2 : ℝ) ^ (gamma * n * (n + 2)) := by
    calc
      _ ≤ ((2 : ℝ) ^ (gamma * n)) ^ (n + 2) := hpoly0
      _ = _ := by
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        congr 1
  have hexp : gamma * (n : ℝ) * (n + 2) + ((n : ℝ) * s + Q) ≤ -(1 / 1000 : ℝ) * n := by
    have hnR : (100 : ℝ) * (s + 1) ≤ n := by exact_mod_cast hn100
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hs0 : (0 : ℝ) ≤ s := by positivity
    dsimp [gamma, Q]
    nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hnR), mul_nonneg hn0 hs0]
  have hpow :
      (2 : ℝ) ^ (gamma * (n : ℝ) * (n + 2)) * ((2 : ℝ) ^ ((n : ℝ) * s) * (2 : ℝ) ^ Q) ≤
        (2 : ℝ) ^ (-(1 / 1000 : ℝ) * n) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  unfold packetPureOrderScalar
  have hsum :
      (∑ p : RepeatedC3PureProfileIndex n,
        ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
            (((3 * (p.c : ℕ)).factorial : ℝ) *
              ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c))) /
          weightedBenchmark s n) ≤
      (Fintype.card (RepeatedC3PureProfileIndex n) : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) * s) *
          (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (n + 1)) * (2 : ℝ) ^ Q)) := by
    calc
      _ ≤ ∑ _p : RepeatedC3PureProfileIndex n,
          ((2 : ℝ) ^ ((n : ℝ) * s) *
            (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (n + 1)) * (2 : ℝ) ^ Q)) :=
        Finset.sum_le_sum (fun p _ => pureOrderSummand_le s p)
      _ = _ := by simp
  have hcard : (Fintype.card (RepeatedC3PureProfileIndex n) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) := by exact_mod_cast pureIndex_card_le n
  apply hsum.trans
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) * s) *
          (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (n + 1)) * (2 : ℝ) ^ Q)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity [euler_positive])
    _ = eulerProduct⁻¹ * ((((n + 1 : ℕ) : ℝ) ^ (n + 2)) *
        ((2 : ℝ) ^ ((n : ℝ) * s) * (2 : ℝ) ^ Q)) := by
      rw [pow_succ' _ (n + 1)]
      ring
    _ ≤ eulerProduct⁻¹ *
        ((2 : ℝ) ^ (gamma * n * (n + 2)) * ((2 : ℝ) ^ ((n : ℝ) * s) * (2 : ℝ) ^ Q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpoly (by positivity))
        (inv_nonneg.mpr euler_positive.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr euler_positive.le)

end SymmetricSubgroupAsymptotics.OrderMoments

end
