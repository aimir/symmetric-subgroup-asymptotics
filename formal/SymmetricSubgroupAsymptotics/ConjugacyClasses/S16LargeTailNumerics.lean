module

public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16DecorationNumerics
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassBenchmark

@[expose] public section

/-!
# Numerics for the S16 residual subgroups with a large tail

A retained bin of support `2a + 4T > √n / 16`, after paying the S16 decoration and an extra
factor `2^{E n log(n + 2)}`, still decays like `2^{-rate n}` (`eventually_largeBin_le`). In the
Hall regime `140 T ≤ a` the reserve is `a n / 25` with `a > √n / 48`. In the carrier regime it is
`(29/656) T n` with `T > √n / 4544`. Both beat `n log n`.

The extra factor pays for the comparison of the two benchmarks:
`L_{2N} (N + 1)^3 ≤ 2^{(18 / log 2) N log(N + 2)} B~_0(2N)` (`exactBenchmark_mul_le`), since
`L_{2N} = (2N)! G_N C_N` and `B~_0(2N) = G_N c~_N` with `C_N ≤ (N + 1)^3` and `c~_N ≥ 1 / N!`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.S16LargeTailNumerics

open BinaryMixtureNumerics

/-- The decay rate of a large-tail bin. -/
def rate : ℝ := 29/5961728

theorem rate_pos : 0 < rate := by norm_num [rate]

theorem log_two_mul_add_two_le (n : ℕ) :
    Real.log ((2*n+2 : ℕ) : ℝ) ≤ 2 * Real.log ((n : ℝ)+2) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnpos : (0 : ℝ) < n+1 := by positivity
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ (n : ℝ)+2 by linarith)
  have hlogn := Real.log_le_log hnpos (show (n : ℝ)+1 ≤ (n : ℝ)+2 by linarith)
  have heq : (((2*n+2 : ℕ) : ℝ)) = 2*((n : ℝ)+1) := by push_cast; ring
  rw [heq, Real.log_mul (by norm_num) hnpos.ne']
  linarith

/-- A power of `2n + 2` with exponent at most `x`. -/
theorem natPow_le_rpow (n k : ℕ) (x : ℝ) (hk : (k : ℝ) ≤ x) :
    (((2*n+2)^k : ℕ) : ℝ) ≤ (2 : ℝ)^((2 / Real.log 2) * x * Real.log ((n : ℝ)+2)) := by
  have hbase : (0 : ℝ) < ((2*n+2 : ℕ) : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ Real.log (((2*n+2 : ℕ) : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n+2 by omega))
  have hL := log_two_mul_add_two_le n
  have hx : 0 ≤ x := (Nat.cast_nonneg k).trans hk
  rw [Nat.cast_pow, natpow_eq_two_rpow_log _ hbase]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc (k : ℝ) * Real.log (((2*n+2 : ℕ) : ℝ)) / Real.log 2
      ≤ (x * (2 * Real.log ((n : ℝ)+2))) / Real.log 2 :=
        div_le_div_of_nonneg_right (mul_le_mul hk hL hL0 hx) hlog2.le
    _ = _ := by ring

/-! ### The Hall regime -/

/-- Hall decay with a fixed `n log n` charge, once `a > √n / 48`. -/
theorem eventually_hall_exponent_le (C E : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 1 ≤ a → Real.sqrt (n : ℝ)/48 < a →
      -a*(n : ℝ)/25 + C*a*Real.log ((n : ℝ)+2) + E*(n : ℝ)*Real.log ((n : ℝ)+2) ≤
        -(n : ℝ)/100 := by
  filter_upwards [eventually_small_regime_exponent_le (2*C) (by positivity),
    eventually_log_error_le_sqrt E hE (by norm_num : (0 : ℝ) < 1/2400)] with n hsmall hlog
  intro a ha hsqrt
  have h1 := hsmall a ha
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 := mul_le_mul_of_nonneg_left hlog hn0
  have h3 := mul_le_mul_of_nonneg_right hsqrt.le hn0
  have h4 : E*(n : ℝ)*Real.log ((n : ℝ)+2) ≤ a*(n : ℝ)/50 := by linarith
  linarith

private theorem eventually_hall_with_extra (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ∀ᶠ n : ℕ in atTop, ∀ R c a u T : ℕ,
      n = R+2*a+4*T → c ≤ R → 1 ≤ a → u ≤ 7*T → 140*T ≤ a →
      Real.sqrt (n : ℝ)/48 < a →
      (Real.exp 13 * 2 * (eulerProduct⁻¹)^6 * (2 : ℝ)^(1/4 : ℝ)) *
        hallPolynomial R c a u * (2*(n : ℝ))^(2*a+4*T) *
        (2 : ℝ)^(hallQuadratic R a u-(n : ℝ)^2/4) *
        (2 : ℝ)^(D*(a : ℝ)*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2)) ≤
          (2 : ℝ)^(-(n : ℝ)/100) := by
  let A : ℝ := Real.exp 13 * 2 * (eulerProduct⁻¹)^6 * (2 : ℝ)^(1/4 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity [euler_positive]
  obtain ⟨K,hK,hpoly⟩ := polynomial_prefactor_le_rpow_log A hA 4
  have hconstant : 0 ≤ 28/Real.log 2 + K + D := by positivity
  filter_upwards [eventually_hall_exponent_le (28/Real.log 2+K+D) E hconstant hE,
    eventually_ge_atTop 1] with n hdecay hn
  intro R c a u T hN hc ha hu hTa h48
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) = (R : ℝ)+2*a+4*T := by exact_mod_cast hN
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hu' : (u : ℝ) ≤ 7*T := by exact_mod_cast hu
  have hTa' : (T : ℝ) ≤ (a : ℝ)/140 := by
    have h : 140*(T : ℝ) ≤ a := by exact_mod_cast hTa
    linarith
  have hHall := hall_exponent_with_critical_shift_le (R : ℝ) a u T
    (by positivity) ha' (by positivity) (by positivity) hu' hTa'
  rw [← hne] at hHall
  have hlog0 : 0 ≤ Real.log ((n : ℝ)+2) := Real.log_nonneg (by linarith)
  have hKcost : K*Real.log ((n : ℝ)+2) ≤
      K*(a : ℝ)*Real.log ((n : ℝ)+2) := by
    have h := mul_le_mul_of_nonneg_right ha' (mul_nonneg hK hlog0)
    nlinarith only [h]
  have hexponent : hallQuadratic R a u-(n : ℝ)^2/4 +
      (2*(a : ℝ)+4*T)*Real.log (2*(n : ℝ))/Real.log 2 +
      K*Real.log ((n : ℝ)+2) + D*(a : ℝ)*Real.log ((n : ℝ)+2) +
      E*(n : ℝ)*Real.log ((n : ℝ)+2) ≤ -(n : ℝ)/100 := by
    calc
      _ ≤ (-a*(n : ℝ)/25+(28/Real.log 2)*a*Real.log ((n : ℝ)+2)) +
          K*a*Real.log ((n : ℝ)+2) + D*a*Real.log ((n : ℝ)+2) +
          E*(n : ℝ)*Real.log ((n : ℝ)+2) := by
        exact add_le_add (add_le_add (add_le_add hHall hKcost) le_rfl) le_rfl
      _ = -a*(n : ℝ)/25 +
          (28/Real.log 2+K+D)*a*Real.log ((n : ℝ)+2) +
          E*(n : ℝ)*Real.log ((n : ℝ)+2) := by ring
      _ ≤ _ := hdecay a ha' h48
  have hpoly : A*hallPolynomial R c a u ≤
      (2 : ℝ)^(K*Real.log ((n : ℝ)+2)) :=
    (mul_le_mul_of_nonneg_left (hallPolynomial_le n R c a u T hN hc hu hTa)
      hA.le).trans (hpoly n hn)
  have hnpos : 0 < 2*(n : ℝ) := by positivity
  have hshift := natpow_eq_two_rpow_log (2*(n : ℝ)) hnpos (2*a+4*T)
  change A * hallPolynomial R c a u * (2*(n : ℝ))^(2*a+4*T) *
      (2 : ℝ)^(hallQuadratic R a u-(n : ℝ)^2/4) *
      (2 : ℝ)^(D*(a : ℝ)*Real.log ((n : ℝ)+2)) *
      (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2)) ≤ _
  calc
    _ ≤ (2 : ℝ)^(K*Real.log ((n : ℝ)+2)) * (2*(n : ℝ))^(2*a+4*T) *
        (2 : ℝ)^(hallQuadratic R a u-(n : ℝ)^2/4) *
        (2 : ℝ)^(D*(a : ℝ)*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2)) := by
      gcongr <;> positivity
    _ = (2 : ℝ)^(hallQuadratic R a u-(n : ℝ)^2/4 +
        (2*(a : ℝ)+4*T)*Real.log (2*(n : ℝ))/Real.log 2 +
        K*Real.log ((n : ℝ)+2) + D*(a : ℝ)*Real.log ((n : ℝ)+2) +
        E*(n : ℝ)*Real.log ((n : ℝ)+2)) := by
      rw [hshift, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

/-- A Hall bin with `a > √n / 48`, after the S16 decoration and the extra charge. -/
theorem eventually_hall_bin_le (E : ℝ) (hE : 0 ≤ E) :
    ∀ᶠ n : ℕ in atTop, ∀ R a T Cold : ℕ,
      R+2*a+4*T = n → 1 ≤ a → 140*T ≤ a → Real.sqrt (n : ℝ)/48 < a →
      Cold ≤ 4*(2*a+4*T) →
      (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2)) *
        ((((2*n+2)^(20*Cold) : ℕ) : ℝ) *
          ((Nat.card (BinaryCarrierParameterProfiles.PhysicalFamily R a T (Fin (2*n))) : ℝ) /
            exactBenchmark (2*n))) ≤
        (2 : ℝ)^(-(n : ℝ)/100) := by
  have hD : 0 ≤ (480 / Real.log 2 : ℝ) := by positivity
  filter_upwards [eventually_hall_with_extra (480 / Real.log 2) E hD hE] with n hn
  intro R a T Cold hN ha hTa h48 hret
  have hdec : (((2*n+2)^(20*Cold) : ℕ) : ℝ) ≤
      (2 : ℝ)^((480 / Real.log 2)*(a : ℝ)*Real.log ((n : ℝ)+2)) := by
    have hk : ((20*Cold : ℕ) : ℝ) ≤ 240*(a : ℝ) := by
      have : 20*Cold ≤ 240*a := by omega
      exact_mod_cast this
    refine (natPow_le_rpow n (20*Cold) (240*(a : ℝ)) hk).trans_eq ?_
    congr 1
    ring
  have hphysical := BinaryCarrierParameterProfiles.card_div_benchmark_le_weightedSum R a T
  have hweighted := BinaryCarrierHallProfiles.weightedSum_div_le R a T
  have hraw := hphysical.trans hweighted
  rw [hN] at hraw
  have hmul := mul_le_mul hdec hraw
    (by exact div_nonneg (Nat.cast_nonneg _) (exactBenchmark_pos _).le)
    (by positivity)
  have h := hn R R a (7*T) T hN.symm le_rfl ha le_rfl hTa h48
  have hpowers :
      (2 : ℝ)^(hallQuadratic R a (7*T)) /
          (2 : ℝ)^((n : ℝ)^2/4-1/4) =
        (2 : ℝ)^(1/4 : ℝ) *
          (2 : ℝ)^(hallQuadratic R a (7*T)-(n : ℝ)^2/4) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans ?_
  calc
    _ = (Real.exp 13 * 2 * (eulerProduct⁻¹)^6) *
        hallPolynomial R R a (7*T) * (2*(n : ℝ))^(2*a+4*T) *
        ((2 : ℝ)^(hallQuadratic R a (7*T)) /
          (2 : ℝ)^((n : ℝ)^2/4-1/4)) *
        (2 : ℝ)^((480 / Real.log 2)*(a : ℝ)*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2)) := by
      simp only [BinaryCarrierHallProfiles.modelUpper, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (Real.exp 13 * 2 * (eulerProduct⁻¹)^6 * (2 : ℝ)^(1/4 : ℝ)) *
        hallPolynomial R R a (7*T) * (2*(n : ℝ))^(2*a+4*T) *
        (2 : ℝ)^(hallQuadratic R a (7*T)-(n : ℝ)^2/4) *
        (2 : ℝ)^((480 / Real.log 2)*(a : ℝ)*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2)) := by
      rw [hpowers]
      ring
    _ ≤ _ := h

/-! ### The carrier regime -/

/-- A carrier bin of support `> √n / 16`, after the S16 decoration and the extra charge. -/
theorem eventually_reserve_bin_le (E : ℝ) (hE : 0 ≤ E) :
    ∀ᶠ n : ℕ in atTop, ∀ R a T Cold : ℕ,
      R+2*a+4*T = n → a < 140*T →
      Real.sqrt (n : ℝ)/16 < (2*a+4*T : ℕ) → Cold ≤ 4*(2*a+4*T) →
      (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2)) *
        ((((2*n+2)^(20*Cold) : ℕ) : ℝ) *
          ((Nat.card (BinaryCarrierParameterProfiles.PhysicalFamily R a T (Fin (2*n))) : ℝ) /
            exactBenchmark (2*n))) ≤
        (2 : ℝ)^(-rate*(n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < Real.exp 13 * eulerProduct⁻¹ * (2 : ℝ)^(1/4 : ℝ) := by
    positivity [euler_positive]
  obtain ⟨J, hJ, hpoly⟩ := polynomial_prefactor_le_rpow_log _ hA 0
  have hK := BinaryCarrierReserveEnvelope.constant_nonneg 12
  have hD : 0 ≤ (160 / Real.log 2 : ℝ) := by positivity
  have h2 : 0 ≤ (2 / Real.log 2 : ℝ) := by positivity
  have hconstant : 0 ≤ BinaryCarrierReserveEnvelope.constant 12 + 160 / Real.log 2 + E +
      2 / Real.log 2 + J := by linarith
  filter_upwards [eventually_large_regime_exponent_le_of_cutoff _ hconstant 16 (by norm_num),
      eventually_ge_atTop 1] with n hdecay hn1
  intro R a T Cold hN ha hcut hret
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hS : 2*a+4*T ≤ n := by omega
  have hdec : (((2*n+2)^(20*Cold) : ℕ) : ℝ) ≤
      (2 : ℝ)^((160 / Real.log 2)*(n : ℝ)*Real.log ((n : ℝ)+2)) := by
    have hk : ((20*Cold : ℕ) : ℝ) ≤ 80*(n : ℝ) := by
      have : 20*Cold ≤ 80*n := by omega
      exact_mod_cast this
    refine (natPow_le_rpow n (20*Cold) (80*(n : ℝ)) hk).trans_eq ?_
    congr 1
    ring
  have hraw := BinaryCarrierReserveProfiles.card_div_benchmark_le_envelope R a T
    (by omega : 1 ≤ R+2*a+4*T)
  rw [hN] at hraw
  have hlarge : (a : ℝ)/140 < T := by
    have h : (a : ℝ) < 140*T := by exact_mod_cast ha
    linarith
  have hsupp' : Real.sqrt (n : ℝ)/16 < 2*(a : ℝ)+4*T := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcut
  have hshift_le : 2*(a : ℝ)+4*T ≤ (n : ℝ) := by exact_mod_cast hS
  have hshiftcost := critical_shift_log_cost_le (n : ℝ) (2*(a : ℝ)+4*T) (n : ℝ) hnreal
    (by positivity) hshift_le
  have hlog0 : 0 ≤ Real.log ((n : ℝ)+2) := Real.log_nonneg (by linarith)
  have hpolycost : J*Real.log ((n : ℝ)+2) ≤ J*(n : ℝ)*Real.log ((n : ℝ)+2) := by
    have h := mul_le_mul_of_nonneg_right hnreal (mul_nonneg hJ hlog0)
    nlinarith only [h]
  have hr : (29:ℝ)/(372608*16) = rate := by norm_num [rate]
  have hd := hdecay a T hlarge hsupp'
  rw [hr] at hd
  have hexponent : -(29/656)*(T : ℝ)*(n : ℝ) +
      (BinaryCarrierReserveEnvelope.constant 12 + 160 / Real.log 2 + E)*(n : ℝ)*
        Real.log ((n : ℝ)+2) +
      (2*(a : ℝ)+4*T)*Real.log (2*(n : ℝ))/Real.log 2 + J*Real.log ((n : ℝ)+2) ≤
        -rate*(n : ℝ) := by
    calc _ ≤ -(29/656)*(T : ℝ)*(n : ℝ) +
          (BinaryCarrierReserveEnvelope.constant 12 + 160 / Real.log 2 + E)*(n : ℝ)*
            Real.log ((n : ℝ)+2) +
          (2/Real.log 2)*(n : ℝ)*Real.log ((n : ℝ)+2) + J*(n : ℝ)*Real.log ((n : ℝ)+2) := by
          linarith
      _ = -(29/656)*(T : ℝ)*(n : ℝ) + (BinaryCarrierReserveEnvelope.constant 12 +
          160 / Real.log 2 + E + 2/Real.log 2 + J)*(n : ℝ)*Real.log ((n : ℝ)+2) := by ring
      _ ≤ _ := hd
  have hnpos : 0 < 2*(n : ℝ) := by linarith
  have hshift : (2*(n : ℝ))^(2*a+4*T) =
      (2 : ℝ)^((2*(a : ℝ)+4*T)*Real.log (2*(n : ℝ))/Real.log 2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      natpow_eq_two_rpow_log (2*(n : ℝ)) hnpos (2*a+4*T)
  have hA' := hpoly n hn1
  rw [pow_zero, mul_one] at hA'
  have hpowers :
      (2 : ℝ)^((n : ℝ)^2/4-(29/656)*(T : ℝ)*(n : ℝ)+
          BinaryCarrierReserveEnvelope.constant 12*(n : ℝ)*Real.log ((n : ℝ)+2)) /
        (2 : ℝ)^((n : ℝ)^2/4-1/4) =
      (2 : ℝ)^(1/4 : ℝ) * (2 : ℝ)^(-(29/656)*(T : ℝ)*(n : ℝ)+
          BinaryCarrierReserveEnvelope.constant 12*(n : ℝ)*Real.log ((n : ℝ)+2)) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hmul := mul_le_mul hdec hraw
    (by exact div_nonneg (Nat.cast_nonneg _) (exactBenchmark_pos _).le)
    (by positivity)
  refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans ?_
  calc
    _ = (Real.exp 13 * eulerProduct⁻¹) * (2*(n : ℝ))^(2*a+4*T) *
        ((2 : ℝ)^((n : ℝ)^2/4-(29/656)*(T : ℝ)*(n : ℝ)+
          BinaryCarrierReserveEnvelope.constant 12*(n : ℝ)*Real.log ((n : ℝ)+2)) /
          (2 : ℝ)^((n : ℝ)^2/4-1/4)) *
        (2 : ℝ)^((160 / Real.log 2)*(n : ℝ)*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2)) := by
      simp only [BinaryCarrierReserveProfiles.envelope, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (Real.exp 13 * eulerProduct⁻¹ * (2 : ℝ)^(1/4 : ℝ)) * (2*(n : ℝ))^(2*a+4*T) *
        ((2 : ℝ)^(-(29/656)*(T : ℝ)*(n : ℝ)+
          BinaryCarrierReserveEnvelope.constant 12*(n : ℝ)*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^((160 / Real.log 2)*(n : ℝ)*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2))) := by
      rw [hpowers]
      ring
    _ ≤ (2 : ℝ)^(J*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^((2*(a : ℝ)+4*T)*Real.log (2*(n : ℝ))/Real.log 2) *
        ((2 : ℝ)^(-(29/656)*(T : ℝ)*(n : ℝ)+
          BinaryCarrierReserveEnvelope.constant 12*(n : ℝ)*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^((160 / Real.log 2)*(n : ℝ)*Real.log ((n : ℝ)+2)) *
        (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2))) := by
      rw [hshift]
      gcongr
    _ = (2 : ℝ)^(-(29/656)*(T : ℝ)*(n : ℝ) +
        (BinaryCarrierReserveEnvelope.constant 12 + 160 / Real.log 2 + E)*(n : ℝ)*
          Real.log ((n : ℝ)+2) +
        (2*(a : ℝ)+4*T)*Real.log (2*(n : ℝ))/Real.log 2 + J*Real.log ((n : ℝ)+2)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

/-! ### Large bins -/

/-- Every retained bin of support `> √n / 16`, after the S16 decoration and an extra
`2^{E n log(n + 2)}`, is at most `2^{-rate n}`. -/
theorem eventually_largeBin_le (E : ℝ) (hE : 0 ≤ E) :
    ∀ᶠ n : ℕ in atTop, ∀ R a T Cold : ℕ,
      R+2*a+4*T = n → Real.sqrt (n : ℝ)/16 < (2*a+4*T : ℕ) → Cold ≤ 4*(2*a+4*T) →
      (2 : ℝ)^(E*(n : ℝ)*Real.log ((n : ℝ)+2)) *
        ((((2*n+2)^(20*Cold) : ℕ) : ℝ) *
          ((Nat.card (BinaryCarrierParameterProfiles.PhysicalFamily R a T (Fin (2*n))) : ℝ) /
            exactBenchmark (2*n))) ≤
        (2 : ℝ)^(-rate*(n : ℝ)) := by
  filter_upwards [eventually_hall_bin_le E hE, eventually_reserve_bin_le E hE] with n hhall hres
  intro R a T Cold hN hsupp hret
  by_cases hTa : 140*T ≤ a
  · have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · exfalso
        have hT : T = 0 := by omega
        rw [h, hT] at hsupp
        simp only [mul_zero, add_zero, Nat.cast_zero] at hsupp
        linarith [Real.sqrt_nonneg (n : ℝ)]
      · exact h
    have hsupp' : Real.sqrt (n : ℝ)/16 < 2*(a : ℝ)+4*T := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hsupp
    have hTa' : 140*(T : ℝ) ≤ a := by exact_mod_cast hTa
    have h48 : Real.sqrt (n : ℝ)/48 < a := by
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      linarith
    refine (hhall R a T Cold hN ha hTa h48 hret).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    norm_num [rate]
    nlinarith
  · exact hres R a T Cold hN (Nat.lt_of_not_ge hTa) hsupp hret

/-! ### The two benchmarks -/

theorem criticalCoefficient_le (N : ℕ) : (criticalCoefficient N : ℝ) ≤ ((N : ℝ)+1)^3 := by
  have h : criticalCoefficient N ≤ ((N : ℚ)+1)^3 := by
    unfold criticalCoefficient
    calc _ ≤ ∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
          ∑ d ∈ Finset.range (N+1), (1 : ℚ) := by
          gcongr with a _ b _ d _
          split_ifs
          · rw [div_le_one (by positivity)]
            have : (1 : ℚ) ≤ ((2^a * a.factorial * 6^b * b.factorial * 384^d * d.factorial : ℕ) :
                ℚ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
            push_cast at this
            exact this
          · norm_num
      _ = ((N : ℚ)+1)^3 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast
          ring
  exact_mod_cast h

theorem inv_factorial_le_classCoefficient (N : ℕ) :
    ((N.factorial : ℝ))⁻¹ ≤ classCoefficient N := by
  have hp : (⟨N, 0, 0, 0⟩ : CriticalProfile) ∈ criticalProfiles N := by
    rw [mem_criticalProfiles]
    simp [CriticalProfile.rank]
  have h := Finset.single_le_sum (f := fun p : CriticalProfile ↦ (p.classWeight : ℝ))
    (fun p _ ↦ by
      have : (0 : ℚ) ≤ p.classWeight := by unfold CriticalProfile.classWeight; positivity
      exact_mod_cast this) hp
  unfold classCoefficient
  refine le_of_eq_of_le ?_ h
  simp [CriticalProfile.classWeight]

/-- The labelled benchmark, times `(N + 1)^3`, against the class benchmark. -/
theorem exactBenchmark_mul_le (N : ℕ) :
    exactBenchmark (2*N) * ((N : ℝ)+1)^3 ≤
      (2 : ℝ)^((18/Real.log 2)*(N : ℝ)*Real.log ((N : ℝ)+2)) * classBenchmark 0 (2*N) := by
  have hm : halfDegree (2 * N) = N := by unfold halfDegree; omega
  have hp : parity (2 * N) = 0 := by unfold parity; omega
  have hpc : parityCoefficient (2*N) = criticalCoefficient N := by
    unfold parityCoefficient
    rw [hm, hp]
    simp
  rw [classBenchmark_zero_even]
  unfold exactBenchmark
  rw [hm, hpc]
  have hnat : (2*N).factorial * N.factorial * (N+1)^6 ≤ (2*N+2)^(9*N) := by
    by_cases hN : N = 0
    · subst hN
      norm_num
    have h1 : (2*N).factorial ≤ (2*N+2)^(2*N) :=
      (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
    have h2 : N.factorial ≤ (2*N+2)^N :=
      (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
    have h3 : (N+1)^6 ≤ (2*N+2)^(6*N) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc (2*N).factorial * N.factorial * (N+1)^6
        ≤ (2*N+2)^(2*N) * (2*N+2)^N * (2*N+2)^(6*N) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = (2*N+2)^(9*N) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
  have hreal : ((2*N).factorial : ℝ) * N.factorial * ((N : ℝ)+1)^6 ≤
      (2 : ℝ)^((18/Real.log 2)*(N : ℝ)*Real.log ((N : ℝ)+2)) := by
    have h := natPow_le_rpow N (9*N) (9*(N : ℝ)) (by push_cast; exact le_rfl)
    refine le_trans ?_ (h.trans_eq ?_)
    · exact_mod_cast hnat
    · congr 1
      ring
  have hcrit := criticalCoefficient_le N
  have hclass := inv_factorial_le_classCoefficient N
  have hfact : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hG : (0 : ℝ) ≤ (binaryGaussianSum N : ℝ) := by
    exact_mod_cast (binaryGaussianSum_pos N).le
  calc ((2*N).factorial : ℝ) * (binaryGaussianSum N : ℝ) * (criticalCoefficient N : ℝ) *
        ((N : ℝ)+1)^3
      ≤ ((2*N).factorial : ℝ) * (binaryGaussianSum N : ℝ) * ((N : ℝ)+1)^3 *
        ((N : ℝ)+1)^3 := by gcongr
    _ = (binaryGaussianSum N : ℝ) * (((2*N).factorial : ℝ) * N.factorial * ((N : ℝ)+1)^6) *
        (N.factorial : ℝ)⁻¹ := by
        rw [show (binaryGaussianSum N : ℝ) * (((2*N).factorial : ℝ) * N.factorial *
            ((N : ℝ)+1)^6) * (N.factorial : ℝ)⁻¹ = ((2*N).factorial : ℝ) *
            (binaryGaussianSum N : ℝ) * ((N : ℝ)+1)^3 * ((N : ℝ)+1)^3 *
            ((N.factorial : ℝ) * (N.factorial : ℝ)⁻¹) by ring, mul_inv_cancel₀ hfact.ne',
          mul_one]
    _ ≤ (binaryGaussianSum N : ℝ) *
        (2 : ℝ)^((18/Real.log 2)*(N : ℝ)*Real.log ((N : ℝ)+2)) * classCoefficient N :=
        mul_le_mul (mul_le_mul_of_nonneg_left hreal hG) hclass (by positivity) (by positivity)
    _ = _ := by ring

end SymmetricSubgroupAsymptotics.S16LargeTailNumerics
