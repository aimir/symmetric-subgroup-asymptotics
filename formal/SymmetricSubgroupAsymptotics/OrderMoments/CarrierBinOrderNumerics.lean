module

public import SymmetricSubgroupAsymptotics.OrderMoments.CarrierBinOrderSum

@[expose] public section

/-!
# Decay of the order-weighted carrier bins

Each regime of a carrier bin, `n = R + 2a + 4T` and `S = 2a + 4T`, is exponentially small
against the weighted benchmark, even after an extra factor `2^{D S log(n+2)}` for any fixed `D`.
The weight costs `2^{s(1 + 2S) + O(s^2)}` and a polynomial factor, which this factor absorbs:
in the Hall regime through the `a n` reserve, in the reserve regime through the `T n` reserve,
and in the small-support regime because `S ≤ √n / 4`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter

namespace SymmetricSubgroupAsymptotics.OrderMoments.CarrierBinOrderNumerics

open BinaryMixtureNumerics BinaryCarrierParameterProfiles CarrierBinOrderSum

theorem two_four_pow (S s : ℕ) :
    ((2 : ℝ) * 4 ^ S) ^ s = (2 : ℝ) ^ ((s : ℝ) * (1 + 2 * (S : ℝ))) := by
  have h : (2 : ℝ) * 4 ^ S = 2 ^ (1 + 2 * S) := by
    rw [pow_add, pow_mul]
    norm_num
  rw [h, ← pow_mul, ← Real.rpow_natCast]
  push_cast
  ring_nf

theorem succ_pow_le (s k : ℕ) : ((s : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ ((k : ℝ) * s) := by
  have h : (s : ℝ) + 1 ≤ 2 ^ s := by exact_mod_cast Nat.lt_two_pow_self
  calc
    ((s : ℝ) + 1) ^ k ≤ ((2 : ℝ) ^ s) ^ k := by gcongr
    _ = _ := by rw [← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf

theorem one_le_log (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

theorem rpow_two_mul (x y : ℝ) : (2 : ℝ) ^ x * (2 : ℝ) ^ y = (2 : ℝ) ^ (x + y) :=
  (Real.rpow_add (by norm_num) x y).symm

/-! ### The Hall regime -/

/-- Hall absorption with a logarithmic cost per unit of the cyclic-four parameter. -/
theorem eventually_hall_with_log_cost (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ R c a u T : ℕ,
      n = R+2*a+4*T → c ≤ R → 1 ≤ a → u ≤ 7*T → 140*T ≤ a →
      (Real.exp 13 * 2 * (eulerProduct⁻¹)^6 * (2 : ℝ)^(1/4 : ℝ)) *
        hallPolynomial R c a u * (2*(n : ℝ))^(2*a+4*T) *
        (2 : ℝ)^(hallQuadratic R a u-(n : ℝ)^2/4) *
        (2 : ℝ)^(D*(a : ℝ)*Real.log ((n : ℝ)+2)) ≤
          (2 : ℝ)^(-(n : ℝ)/50) := by
  let A : ℝ := Real.exp 13 * 2 * (eulerProduct⁻¹)^6 * (2 : ℝ)^(1/4 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity [euler_positive]
  obtain ⟨K,hK,hpoly⟩ := polynomial_prefactor_le_rpow_log A hA 4
  have hconstant : 0 ≤ 28/Real.log 2 + K + D := by positivity
  filter_upwards [eventually_small_regime_exponent_le
      (28/Real.log 2+K+D) hconstant, eventually_ge_atTop 1] with n hdecay hn
  intro R c a u T hN hc ha hu hTa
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
      K*Real.log ((n : ℝ)+2) + D*(a : ℝ)*Real.log ((n : ℝ)+2) ≤
        -(n : ℝ)/50 := by
    calc
      _ ≤ (-a*(n : ℝ)/25+(28/Real.log 2)*a*Real.log ((n : ℝ)+2)) +
          K*a*Real.log ((n : ℝ)+2) + D*a*Real.log ((n : ℝ)+2) := by
        exact add_le_add (add_le_add hHall hKcost) le_rfl
      _ = -a*(n : ℝ)/25 +
          (28/Real.log 2+K+D)*a*Real.log ((n : ℝ)+2) := by ring
      _ ≤ _ := hdecay a ha'
  have hpoly : A*hallPolynomial R c a u ≤
      (2 : ℝ)^(K*Real.log ((n : ℝ)+2)) :=
    (mul_le_mul_of_nonneg_left (hallPolynomial_le n R c a u T hN hc hu hTa)
      hA.le).trans (hpoly n hn)
  have hnpos : 0 < 2*(n : ℝ) := by positivity
  have hshift := natpow_eq_two_rpow_log (2*(n : ℝ)) hnpos (2*a+4*T)
  change A * hallPolynomial R c a u * (2*(n : ℝ))^(2*a+4*T) *
      (2 : ℝ)^(hallQuadratic R a u-(n : ℝ)^2/4) *
      (2 : ℝ)^(D*(a : ℝ)*Real.log ((n : ℝ)+2)) ≤ _
  calc
    _ ≤ (2 : ℝ)^(K*Real.log ((n : ℝ)+2)) * (2*(n : ℝ))^(2*a+4*T) *
        (2 : ℝ)^(hallQuadratic R a u-(n : ℝ)^2/4) *
        (2 : ℝ)^(D*(a : ℝ)*Real.log ((n : ℝ)+2)) := by
      gcongr <;> positivity
    _ = (2 : ℝ)^(hallQuadratic R a u-(n : ℝ)^2/4 +
        (2*(a : ℝ)+4*T)*Real.log (2*(n : ℝ))/Real.log 2 +
        K*Real.log ((n : ℝ)+2) + D*(a : ℝ)*Real.log ((n : ℝ)+2)) := by
      rw [hshift, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

theorem hallPolynomial_shift_le (R s a u : ℕ) :
    hallPolynomial (R+s) (R+s) a u ≤ ((s : ℝ) + 1) ^ 3 * hallPolynomial R R a u := by
  unfold hallPolynomial
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have h1 : ((R + s : ℕ) : ℝ) + 1 ≤ ((s : ℝ) + 1) * ((R : ℝ) + 1) := by
    push_cast; nlinarith
  have h2 : ((R + s : ℕ) : ℝ) + u + a + 1 ≤ ((s : ℝ) + 1) * ((R : ℝ) + u + a + 1) := by
    push_cast; nlinarith
  calc
    _ ≤ (((s : ℝ) + 1) * ((R : ℝ) + 1)) * (((s : ℝ) + 1) * ((R : ℝ) + 1)) * ((a : ℝ) + 1) *
        (((s : ℝ) + 1) * ((R : ℝ) + u + a + 1)) := by
      gcongr
    _ = _ := by ring

theorem hallQuadratic_shift (R s a u : ℕ) :
    hallQuadratic (R+s) a u = hallQuadratic R a u + (s : ℝ) * ((R : ℝ) + a + u) / 2 +
      (s : ℝ) ^ 2 / 4 := by
  unfold hallQuadratic
  push_cast
  ring

theorem rpow_combine (x y z w : ℝ) :
    (2 : ℝ) ^ x * (2 : ℝ) ^ y * (2 : ℝ) ^ z / (2 : ℝ) ^ w = (2 : ℝ) ^ (x + y + z - w) := by
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_sub (by norm_num)]

theorem rpow_split (x y : ℝ) : (2 : ℝ) ^ (x + y) = (2 : ℝ) ^ x * (2 : ℝ) ^ y :=
  Real.rpow_add (by norm_num) x y

theorem log_shift_le (n s : ℕ) (hns : s ≤ n) :
    Real.log ((n : ℝ) + s + 2) ≤ 2 * Real.log ((n : ℝ) + 2) := by
  have hs : (s : ℝ) ≤ n := by exact_mod_cast hns
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := Real.log_pow ((n : ℝ) + 2) 2
  push_cast at h
  rw [← h]
  apply Real.log_le_log (by positivity)
  nlinarith

theorem hall_exponent_aux (s D L a T R S Q : ℝ) (hs : 0 ≤ s) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (ha : 1 ≤ a) (hT : 0 ≤ T) (hTa : 140 * T ≤ a) (hS : S = 2 * a + 4 * T) :
    3 * s + (D * S * L + s * (1 + 2 * S) + (Q + s * (R + a + 7 * T) / 2 + s ^ 2 / 4) -
      (((R + 2 * a + 4 * T) ^ 2 - 1) / 4 + s * (R + 2 * a + 4 * T) / 2)) ≤
    1/4 + (Q - (R + 2 * a + 4 * T) ^ 2 / 4) + (3 * D + 10 * s + s ^ 2) * a * L := by
  have hSa : S ≤ 3 * a := by rw [hS]; linarith
  have haL : 1 ≤ a * L := by nlinarith
  have hL0 : 0 ≤ L := by linarith
  have h1 : D * L * S ≤ D * L * (3 * a) := mul_le_mul_of_nonneg_left hSa (mul_nonneg hD hL0)
  have h2 : s * S ≤ s * (3 * a) := mul_le_mul_of_nonneg_left hSa hs
  have h3 : s * a ≤ s * (a * L) := mul_le_mul_of_nonneg_left (by nlinarith) hs
  have h4 : s * 1 ≤ s * (a * L) := mul_le_mul_of_nonneg_left haL hs
  have h5 : s ^ 2 * 1 ≤ s ^ 2 * (a * L) := mul_le_mul_of_nonneg_left haL (sq_nonneg s)
  have h6 : s * (3 * T) ≤ s * a := mul_le_mul_of_nonneg_left (by linarith) hs
  have h7 : 0 ≤ s ^ 2 := sq_nonneg s
  linarith

theorem reserve_exponent_aux (s D L L2 n S T K : ℝ) (hs : 0 ≤ s) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hL : 1 ≤ L) (hn : 1 ≤ n) (hsn : s ≤ n) (hS0 : 0 ≤ S) (hSn : S ≤ n)
    (hL2 : L2 ≤ 2 * L) (hL20 : 0 ≤ L2) :
    D * S * L + s * (1 + 2 * S) +
      ((n + s) ^ 2 / 4 - (29/656) * T * n + K * (n + s) * L2) -
        ((n ^ 2 - 1) / 4 + s * n / 2) ≤
      (n ^ 2 / 4 - (29/656) * T * n + (D + 3 * s + s ^ 2 + 4 * K) * n * L) -
        (n ^ 2 / 4 - 1/4) := by
  have hL0 : 0 ≤ L := by linarith
  have hnL : 1 ≤ n * L := by nlinarith
  have h1 : D * L * S ≤ D * L * n := mul_le_mul_of_nonneg_left hSn (mul_nonneg hD hL0)
  have h2 : s * S ≤ s * n := mul_le_mul_of_nonneg_left hSn hs
  have h3 : s * n ≤ s * (n * L) := mul_le_mul_of_nonneg_left (by nlinarith) hs
  have h4 : s * 1 ≤ s * (n * L) := mul_le_mul_of_nonneg_left hnL hs
  have h5 : s ^ 2 * 1 ≤ s ^ 2 * (n * L) := mul_le_mul_of_nonneg_left hnL (sq_nonneg s)
  have h6 : K * (n + s) * L2 ≤ K * (2 * n) * (2 * L) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK) hL2 hL20
    positivity
  have h7 : 0 ≤ s ^ 2 := sq_nonneg s
  linarith

theorem small_exponent_aux (s D L n S : ℝ) (hs : 0 ≤ s) (hS0 : 0 ≤ S) (hL : 1 ≤ L) :
    D * S * L + s * (1 + 2 * S) +
      ((n + s) ^ 2 / 4 - n / 2 + 1/2 + (211/192) * S ^ 2 + (14/3) * S + 49/3) -
        ((n ^ 2 - 1) / 4 + s * n / 2) ≤
      (s + s ^ 2 / 4 + 1/4) + (-n / 2 + 1/2 + (211/192) * S ^ 2 + (14/3) * S + 49/3) +
        (D + 2 * s) * S * L := by
  have h : s * S * 1 ≤ s * S * L := mul_le_mul_of_nonneg_left hL (mul_nonneg hs hS0)
  linarith

theorem small_cost_aux (c S L x n : ℝ) (hc : 0 ≤ c) (hS0 : 0 ≤ S) (hx0 : 0 ≤ x)
    (hx : x ^ 2 = n) (hS : 4 * S ≤ x) (hlog : c * L ≤ 1/2 * x) :
    c * S * L ≤ n / 8 := by
  have h1 : S * (c * L) ≤ S * (1/2 * x) := mul_le_mul_of_nonneg_left hlog hS0
  have h2 : (4 * S) * x ≤ x * x := mul_le_mul_of_nonneg_right hS hx0
  nlinarith

/-- The weighted Hall bins decay, after any fixed logarithmic cost per unit of support. -/
theorem eventually_hall (s : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ R a T : ℕ, n = R+2*a+4*T → 1 ≤ a → 140*T ≤ a →
      (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
        ((∑ᶠ H : PhysicalFamily R a T (Fin (2*(R+2*a+4*T))), (Nat.card H.1 : ℝ) ^ s) /
          weightedBenchmark s (2*(R+2*a+4*T))) ≤ (2 : ℝ) ^ (-(n : ℝ)/50) := by
  have hD' : 0 ≤ 3 * D + 10 * (s : ℝ) + (s : ℝ) ^ 2 := by positivity
  filter_upwards [eventually_hall_with_log_cost _ hD', eventually_ge_atTop 1] with n hn hn1
  intro R a T hN ha hTa
  have hbin := hall_bin_le s R a T
  rw [← hN] at hbin ⊢
  have hL : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log n hn1
  have hP0 : 0 ≤ hallPolynomial R R a (7*T) := by unfold hallPolynomial; positivity
  have hPP : hallPolynomial (R+s) (R+s) a (7*T) ≤
      (2 : ℝ) ^ ((3 : ℝ) * s) * hallPolynomial R R a (7*T) := by
    have h := succ_pow_le s 3
    push_cast at h
    exact (hallPolynomial_shift_le R s a (7*T)).trans (mul_le_mul_of_nonneg_right h hP0)
  have hQ' := hallQuadratic_shift R s a (7*T)
  have hG := weightedGaussianSum_lower s n
  have he : 0 < eulerProduct := euler_positive
  have hnum0 : 0 ≤ Real.exp 13 * (2 * (n : ℝ)) ^ (2*a+4*T) * ((2 : ℝ) * 4 ^ (2*a+4*T)) ^ s *
      BinaryCarrierHallProfiles.modelUpper (R+s) a T := by
    have := BinaryCarrierHallProfiles.modelUpper_nonneg (R+s) a T
    positivity
  have hreal : (n : ℝ) = (R : ℝ) + 2 * a + 4 * T := by rw [hN]; push_cast; ring
  have hexp := hall_exponent_aux (s : ℝ) D (Real.log ((n : ℝ) + 2)) (a : ℝ) (T : ℝ) (R : ℝ)
    ((2*a+4*T : ℕ) : ℝ) (hallQuadratic R a (7*T)) (Nat.cast_nonneg s) hD hL
    (by exact_mod_cast ha) (Nat.cast_nonneg T) (by exact_mod_cast hTa) (by push_cast; ring)
  rw [← hreal] at hexp
  have hE : 3 * (s : ℝ) + (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) +
      (s : ℝ) * (1 + 2 * ((2*a+4*T : ℕ) : ℝ)) + hallQuadratic (R+s) a (7*T) -
        (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2)) ≤
      1/4 + (hallQuadratic R a (7*T) - (n : ℝ) ^ 2 / 4) +
        (3 * D + 10 * (s : ℝ) + (s : ℝ) ^ 2) * a * Real.log ((n : ℝ) + 2) := by
    rw [hQ']
    push_cast at hexp ⊢
    linarith
  calc
    _ ≤ (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
        (Real.exp 13 * (2 * (n : ℝ)) ^ (2*a+4*T) * ((2 : ℝ) * 4 ^ (2*a+4*T)) ^ s *
          BinaryCarrierHallProfiles.modelUpper (R+s) a T / (weightedGaussianSum s n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbin (by positivity)
    _ ≤ (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
        (Real.exp 13 * (2 * (n : ℝ)) ^ (2*a+4*T) * ((2 : ℝ) * 4 ^ (2*a+4*T)) ^ s *
          BinaryCarrierHallProfiles.modelUpper (R+s) a T /
            (eulerProduct * (2 : ℝ) ^ (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2))) := by
      gcongr
    _ = (Real.exp 13 * 2 * (eulerProduct⁻¹) ^ 6) * hallPolynomial (R+s) (R+s) a (7*T) *
        (2 * (n : ℝ)) ^ (2*a+4*T) *
        ((2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
          (2 : ℝ) ^ ((s : ℝ) * (1 + 2 * ((2*a+4*T : ℕ) : ℝ))) *
          (2 : ℝ) ^ (hallQuadratic (R+s) a (7*T)) /
          (2 : ℝ) ^ (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2)) := by
      rw [two_four_pow]
      unfold BinaryCarrierHallProfiles.modelUpper
      field_simp
    _ = (Real.exp 13 * 2 * (eulerProduct⁻¹) ^ 6) * hallPolynomial (R+s) (R+s) a (7*T) *
        (2 * (n : ℝ)) ^ (2*a+4*T) *
        (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) +
          (s : ℝ) * (1 + 2 * ((2*a+4*T : ℕ) : ℝ)) + hallQuadratic (R+s) a (7*T) -
            (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2)) := by
      rw [rpow_combine]
    _ ≤ (Real.exp 13 * 2 * (eulerProduct⁻¹) ^ 6) *
        ((2 : ℝ) ^ ((3 : ℝ) * s) * hallPolynomial R R a (7*T)) *
        (2 * (n : ℝ)) ^ (2*a+4*T) *
        (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) +
          (s : ℝ) * (1 + 2 * ((2*a+4*T : ℕ) : ℝ)) + hallQuadratic (R+s) a (7*T) -
            (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2)) := by
      gcongr
    _ = (Real.exp 13 * 2 * (eulerProduct⁻¹) ^ 6) * hallPolynomial R R a (7*T) *
        (2 * (n : ℝ)) ^ (2*a+4*T) *
        (2 : ℝ) ^ (3 * (s : ℝ) + (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) +
          (s : ℝ) * (1 + 2 * ((2*a+4*T : ℕ) : ℝ)) + hallQuadratic (R+s) a (7*T) -
            (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2))) := by
      rw [rpow_split (3 * (s : ℝ))]
      ring
    _ ≤ (Real.exp 13 * 2 * (eulerProduct⁻¹) ^ 6) * hallPolynomial R R a (7*T) *
        (2 * (n : ℝ)) ^ (2*a+4*T) *
        (2 : ℝ) ^ (1/4 + (hallQuadratic R a (7*T) - (n : ℝ) ^ 2 / 4) +
          (3 * D + 10 * (s : ℝ) + (s : ℝ) ^ 2) * a * Real.log ((n : ℝ) + 2)) := by
      gcongr
      norm_num
    _ = (Real.exp 13 * 2 * (eulerProduct⁻¹)^6 * (2 : ℝ)^(1/4 : ℝ)) *
        hallPolynomial R R a (7*T) * (2*(n : ℝ))^(2*a+4*T) *
        (2 : ℝ)^(hallQuadratic R a (7*T)-(n : ℝ)^2/4) *
        (2 : ℝ)^((3 * D + 10 * (s : ℝ) + (s : ℝ) ^ 2)*(a : ℝ)*Real.log ((n : ℝ)+2)) := by
      rw [rpow_split, rpow_split]
      ring
    _ ≤ _ := hn R R a (7*T) T hN le_rfl ha le_rfl hTa

/-! ### The reserve regime -/

/-- The weighted reserve bins decay, after any fixed logarithmic cost per unit of support. -/
theorem eventually_reserve (s : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ R a T : ℕ, n = R+2*a+4*T → a < 140*T →
      Real.sqrt (n : ℝ)/4 < (2*a+4*T : ℕ) →
      (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
        ((∑ᶠ H : PhysicalFamily R a T (Fin (2*(R+2*a+4*T))), (Nat.card H.1 : ℝ) ^ s) /
          weightedBenchmark s (2*(R+2*a+4*T))) ≤
        (2 : ℝ) ^ (-(29/1490432)*(n : ℝ)) := by
  have hK := BinaryCarrierReserveEnvelope.constant_nonneg 12
  have hK' : 0 ≤ D + 3 * (s : ℝ) + (s : ℝ) ^ 2 + 4 * BinaryCarrierReserveEnvelope.constant 12 := by
    positivity
  filter_upwards [eventually_normalized_carrier_with_gaussian_lower
      eulerProduct euler_positive 0 _ hK', eventually_ge_atTop (max 1 s)] with n hn hn1
  intro R a T hN ha hcut
  have hn1' : 1 ≤ n := le_of_max_le_left hn1
  have hns : s ≤ n := le_of_max_le_right hn1
  have hbin := reserve_bin_le s R a T (by omega)
  rw [← hN] at hbin ⊢
  have hL : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log n hn1'
  have hG := weightedGaussianSum_lower s n
  have he : 0 < eulerProduct := euler_positive
  have hup0 : 0 ≤ reserveUpper s n T := by unfold reserveUpper; positivity
  have hexp := reserve_exponent_aux (s : ℝ) D (Real.log ((n : ℝ) + 2))
    (Real.log ((n : ℝ) + s + 2)) (n : ℝ) ((2*a+4*T : ℕ) : ℝ) (T : ℝ)
    (BinaryCarrierReserveEnvelope.constant 12) (Nat.cast_nonneg s) hD hK hL
    (by exact_mod_cast hn1') (by exact_mod_cast hns) (Nat.cast_nonneg _)
    (by exact_mod_cast (show 2*a+4*T ≤ n by omega)) (log_shift_le n s hns)
    (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
  calc
    _ ≤ (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
        (Real.exp 13 * (2 * (n : ℝ)) ^ (2*a+4*T) * ((2 : ℝ) * 4 ^ (2*a+4*T)) ^ s *
          reserveUpper s n T / (weightedGaussianSum s n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbin (by positivity)
    _ ≤ (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
        (Real.exp 13 * (2 * (n : ℝ)) ^ (2*a+4*T) * ((2 : ℝ) * 4 ^ (2*a+4*T)) ^ s *
          reserveUpper s n T /
            (eulerProduct * (2 : ℝ) ^ (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2))) := by
      gcongr
    _ = Real.exp 13 * eulerProduct⁻¹ * (2 * (n : ℝ)) ^ (2*a+4*T) *
        ((2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
          (2 : ℝ) ^ ((s : ℝ) * (1 + 2 * ((2*a+4*T : ℕ) : ℝ))) *
          (2 : ℝ) ^ (((n : ℝ) + s) ^ 2 / 4 - (29/656) * (T : ℝ) * (n : ℝ) +
            BinaryCarrierReserveEnvelope.constant 12 * ((n : ℝ) + s) *
              Real.log ((n : ℝ) + s + 2)) /
          (2 : ℝ) ^ (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2)) := by
      rw [two_four_pow]
      unfold reserveUpper
      field_simp
    _ = Real.exp 13 * eulerProduct⁻¹ * (2 * (n : ℝ)) ^ (2*a+4*T) *
        (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) +
          (s : ℝ) * (1 + 2 * ((2*a+4*T : ℕ) : ℝ)) +
          (((n : ℝ) + s) ^ 2 / 4 - (29/656) * (T : ℝ) * (n : ℝ) +
            BinaryCarrierReserveEnvelope.constant 12 * ((n : ℝ) + s) *
              Real.log ((n : ℝ) + s + 2)) -
          (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2)) := by
      rw [rpow_combine]
    _ ≤ Real.exp 13 * eulerProduct⁻¹ * (2 * (n : ℝ)) ^ (2*a+4*T) *
        (2 : ℝ) ^ (((n : ℝ) ^ 2 / 4 - (29/656) * (T : ℝ) * (n : ℝ) +
          (D + 3 * (s : ℝ) + (s : ℝ) ^ 2 + 4 * BinaryCarrierReserveEnvelope.constant 12) *
            (n : ℝ) * Real.log ((n : ℝ) + 2)) - ((n : ℝ) ^ 2 / 4 - 1/4)) := by
      gcongr
      norm_num
    _ = (Real.exp 13 * ((n : ℝ)+1)^0 * (2*(n : ℝ))^(2*a+4*T) *
        (2 : ℝ)^((n : ℝ)^2/4-(29/656)*(T : ℝ)*(n : ℝ)+
          (D + 3 * (s : ℝ) + (s : ℝ) ^ 2 + 4 * BinaryCarrierReserveEnvelope.constant 12) *
            (n : ℝ)*Real.log ((n : ℝ)+2))) /
        (eulerProduct*(2 : ℝ)^((n : ℝ)^2/4-1/4)) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      field_simp
    _ ≤ _ := hn R a T hN ha hcut

/-! ### The small-support regime -/

/-- The weighted small-support bins decay, after any fixed logarithmic cost per unit of
support. -/
theorem eventually_small (s : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ R a T : ℕ, n = R+2*a+4*T → 0 < 2*a+4*T →
      ((2*a+4*T : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ)/4 →
      (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
        ((∑ᶠ H : PhysicalFamily R a T (Fin (2*(R+2*a+4*T))), (Nat.card H.1 : ℝ) ^ s) /
          weightedBenchmark s (2*(R+2*a+4*T))) ≤ (2 : ℝ) ^ (-(n : ℝ)/8) := by
  have hA : 0 < Real.exp 13 * 4 * (eulerProduct⁻¹) ^ 8 * ((s : ℝ) + 1) ^ 5 *
      (2 : ℝ) ^ ((s : ℝ) + (s : ℝ) ^ 2 / 4 + 1/4) := by positivity [euler_positive]
  have hD2 : 0 ≤ D + 2 * (s : ℝ) := by positivity
  filter_upwards [eventually_small_support_prefactor_bound _ hA 5,
    eventually_log_error_le_sqrt (D + 2 * s) hD2 (by norm_num : (0 : ℝ) < 1/2),
    eventually_ge_atTop 1] with n hn hlogerr hn1
  intro R a T hN hSpos hcut
  have hbin := small_bin_le s R a T hSpos
  rw [← hN] at hbin ⊢
  have hL : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log n hn1
  have hG := weightedGaussianSum_lower s n
  have he : 0 < eulerProduct := euler_positive
  have hup0 := smallUpper_nonneg s n (2*a+4*T)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hpoly : ((n : ℝ) + s + 1) ^ 5 ≤ ((s : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 5 := by
    rw [← mul_pow]
    gcongr
    nlinarith
  have hexp := small_exponent_aux (s : ℝ) D (Real.log ((n : ℝ) + 2)) (n : ℝ)
    ((2*a+4*T : ℕ) : ℝ) hs0 (Nat.cast_nonneg _) hL
  have hcost := small_cost_aux (D + 2 * s) ((2*a+4*T : ℕ) : ℝ) (Real.log ((n : ℝ) + 2))
    (Real.sqrt n) n hD2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _) (Real.sq_sqrt hn0)
    (by linarith) hlogerr
  have hfinal := hn (2*a+4*T) hcut
  calc
    _ ≤ (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
        (Real.exp 13 * (2 * (n : ℝ)) ^ (2*a+4*T) * ((2 : ℝ) * 4 ^ (2*a+4*T)) ^ s *
          smallUpper s n (2*a+4*T) / (weightedGaussianSum s n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbin (by positivity)
    _ ≤ (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
        (Real.exp 13 * (2 * (n : ℝ)) ^ (2*a+4*T) * ((2 : ℝ) * 4 ^ (2*a+4*T)) ^ s *
          smallUpper s n (2*a+4*T) /
            (eulerProduct * (2 : ℝ) ^ (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2))) := by
      gcongr
    _ = Real.exp 13 * 4 * (eulerProduct⁻¹) ^ 8 * ((n : ℝ) + s + 1) ^ 5 *
        (2 * (n : ℝ)) ^ (2*a+4*T) *
        ((2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) *
          (2 : ℝ) ^ ((s : ℝ) * (1 + 2 * ((2*a+4*T : ℕ) : ℝ))) *
          (2 : ℝ) ^ (((n : ℝ) + s) ^ 2 / 4 - (n : ℝ) / 2 + 1/2 +
            (211/192) * ((2*a+4*T : ℕ) : ℝ) ^ 2 + (14/3) * ((2*a+4*T : ℕ) : ℝ) + 49/3) /
          (2 : ℝ) ^ (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2)) := by
      rw [two_four_pow]
      unfold smallUpper
      field_simp
    _ = Real.exp 13 * 4 * (eulerProduct⁻¹) ^ 8 * ((n : ℝ) + s + 1) ^ 5 *
        (2 * (n : ℝ)) ^ (2*a+4*T) *
        (2 : ℝ) ^ (D * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) +
          (s : ℝ) * (1 + 2 * ((2*a+4*T : ℕ) : ℝ)) +
          (((n : ℝ) + s) ^ 2 / 4 - (n : ℝ) / 2 + 1/2 +
            (211/192) * ((2*a+4*T : ℕ) : ℝ) ^ 2 + (14/3) * ((2*a+4*T : ℕ) : ℝ) + 49/3) -
          (((n : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * n / 2)) := by
      rw [rpow_combine]
    _ ≤ Real.exp 13 * 4 * (eulerProduct⁻¹) ^ 8 * (((s : ℝ) + 1) ^ 5 * ((n : ℝ) + 1) ^ 5) *
        (2 * (n : ℝ)) ^ (2*a+4*T) *
        (2 : ℝ) ^ (((s : ℝ) + (s : ℝ) ^ 2 / 4 + 1/4) +
          (-(n : ℝ) / 2 + 1/2 + (211/192) * ((2*a+4*T : ℕ) : ℝ) ^ 2 +
            (14/3) * ((2*a+4*T : ℕ) : ℝ) + 49/3) +
          (D + 2 * s) * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) := by
      gcongr
      norm_num
    _ = (Real.exp 13 * 4 * (eulerProduct⁻¹) ^ 8 * ((s : ℝ) + 1) ^ 5 *
          (2 : ℝ) ^ ((s : ℝ) + (s : ℝ) ^ 2 / 4 + 1/4) * ((n : ℝ)+1)^5 *
          (2*(n : ℝ))^(2*a+4*T) *
          (2 : ℝ)^(-(n : ℝ)/2+1/2+(211/192)*((2*a+4*T : ℕ) : ℝ)^2+
            (14/3)*((2*a+4*T : ℕ) : ℝ)+49/3)) *
        (2 : ℝ) ^ ((D + 2 * s) * ((2*a+4*T : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) := by
      rw [rpow_split, rpow_split]
      ring
    _ ≤ (2 : ℝ)^(-(n : ℝ)/4) * (2 : ℝ) ^ ((n : ℝ) / 8) := by
      gcongr
      norm_num
    _ = _ := by
      rw [← rpow_split]
      congr 1
      ring

end SymmetricSubgroupAsymptotics.OrderMoments.CarrierBinOrderNumerics
