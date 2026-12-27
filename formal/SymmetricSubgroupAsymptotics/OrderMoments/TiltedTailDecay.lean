module

public import SymmetricSubgroupAsymptotics.OrderMoments.SummedExceptionalOrderEngine
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7B6RankTailDecay

@[expose] public section

/-!
# Decay of tilted rank tails with any factorial power

A rank-tail estimate counts the hot sources of degree `b` by a tilted subgroup count
`2^{-q c b} · s(b + 2q)`, where the tilt `q = q(b)` grows linearly in `b`. Square completion
leaves a quadratic deficit `d b²` against the benchmark. The deficit absorbs any fixed factorial
power `(b!)^k` and the polynomial loss of the pointing at a fixed width `w`
(`tiltedTail_eventually`). Hence the pointed tail decays exponentially
(`tiltedTail_exponentialBound`). In the weighted sums the hot sources are charged with `(b!)^s`
and the removed action with `|U|^s`, which raises `k` to `k + s` and keeps the decay
(`tiltedTail_orderExceptional`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu

/-- The tilted rank tail with factorial power `k`. -/
def tiltedTail (q : ℕ → ℕ) (c : ℝ) (k b : ℕ) : ℝ :=
  ((Nat.factorial b : ℕ) : ℝ) ^ k *
    ((2 : ℝ) ^ (-((q b : ℝ) * c * b)) * (subgroupCount (b + 2 * q b) : ℝ))

theorem tiltedTail_nonneg (q : ℕ → ℕ) (c : ℝ) (k b : ℕ) : 0 ≤ tiltedTail q c k b := by
  have hs : (0 : ℝ) ≤ subgroupCount (b + 2 * q b) := by
    exact_mod_cast (subgroupCount_pos _).le
  unfold tiltedTail
  positivity

theorem factorial_pow_mul_tiltedTail (q : ℕ → ℕ) (c : ℝ) (k s b : ℕ) :
    (b.factorial : ℝ) ^ s * tiltedTail q c k b = tiltedTail q c (k + s) b := by
  unfold tiltedTail
  rw [pow_add]
  push_cast
  ring

/-- The pointed tilted tail with any fixed factorial power keeps half of the deficit. -/
theorem tiltedTail_eventually
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (q : ℕ → ℕ) (c d : ℝ) (hd : 0 < d)
    (hq : ∀ b, 1 ≤ b → b + 2 * q b ≤ 3 * b)
    (hsquare : ∀ b : ℕ, ((b : ℝ) + 2 * q b) ^ 2 / 16 - (q b : ℝ) * c * b ≤
      (b : ℝ) ^ 2 / 16 - d * (b : ℝ) ^ 2 + 1 / 4)
    (w k : ℕ) (a F : ℝ) (ha : 1 ≤ a) (hF : 0 ≤ F) :
    ∀ᶠ b : ℕ in atTop,
      growingQuotientNormalizedPointing b w a * (F * tiltedTail q c k b) ≤
        (eulerProduct⁻¹ * F) * (2 : ℝ) ^ (-(d / 2) * (b : ℝ) ^ 2) := by
  let epsilon : ℝ := d / 72
  let gamma : ℝ := d / (8 * ((k : ℝ) + 4))
  have hepsilon : 0 < epsilon := by positivity
  have hgamma : 0 < gamma := by positivity
  have hkgamma : ((k : ℝ) + 4) * gamma = d / 8 := by
    dsimp only [gamma]
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcoarse epsilon hepsilon)
  obtain ⟨Ns, hNs⟩ := eventually_atTop.mp (eventually_succ_le_two_rpow hgamma)
  filter_upwards [eventually_ge_atTop (max (max N Ns) (max (w + 1) ⌈7 / d⌉₊))] with b hb
  let M : ℕ := b + 2 * q b
  let n : ℕ := b + w
  have hbN : N ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hbNs : Ns ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hbw : w + 1 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbd : ⌈7 / d⌉₊ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hb1 : 1 ≤ b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hbdR : 7 / d ≤ (b : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbd)
  have hdb : 7 ≤ d * b := by
    have := mul_le_mul_of_nonneg_left hbdR hd.le
    rwa [mul_div_cancel₀ _ hd.ne'] at this
  have hbM : b ≤ M := Nat.le_add_right _ _
  have hM3 : M ≤ 3 * b := hq b hb1
  have hM3R : (M : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast hM3
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hM2 : (M : ℝ) ^ 2 ≤ 9 * (b : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (3 * (b : ℝ) - M)]
  have hnb : b ≤ n := Nat.le_add_right _ _
  have hn2b : n ≤ 2 * b := by omega
  have hnR : (b : ℝ) ≤ n := by exact_mod_cast hnb
  have hn2bR : (n : ℝ) ≤ 2 * b := by exact_mod_cast hn2b
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hs := hN M (hbN.trans hbM)
  have hsucc := hNs n (hbNs.trans hnb)
  have hpoint0 := fusionWidthHot_pointing_denominator_le b w
  have hnpow : ((n + 1 : ℕ) : ℝ) ^ n ≤ (2 : ℝ) ^ (gamma * (n : ℝ) ^ 2) := by
    calc
      ((n + 1 : ℕ) : ℝ) ^ n ≤ ((2 : ℝ) ^ (gamma * n)) ^ n :=
        pow_le_pow_left₀ (by positivity) hsucc n
      _ = (2 : ℝ) ^ (gamma * (n : ℝ) ^ 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hpoint : growingQuotientNormalizedPointing b w a ≤
      eulerProduct⁻¹ * (2 : ℝ) ^ (gamma * (n : ℝ) ^ 2 +
        (-(n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4)) := by
    unfold growingQuotientNormalizedPointing
    have hnum : 0 ≤ (((b + w).factorial : ℝ) / (b.factorial : ℝ)) := by positivity
    calc
      _ ≤ (((b + w).factorial : ℝ) / (b.factorial : ℝ)) / exactBenchmark (b + w) :=
        div_le_div_of_nonneg_right (div_le_self hnum ha) (exactBenchmark_pos _).le
      _ ≤ _ := hpoint0
      _ = eulerProduct⁻¹ * ((((n + 1 : ℕ) : ℝ) ^ n) *
          (2 : ℝ) ^ (-(n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4)) := by
        dsimp only [n]
        push_cast
        ring
      _ ≤ eulerProduct⁻¹ * ((2 : ℝ) ^ (gamma * (n : ℝ) ^ 2) *
          (2 : ℝ) ^ (-(n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr euler_positive.le)
        exact mul_le_mul_of_nonneg_right hnpow (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hfac : ((b.factorial : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ ((k : ℝ) * gamma * (b : ℝ) ^ 2) := by
    have hfacR : ((b.factorial : ℕ) : ℝ) ≤ (((b + 1 : ℕ) : ℝ) ^ b) := by
      exact_mod_cast factorial_le_succ_pow b
    have hsuccb := hNs b hbNs
    calc
      ((b.factorial : ℕ) : ℝ) ^ k ≤ ((((b + 1 : ℕ) : ℝ) ^ b) ^ k) :=
        pow_le_pow_left₀ (by positivity) hfacR k
      _ = (((b + 1 : ℕ) : ℝ) ^ (k * b)) := by ring
      _ ≤ (((2 : ℝ) ^ (gamma * b)) ^ (k * b)) :=
        pow_le_pow_left₀ (by positivity) hsuccb _
      _ = (2 : ℝ) ^ ((k : ℝ) * gamma * (b : ℝ) ^ 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
  have hsq : (M : ℝ) ^ 2 / 16 - (q b : ℝ) * c * b ≤
      (b : ℝ) ^ 2 / 16 - d * (b : ℝ) ^ 2 + 1 / 4 := by
    simpa only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hsquare b
  have hexponent :
      (gamma * (n : ℝ) ^ 2 + (-(n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4)) +
        (k : ℝ) * gamma * (b : ℝ) ^ 2 + (-((q b : ℝ) * c * b)) +
        (1 / 16 + epsilon) * (M : ℝ) ^ 2 ≤ -(d / 2) * (b : ℝ) ^ 2 := by
    have hn2 : (b : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hb0 hnR 2
    have hn4 : (n : ℝ) ^ 2 ≤ 4 * (b : ℝ) ^ 2 :=
      calc (n : ℝ) ^ 2 ≤ (2 * (b : ℝ)) ^ 2 := pow_le_pow_left₀ hn0 hn2bR 2
        _ = 4 * (b : ℝ) ^ 2 := by ring
    have hg4 : gamma * (n : ℝ) ^ 2 ≤ gamma * (4 * (b : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hn4 hgamma.le
    have he9 : epsilon * (M : ℝ) ^ 2 ≤ d / 8 * (b : ℝ) ^ 2 :=
      calc epsilon * (M : ℝ) ^ 2 ≤ epsilon * (9 * (b : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hM2 hepsilon.le
        _ = d / 8 * (b : ℝ) ^ 2 := by dsimp only [epsilon]; ring
    have hkg : (k : ℝ) * gamma * (b : ℝ) ^ 2 + gamma * (4 * (b : ℝ) ^ 2) =
        d / 8 * (b : ℝ) ^ 2 := by
      rw [← hkgamma]
      ring
    have h7 : 7 * (b : ℝ) ≤ d * b * b := mul_le_mul_of_nonneg_right hdb hb0
    have hlin : 5 * (n : ℝ) / 8 + 1 / 2 ≤ d / 4 * (b : ℝ) ^ 2 := by
      have hbb : d * b * b = d * (b : ℝ) ^ 2 := by ring
      linarith
    have hsplit : (1 / 16 + epsilon) * (M : ℝ) ^ 2 =
        (M : ℝ) ^ 2 / 16 + epsilon * (M : ℝ) ^ 2 := by ring
    rw [hsplit]
    linarith
  have hconst : 0 ≤ eulerProduct⁻¹ * F :=
    mul_nonneg (inv_nonneg.mpr euler_positive.le) hF
  have hsource : F * tiltedTail q c k b ≤
      F * (2 : ℝ) ^ ((k : ℝ) * gamma * (b : ℝ) ^ 2) *
        ((2 : ℝ) ^ (-((q b : ℝ) * c * b)) * (2 : ℝ) ^ ((1 / 16 + epsilon) * (M : ℝ) ^ 2)) := by
    have hassoc : F * tiltedTail q c k b = F * ((Nat.factorial b : ℕ) : ℝ) ^ k *
        ((2 : ℝ) ^ (-((q b : ℝ) * c * b)) * (subgroupCount M : ℝ)) := by
      unfold tiltedTail
      ring
    rw [hassoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hfac hF)
      (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity) (by positivity)
  have hpointUpper : 0 ≤ eulerProduct⁻¹ * (2 : ℝ) ^ (gamma * (n : ℝ) ^ 2 +
      (-(n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4)) :=
    mul_nonneg (inv_nonneg.mpr euler_positive.le) (by positivity)
  calc
    _ ≤ (eulerProduct⁻¹ * (2 : ℝ) ^ (gamma * (n : ℝ) ^ 2 +
          (-(n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4))) *
        (F * (2 : ℝ) ^ ((k : ℝ) * gamma * (b : ℝ) ^ 2) *
          ((2 : ℝ) ^ (-((q b : ℝ) * c * b)) *
            (2 : ℝ) ^ ((1 / 16 + epsilon) * (M : ℝ) ^ 2))) :=
      mul_le_mul hpoint hsource (mul_nonneg hF (tiltedTail_nonneg q c k b)) hpointUpper
    _ = (eulerProduct⁻¹ * F) * (2 : ℝ) ^
        ((gamma * (n : ℝ) ^ 2 + (-(n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4)) +
          (k : ℝ) * gamma * (b : ℝ) ^ 2 + (-((q b : ℝ) * c * b)) +
          (1 / 16 + epsilon) * (M : ℝ) ^ 2) := by
      have h2 : (0 : ℝ) < 2 := by norm_num
      set e1 : ℝ := gamma * (n : ℝ) ^ 2 + (-(n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4)
      set e2 : ℝ := (k : ℝ) * gamma * (b : ℝ) ^ 2
      set e3 : ℝ := -((q b : ℝ) * c * b)
      set e4 : ℝ := (1 / 16 + epsilon) * (M : ℝ) ^ 2
      rw [Real.rpow_add h2 (e1 + e2 + e3), Real.rpow_add h2 (e1 + e2), Real.rpow_add h2 e1]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent) hconst

/-- The pointed tilted tail is an admissible exceptional scalar. -/
def tiltedTail_exponentialBound
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (q : ℕ → ℕ) (c d : ℝ) (hd : 0 < d)
    (hq : ∀ b, 1 ≤ b → b + 2 * q b ≤ 3 * b)
    (hsquare : ∀ b : ℕ, ((b : ℝ) + 2 * q b) ^ 2 / 16 - (q b : ℝ) * c * b ≤
      (b : ℝ) ^ 2 / 16 - d * (b : ℝ) ^ 2 + 1 / 4)
    (w k : ℕ) (a F : ℝ) (ha : 1 ≤ a) (hF : 0 ≤ F) :
    ExponentialScalarBound (fun b =>
      growingQuotientNormalizedPointing b w a * (F * tiltedTail q c k b)) := by
  let H := eventually_atTop.mp
    (tiltedTail_eventually hcoarse q c d hd hq hsquare w k a F ha hF)
  let N := Classical.choose H
  have hN := Classical.choose_spec H
  have hK : 0 ≤ eulerProduct⁻¹ * F := mul_nonneg (inv_nonneg.mpr euler_positive.le) hF
  refine
    { threshold := max N 1
      rate := d / 2
      constant := eulerProduct⁻¹ * F + 1
      rate_pos := by positivity
      constant_pos := by linarith
      bound := ?_ }
  intro b hb
  have hn : N ≤ b := (le_max_left _ _).trans hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (le_max_right _ _).trans hb
  have he : -(d / 2) * (b : ℝ) ^ 2 ≤ -(d / 2) * b := by
    have : (0 : ℝ) ≤ d / 2 * (b * (b - 1)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    nlinarith
  exact (hN b hn).trans (mul_le_mul (by linarith)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
    (by positivity) (by positivity))

/-- The weighted exceptional scalar `|U|^s` times the weighted pointing of a tilted tail
charged with `(b!)^s`. -/
def tiltedTail_orderExceptional {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (q : ℕ → ℕ) (c d : ℝ) (hd : 0 < d)
    (hq : ∀ b, 1 ≤ b → b + 2 * q b ≤ 3 * b)
    (hsquare : ∀ b : ℕ, ((b : ℝ) + 2 * q b) ^ 2 / 16 - (q b : ℝ) * c * b ≤
      (b : ℝ) ^ 2 / 16 - d * (b : ℝ) ^ 2 + 1 / 4)
    (k : ℕ) (F : ℝ) (hF : 0 ≤ F) (s : ℕ) :
    ExponentialScalarBound (fun b => (Nat.card U : ℝ) ^ s *
      weightedQuotientNormalizedPointing s b w
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
      ((b.factorial : ℝ) ^ s * (F * tiltedTail q c k b))) := by
  have ha : (1 : ℝ) ≤ Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
      (U : Set (Equiv.Perm (Fin w)))))
  refine ExponentialScalarBound.ofLe
    (tiltedTail_exponentialBound hcoarse q c d hd hq hsquare w (k + s) _ F ha hF)
    ((Nat.card U : ℝ) ^ s) (pow_pos (by exact_mod_cast Nat.card_pos) s) ?_
  intro b _
  have hfac : (b.factorial : ℝ) ^ s * (F * tiltedTail q c k b) =
      F * tiltedTail q c (k + s) b := by
    rw [← factorial_pow_mul_tiltedTail]
    ring
  rw [mul_assoc, hfac]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (weightedQuotientNormalizedPointing_le s b w (lt_of_lt_of_le one_pos ha))
    (mul_nonneg hF (tiltedTail_nonneg q c _ b))

/-- The pointed tilted tail charged with any factorial power `(b!)^t` decays. -/
def tiltedTail_rawExceptional {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (q : ℕ → ℕ) (c d : ℝ) (hd : 0 < d)
    (hq : ∀ b, 1 ≤ b → b + 2 * q b ≤ 3 * b)
    (hsquare : ∀ b : ℕ, ((b : ℝ) + 2 * q b) ^ 2 / 16 - (q b : ℝ) * c * b ≤
      (b : ℝ) ^ 2 / 16 - d * (b : ℝ) ^ 2 + 1 / 4)
    (k : ℕ) (F : ℝ) (hF : 0 ≤ F) (t : ℕ) :
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
      ((b.factorial : ℝ) ^ t * (F * tiltedTail q c k b))) := by
  have ha : (1 : ℝ) ≤ Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
      (U : Set (Equiv.Perm (Fin w)))))
  refine ExponentialScalarBound.ofLe
    (tiltedTail_exponentialBound hcoarse q c d hd hq hsquare w (k + t) _ F ha hF) 1 one_pos ?_
  intro b _
  have hfac : (b.factorial : ℝ) ^ t * (F * tiltedTail q c k b) =
      F * tiltedTail q c (k + t) b := by
    rw [← factorial_pow_mul_tiltedTail]
    ring
  rw [hfac, one_mul]

end SymmetricSubgroupAsymptotics.OrderMoments

end
