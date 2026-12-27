module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ZeroCutClassEnvelope
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryWideOrderSum

@[expose] public section

/-!
# The class row of the wide binary orbit sector

The class form of `OrderMoments.WeightedWideRow` and `OrderMoments.BinaryWideOrderSum`. An entry
at half-width `h` has the class direct kernel `classDirectKernel` with coefficient `c · D`, where
`c = |U|^s` for the original action `U ≤ S_{2h}` and `D` is the zero-cut lift constant. The
menu mass bounds `∑ D / a` with the normalizer `a = |N_{S_{2h}}(U)|`, so each entry is
`(c · a) · (D / a)` with `c · a ≤ (2h)^{2h(s+1)}` (`factor_mul_divisor_le`). The class pointing
ratio has the same bound as the weighted one (`classPointingRatio_le`), so the per-width bound
decays like `2^{-h n/128}` and the row decays like `2^{-n/16}` (`classBinaryWideRow_decay`).

The wide sector is bounded by the row against the class moment ratios
(`wide_classRecurrence`): each action contributes its zero-cut class envelope
(`ZeroCutClass.orbitFamily_classRatio_le`), one entry per normal subgroup.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.WideClassRow

open OrderMoments

private theorem pointing_identity (s b h r : ℕ) (hr : r ≤ h) (D e : ℝ) :
    classDirectKernel s b h (2 * r) D e =
      (((b + 2 * r).factorial : ℝ) / (b.factorial : ℝ)) *
        classPointingRatio s (b + 2 * r) (h - r) * D *
          (2 : ℝ) ^ (((((2 * h : ℕ) : ℝ) - ((2 * r : ℕ) : ℝ) - 16 * e) / 8) * (b : ℝ)) := by
  have hn : b + 2 * r + 2 * (h - r) = b + 2 * h := by omega
  unfold classDirectKernel fusionLocalFactor classPointingRatio
  rw [hn]
  ring

/-- The class form of `weightedDirectKernel_le_uniform`. -/
theorem classDirectKernel_le_uniform (s b h r : ℕ) (hr : r ≤ h) {D e : ℝ} (hD : 0 ≤ D) :
    classDirectKernel s b h (2 * r) D e ≤
      (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * D) *
        ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + r + 1) *
          (2 : ℝ) ^ (-2 * e * (b : ℝ) - ((h : ℝ) ^ 2 - (r : ℝ) ^ 2) / 4 +
            ((h : ℝ) - (r : ℝ) + 1) / 4)) := by
  have hn : b + 2 * r + 2 * (h - r) = b + 2 * h := by omega
  have hpoint := classPointingRatio_le s (b + 2 * r) (h - r)
  rw [hn] at hpoint
  have hpoly :
      ((b + 2 * r : ℕ) : ℝ) ^ (2 * r) * ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h - r + 1) ≤
        ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + r + 1) := by
    have hbase : ((b + 2 * r : ℕ) : ℝ) ≤ ((b + 2 * h + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show b + 2 * r ≤ b + 2 * h + 1 by omega)
    calc
      _ ≤ ((b + 2 * h + 1 : ℕ) : ℝ) ^ (2 * r) * ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h - r + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase (2 * r))
          (by positivity)
      _ = _ := by
        rw [← pow_add]
        congr 1
        omega
  have hexp :
      (((h - r : ℕ) : ℝ) + 1) / 4 +
        (-((h - r : ℕ) : ℝ) * ((b + 2 * r : ℕ) : ℝ) / 4 - ((h - r : ℕ) : ℝ) ^ 2 / 4) +
          ((((2 * h : ℕ) : ℝ) - ((2 * r : ℕ) : ℝ) - 16 * e) / 8) * (b : ℝ) =
        -2 * e * (b : ℝ) - ((h : ℝ) ^ 2 - (r : ℝ) ^ 2) / 4 + ((h : ℝ) - (r : ℝ) + 1) / 4 := by
    push_cast [Nat.cast_sub hr]
    ring
  have hφ := euler_positive
  calc
    _ = (((b + 2 * r).factorial : ℝ) / (b.factorial : ℝ)) *
        classPointingRatio s (b + 2 * r) (h - r) * D *
          (2 : ℝ) ^ (((((2 * h : ℕ) : ℝ) - ((2 * r : ℕ) : ℝ) - 16 * e) / 8) * (b : ℝ)) :=
      pointing_identity s b h r hr D e
    _ ≤ ((b + 2 * r : ℕ) : ℝ) ^ (2 * r) *
        ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 *
          (2 : ℝ) ^ ((((h - r : ℕ) : ℝ) + 1) / 4)) *
          ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h - r + 1) *
            (2 : ℝ) ^ (-((h - r : ℕ) : ℝ) * ((b + 2 * r : ℕ) : ℝ) / 4 -
              ((h - r : ℕ) : ℝ) ^ 2 / 4))) * D *
          (2 : ℝ) ^ (((((2 * h : ℕ) : ℝ) - ((2 * r : ℕ) : ℝ) - 16 * e) / 8) * (b : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hD
      exact mul_le_mul (fusion_factorial_ratio_le b (2 * r)) hpoint
        (classPointingRatio_nonneg _ _ _) (by positivity)
    _ = (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * D) *
        (((b + 2 * r : ℕ) : ℝ) ^ (2 * r) * ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h - r + 1)) *
          (2 : ℝ) ^ (-2 * e * (b : ℝ) - ((h : ℝ) ^ 2 - (r : ℝ) ^ 2) / 4 +
            ((h : ℝ) - (r : ℝ) + 1) / 4)) := by
      rw [← hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity)

/-- The class form of `weightedDirectKernel_le_wide`. -/
theorem classDirectKernel_le_wide (s b h r : ℕ) (hprefix : 16 * r ≤ 13 * h)
    {D e : ℝ} (hD : 0 ≤ D) (hgap : ((2 * h : ℕ) : ℝ) / 32 ≤ 16 * e) :
    classDirectKernel s b h (2 * r) D e ≤
      (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * D) *
        ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + r + 1) *
          (2 : ℝ) ^ (-((2 * h : ℕ) : ℝ) * (b : ℝ) / 256 -
            87 * ((2 * h : ℕ) : ℝ) ^ 2 / 4096 + ((2 * h : ℕ) : ℝ) / 8 + 1 / 4)) := by
  have hr : r ≤ h := by omega
  have hp : 16 * (r : ℝ) ≤ 13 * (h : ℝ) := by exact_mod_cast hprefix
  have hsquare : 256 * (r : ℝ) ^ 2 ≤ 169 * (h : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp)
      (show 0 ≤ 13 * (h : ℝ) + 16 * (r : ℝ) by positivity)]
  have hg : (h : ℝ) ≤ 256 * e := by
    push_cast at hgap
    linarith
  have hlinear : -2 * e * (b : ℝ) ≤ -(h : ℝ) * (b : ℝ) / 128 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (Nat.cast_nonneg (α := ℝ) b)]
  have hφ := euler_positive
  apply (classDirectKernel_le_uniform s b h r hr hD).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- The class form of `weightedDirect_width_sum_le`. Each entry has coefficient `c i · D i`, the
mass bounds `∑ D i / a i`, and `c i · a i ≤ (2h)^{2h(s+1)}`. -/
theorem classDirect_width_sum_le (s : ℕ) {ι : Type*} [Fintype ι]
    (b h : ℕ) (hh : 1 ≤ h) (r : ι → ℕ) (c D a e : ι → ℝ) (H : ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c i * a i ≤ ((2 * h : ℕ) : ℝ) ^ (2 * h * (s + 1)))
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i)
    (hprefix : ∀ i, 16 * r i ≤ 13 * h)
    (hgap : ∀ i, ((2 * h : ℕ) : ℝ) / 32 ≤ 16 * e i)
    (hmass : (∑ i, D i / a i) ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 32 + H))
    (hpoly : ((b + 2 * h + 1 : ℕ) : ℝ) ^ (3 + 2 * (s + 1)) * (2 : ℝ) ^ (1 / 2 : ℝ) ≤
      (2 : ℝ) ^ (((b + 2 * h : ℕ) : ℝ) / 256)) :
    (∑ i, classDirectKernel s b h (2 * r i) (c i * D i) (e i)) ≤
      ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ H) *
        (2 : ℝ) ^ (-(h : ℝ) * ((b + 2 * h : ℕ) : ℝ) / 256) := by
  let X : ℝ := ((b + 2 * h + 1 : ℕ) : ℝ)
  let Y : ℝ := X ^ (3 + 2 * (s + 1))
  let E : ℝ := -(h : ℝ) * (b : ℝ) / 128 - 87 * (h : ℝ) ^ 2 / 1024 + (h : ℝ) / 2
  let S : ℝ := (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4)
  have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast (show 1 ≤ b + 2 * h + 1 by omega)
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hφ := euler_positive
  have hS : 0 < S := by dsimp [S]; positivity
  have hcX (i : ι) : c i * a i ≤ X ^ (2 * h * (s + 1)) := by
    apply (hc i).trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [X]
    exact_mod_cast (show 2 * h ≤ b + 2 * h + 1 by omega)
  have hentry (i : ι) : classDirectKernel s b h (2 * r i) (c i * D i) (e i) ≤
      (D i / a i) * (S * eulerProduct⁻¹ ^ 2 * Y ^ h * (2 : ℝ) ^ E) := by
    have hDi := hD i
    have hai := ha i
    have hDa : 0 ≤ D i / a i := div_nonneg hDi hai.le
    have hca : 0 ≤ c i * a i := mul_nonneg (hc0 i) hai.le
    have hr : r i ≤ h := by have := hprefix i; omega
    have hp : h + r i + 1 ≤ 3 * h := by omega
    have he : -((2 * h : ℕ) : ℝ) * (b : ℝ) / 256 -
        87 * ((2 * h : ℕ) : ℝ) ^ 2 / 4096 + ((2 * h : ℕ) : ℝ) / 8 + 1 / 4 ≤ E := by
      dsimp [E]
      push_cast
      have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
      linarith
    have hY : X ^ (2 * h * (s + 1)) * X ^ (3 * h) = Y ^ h := by
      dsimp [Y]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have hcd : c i * D i = (c i * a i) * (D i / a i) := by
      field_simp
    rw [hcd, classDirectKernel_mul_left]
    calc
      _ ≤ X ^ (2 * h * (s + 1)) * (S * ((eulerProduct⁻¹ ^ 2 * (D i / a i)) *
          X ^ (h + r i + 1) *
          (2 : ℝ) ^ (-((2 * h : ℕ) : ℝ) * (b : ℝ) / 256 -
            87 * ((2 * h : ℕ) : ℝ) ^ 2 / 4096 + ((2 * h : ℕ) : ℝ) / 8 + 1 / 4))) :=
        mul_le_mul (hcX i) (classDirectKernel_le_wide s b h (r i) (hprefix i) hDa (hgap i))
          (classDirectKernel_nonneg _ _ _ _ hDa) (by positivity)
      _ ≤ X ^ (2 * h * (s + 1)) * (S * ((eulerProduct⁻¹ ^ 2 * (D i / a i)) * X ^ (3 * h) *
          (2 : ℝ) ^ E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hS.le
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hp) (by positivity)
        · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
        · positivity
        · positivity
      _ = (D i / a i) * (S * eulerProduct⁻¹ ^ 2 * (X ^ (2 * h * (s + 1)) * X ^ (3 * h)) *
          (2 : ℝ) ^ E) := by ring
      _ = _ := by rw [hY]
  have hmassBound : (∑ i, classDirectKernel s b h (2 * r i) (c i * D i) (e i)) ≤
      (2 : ℝ) ^ ((h : ℝ) ^ 2 / 32 + H) * (S * eulerProduct⁻¹ ^ 2 * Y ^ h * (2 : ℝ) ^ E) := by
    calc
      _ ≤ ∑ i, (D i / a i) * (S * eulerProduct⁻¹ ^ 2 * Y ^ h * (2 : ℝ) ^ E) :=
        Finset.sum_le_sum (fun i _ => hentry i)
      _ = (∑ i, D i / a i) * (S * eulerProduct⁻¹ ^ 2 * Y ^ h * (2 : ℝ) ^ E) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 32 + H) * (S * eulerProduct⁻¹ ^ 2 * Y ^ h * (2 : ℝ) ^ E) :=
      hmassBound
    _ = (S * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ H) * (Y * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ h *
        (2 : ℝ) ^ (-(h : ℝ) * (b : ℝ) / 128 - 55 * (h : ℝ) ^ 2 / 1024) := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [E]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : (h : ℝ) ^ 2 / 32 +
          (-(h : ℝ) * (b : ℝ) / 128 - 87 * (h : ℝ) ^ 2 / 1024 + (h : ℝ) / 2) =
          (1 / 2 : ℝ) * (h : ℝ) + (-(h : ℝ) * (b : ℝ) / 128 - 55 * (h : ℝ) ^ 2 / 1024) := by
        ring
      have hp := congrArg (fun t : ℝ => (2 : ℝ) ^ t) hexp
      simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hp ⊢
      linear_combination (S * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ H * Y ^ h) * hp
    _ ≤ (S * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ H) * (Y * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ h *
        (2 : ℝ) ^ (-(h : ℝ) * ((b + 2 * h : ℕ) : ℝ) / 128) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith [sq_nonneg (h : ℝ)]
    _ ≤ (S * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ H) *
        ((2 : ℝ) ^ (((b + 2 * h : ℕ) : ℝ) / 256)) ^ h *
          (2 : ℝ) ^ (-(h : ℝ) * ((b + 2 * h : ℕ) : ℝ) / 128) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpoly h)
        (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      dsimp [S]
      congr 2
      ring

section Rows

variable {ι : ℕ → Type*} [∀ h, Fintype (ι h)]

/-- The class form of `weightedWideDirectSum`. -/
def classWideDirectSum (s : ℕ) (r : ∀ h, ι h → ℕ) (c D e : ∀ h, ι h → ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (n + 1), if 32 ≤ h ∧ 2 * h ≤ n then
    ∑ i, classDirectKernel s (n - 2 * h) h (2 * r h i) (c h i * D h i) (e h i)
  else 0

/-- The class form of `weightedWideDirectSum_eventually`. -/
theorem classWideDirectSum_eventually (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ) (H : ℝ)
    (hc0 : ∀ h i, 0 ≤ c h i)
    (hc : ∀ h i, c h i * a h i ≤ ((2 * h : ℕ) : ℝ) ^ (2 * h * (s + 1)))
    (hD : ∀ h i, 0 ≤ D h i) (ha : ∀ h i, 0 < a h i)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h)
    (hgap : ∀ h i, ((2 * h : ℕ) : ℝ) / 32 ≤ 16 * e h i)
    (hmass : ∀ h, 32 ≤ h → (∑ i, D h i / a h i) ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 32 + H)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      classWideDirectSum s r c D e n ≤ C * (2 : ℝ) ^ (-(n : ℝ) / 16) := by
  let A : ℝ := (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ H
  have hφ := euler_positive
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [polynomial_base_eventually (3 + 2 * (s + 1)),
    eventually_shifted_natpow_mul_exponential_le 1 1
      (show (0 : ℝ) < 1 / 8 by norm_num)] with n hpoly hdecay
  have hentry (h : ℕ) :
      (if 32 ≤ h ∧ 2 * h ≤ n then
        ∑ i, classDirectKernel s (n - 2 * h) h (2 * r h i) (c h i * D h i) (e h i)
      else 0) ≤ A * (2 : ℝ) ^ (-(n : ℝ) / 8) := by
    split_ifs with hh
    · have hn : n - 2 * h + 2 * h = n := Nat.sub_add_cancel hh.2
      have hb := classDirect_width_sum_le s (n - 2 * h) h (by omega)
        (r h) (c h) (D h) (a h) (e h) H (hc0 h) (hc h) (hD h) (ha h) (hprefix h) (hgap h)
        (hmass h hh.1) (by simpa only [hn] using hpoly)
      rw [hn] at hb
      apply hb.trans
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hhr : (32 : ℝ) ≤ h := by exact_mod_cast hh.1
      nlinarith [mul_nonneg (sub_nonneg.mpr hhr) (Nat.cast_nonneg (α := ℝ) n)]
    · positivity
  have hsum : classWideDirectSum s r c D e n ≤
      A * (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 8)) := by
    unfold classWideDirectSum
    apply (Finset.sum_le_sum (fun h _ => hentry h)).trans_eq
    simp
    ring
  apply hsum.trans
  have hd : ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 8) ≤
      2 * (2 : ℝ) ^ (-(n : ℝ) / 16) := by
    have he8 : -(1 / 8 : ℝ) * (n : ℝ) = -(n : ℝ) / 8 := by ring
    have he16 : -((1 / 8 : ℝ) / 2) * (n : ℝ) = -(n : ℝ) / 16 := by ring
    simpa only [pow_one, Nat.reduceAdd, Nat.cast_ofNat, he8, he16] using hdecay
  calc
    _ ≤ A * (2 * (2 : ℝ) ^ (-(n : ℝ) / 16)) := mul_le_mul_of_nonneg_left hd hA.le
    _ = _ := by ring

/-- The class form of `weightedWideDirectRow`. -/
def classWideDirectRow (s : ℕ) (r : ∀ h, ι h → ℕ) (c D e : ∀ h, ι h → ℝ) (n m : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (n + 1), if 32 ≤ h ∧ 2 * h ≤ n then
    ∑ i, if n - 2 * h + 2 * r h i = m then
      classDirectKernel s (n - 2 * h) h (2 * r h i) (c h i * D h i) (e h i)
    else 0
  else 0

theorem classWideDirectRow_nonneg (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D e : ∀ h, ι h → ℝ) (hc0 : ∀ h i, 0 ≤ c h i)
    (hD : ∀ h i, 0 ≤ D h i) (n m : ℕ) :
    0 ≤ classWideDirectRow s r c D e n m := by
  unfold classWideDirectRow
  apply Finset.sum_nonneg
  intro h _
  split_ifs
  · apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact classDirectKernel_nonneg _ _ _ _ (mul_nonneg (hc0 h i) (hD h i))
    · exact le_rfl
  · exact le_rfl

theorem classWideDirectRow_forward (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D e : ∀ h, ι h → ℝ)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h)
    {n m : ℕ} (hnm : n ≤ m) : classWideDirectRow s r c D e n m = 0 := by
  unfold classWideDirectRow
  apply Finset.sum_eq_zero
  intro h _
  split_ifs with hh
  · apply Finset.sum_eq_zero
    intro i _
    have hp := hprefix h i
    have hne : n - 2 * h + 2 * r h i ≠ m := by omega
    exact if_neg hne
  · rfl

/-- Summing the row against any sequence places each entry at its target. -/
theorem classWideDirectRow_weighted_sum (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D e : ∀ h, ι h → ℝ)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h) (f : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range n, classWideDirectRow s r c D e n m * f m) =
      ∑ h ∈ Finset.range (n + 1), if 32 ≤ h ∧ 2 * h ≤ n then
        ∑ i, classDirectKernel s (n - 2 * h) h (2 * r h i) (c h i * D h i)
          (e h i) * f (n - 2 * h + 2 * r h i)
      else 0 := by
  unfold classWideDirectRow
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : 32 ≤ h ∧ 2 * h ≤ n
  · simp only [if_pos hh]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hp := hprefix h i
    have ht : n - 2 * h + 2 * r h i < n := by omega
    rw [Finset.sum_eq_single (n - 2 * h + 2 * r h i)]
    · simp only [ite_true]
    · intro m _ hm
      simp only [if_neg (Ne.symm hm)]
    · simp only [Finset.mem_range.mpr ht, not_true_eq_false, false_implies]
  · simp only [if_neg hh, Finset.sum_const_zero]

theorem classWideDirectRow_sum (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D e : ∀ h, ι h → ℝ)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h) (n : ℕ) :
    (∑ m ∈ Finset.range n, classWideDirectRow s r c D e n m) =
      classWideDirectSum s r c D e n := by
  have h := classWideDirectRow_weighted_sum s r c D e hprefix (fun _ => 1) n
  simp only [mul_one] at h
  rw [h]
  rfl

/-- The class form of `weightedWideDirectRow_decay`. -/
theorem classWideDirectRow_decay (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ) (H : ℝ)
    (hc0 : ∀ h i, 0 ≤ c h i)
    (hc : ∀ h i, c h i * a h i ≤ ((2 * h : ℕ) : ℝ) ^ (2 * h * (s + 1)))
    (hD : ∀ h i, 0 ≤ D h i) (ha : ∀ h i, 0 < a h i)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h)
    (hgap : ∀ h i, ((2 * h : ℕ) : ℝ) / 32 ≤ 16 * e h i)
    (hmass : ∀ h, 32 ≤ h → (∑ i, D h i / a h i) ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 32 + H)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, classWideDirectRow s r c D e n m) ≤
        C * (2 : ℝ) ^ (-(n : ℝ) / 16) := by
  obtain ⟨C, hC, hbound⟩ :=
    classWideDirectSum_eventually s r c D a e H hc0 hc hD ha hprefix hgap hmass
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with n hn
  rw [classWideDirectRow_sum s r c D e hprefix n]
  exact hn

end Rows

/-! ### The wide binary sector -/

theorem divisor_le (h : ℕ) (j : BinaryOriginalWideEntry h) :
    BinaryOriginalWideEntry.divisor h j ≤ ((2 * h : ℕ) : ℝ) ^ (2 * h) := by
  unfold BinaryOriginalWideEntry.divisor BinaryOriginalMenuEntry.divisor
  exact card_subgroup_perm_le_pow_width _

theorem factor_mul_divisor_le (s h : ℕ) (j : BinaryOriginalWideEntry h) :
    wideOrderFactor s h j * BinaryOriginalWideEntry.divisor h j ≤
      ((2 * h : ℕ) : ℝ) ^ (2 * h * (s + 1)) := by
  rw [show 2 * h * (s + 1) = 2 * h * s + 2 * h by ring, pow_add]
  exact mul_le_mul (wideOrderFactor_le s h j) (divisor_le h j)
    (BinaryOriginalWideEntry.divisor_pos h j).le (by positivity)

/-- The class form of `weightedBinaryWideRow`. -/
def classBinaryWideRow (s n m : ℕ) : ℝ :=
  classWideDirectRow s BinaryOriginalWideEntry.markerHalf (wideOrderFactor s)
    BinaryOriginalWideEntry.cost BinaryOriginalWideEntry.gap n m

theorem classBinaryWideRow_nonneg (s n m : ℕ) : 0 ≤ classBinaryWideRow s n m :=
  classWideDirectRow_nonneg s _ _ _ _ (wideOrderFactor_nonneg s)
    BinaryOriginalWideEntry.cost_nonneg n m

theorem classBinaryWideRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    classBinaryWideRow s n m = 0 :=
  classWideDirectRow_forward s _ _ _ _ BinaryOriginalWideEntry.prefix_le hnm

/-- The class form of `weightedBinaryWideRow_decay`. -/
theorem classBinaryWideRow_decay (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, classBinaryWideRow s n m) ≤ C * (2 : ℝ) ^ (-(n : ℝ) / 16) := by
  obtain ⟨H, _hH, hmass⟩ := BinaryOriginalWideEntry.uniform_mass_le
  exact classWideDirectRow_decay s BinaryOriginalWideEntry.markerHalf (wideOrderFactor s)
    BinaryOriginalWideEntry.cost BinaryOriginalWideEntry.divisor BinaryOriginalWideEntry.gap H
    (wideOrderFactor_nonneg s) (factor_mul_divisor_le s) BinaryOriginalWideEntry.cost_nonneg
    BinaryOriginalWideEntry.divisor_pos BinaryOriginalWideEntry.prefix_le
    BinaryOriginalWideEntry.gap_le (fun h _ => hmass h)

local instance wideClassNormal {G : Type*} [Group G]
    (N : {N : Subgroup G // N.Normal}) : N.1.Normal := N.2

/-- The class coefficient of an accepted entry at its target. -/
def wideEntryWeight (s n h : ℕ) (j : BinaryOriginalWideEntry h) : ℝ :=
  classDirectKernel s (n - 2 * h) h (2 * BinaryOriginalWideEntry.markerHalf h j)
    (wideOrderFactor s h j * BinaryOriginalWideEntry.cost h j)
    (BinaryOriginalWideEntry.gap h j) *
      classMomentRatio s (n - 2 * h + 2 * BinaryOriginalWideEntry.markerHalf h j)

theorem wideEntryWeight_nonneg (s n h : ℕ) (j : BinaryOriginalWideEntry h) :
    0 ≤ wideEntryWeight s n h j :=
  mul_nonneg (classDirectKernel_nonneg _ _ _ _
    (mul_nonneg (wideOrderFactor_nonneg s h j) (BinaryOriginalWideEntry.cost_nonneg h j)))
    (classMomentRatio_nonneg _ _)

/-- One original action of the wide sector, through its zero cuts. -/
theorem wideLocal_classSum_le (s : ℕ) {n h : ℕ} (hh : BinaryOriginalWidePhysical.Admissible h)
    (hn : 2 * h ≤ n) (i : BinaryTransitiveActionClass (Fin (2 * h))) :
    familyClassSum s (FusionCanonicalFamily i.representative hn (fun _ => True)) /
      classBenchmark s n ≤
        ∑ N : {N : Subgroup i.representative // N.Normal},
          wideEntryWeight s n h (BinaryOriginalWidePhysical.zeroEntry hh ⟨i, N⟩) := by
  rw [familyClassSum_canonical]
  let p := BinaryOriginalWidePhysical.pairing hh i
  have hb := ZeroCutClass.orbitFamily_classRatio_le p.chosenFrame (n - 2 * h) (fun _ => True)
    (fun _ _ _ => trivial) s
  rw [Nat.sub_add_cancel hn, finsum_eq_sum_of_fintype, Finset.mul_sum] at hb
  refine hb.trans_eq (Finset.sum_congr rfl (fun N _ => ?_))
  have hI : Nat.card (Fin (2 ^ Nat.log 2 h)) =
      2 * BinaryOriginalWideEntry.markerHalf h (BinaryOriginalWidePhysical.zeroEntry hh ⟨i, N⟩) := by
    rw [Nat.card_fin]
    exact hh.1.symm.trans (BinaryOriginalZeroCutEntry.prefix_eq h i p N hh.1 hh.2).symm
  have hc : BinaryOriginalWideEntry.cost h (BinaryOriginalWidePhysical.zeroEntry hh ⟨i, N⟩) =
      p.chosenFrame.zeroCutLiftConstant N.1 :=
    BinaryOriginalZeroCutEntry.cost_eq h i p N
  have hg : BinaryOriginalWideEntry.gap h (BinaryOriginalWidePhysical.zeroEntry hh ⟨i, N⟩) =
      p.chosenFrame.zeroCutGapParameter N.1 :=
    BinaryOriginalZeroCutEntry.gap_eq h i p N hh.1 hh.2
  have hf : wideOrderFactor s h (BinaryOriginalWidePhysical.zeroEntry hh ⟨i, N⟩) =
      (Nat.card i.representative : ℝ) ^ s := rfl
  unfold wideEntryWeight
  rw [hc, hg, hf, ← hI, classDirectKernel_mul_left]
  ring

/-- The zero entries of one width are distinct accepted entries. -/
theorem wideZero_sum_le (s n h : ℕ) (hh : BinaryOriginalWidePhysical.Admissible h) :
    (∑ i : BinaryTransitiveActionClass (Fin (2 * h)),
      ∑ N : {N : Subgroup i.representative // N.Normal},
        wideEntryWeight s n h (BinaryOriginalWidePhysical.zeroEntry hh ⟨i, N⟩)) ≤
      ∑ j : BinaryOriginalWideEntry h, wideEntryWeight s n h j := by
  have hs : (∑ i : BinaryTransitiveActionClass (Fin (2 * h)),
      ∑ N : {N : Subgroup i.representative // N.Normal},
        wideEntryWeight s n h (BinaryOriginalWidePhysical.zeroEntry hh ⟨i, N⟩)) =
      ∑ j : BinaryOriginalWidePhysical.Axis h,
        wideEntryWeight s n h (BinaryOriginalWidePhysical.zeroEntry hh j) := by
    apply Eq.trans ?_ (Fintype.sum_sigma
      (fun j : BinaryOriginalWidePhysical.Axis h =>
        wideEntryWeight s n h (BinaryOriginalWidePhysical.zeroEntry hh j))).symm
    apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
    intro i _
    apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
    intro N _
    rfl
  rw [hs]
  calc
    _ = ∑ j ∈ Finset.univ.image (BinaryOriginalWidePhysical.zeroEntry hh),
        wideEntryWeight s n h j :=
      (Finset.sum_image (BinaryOriginalWidePhysical.zeroEntry_injective hh).injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => wideEntryWeight_nonneg s n h j)

def wideWidthContribution (s n h : ℕ) : ℝ :=
  if 32 ≤ h ∧ 2 * h ≤ n then ∑ j : BinaryOriginalWideEntry h, wideEntryWeight s n h j else 0

theorem wideWidthContribution_nonneg (s n h : ℕ) : 0 ≤ wideWidthContribution s n h := by
  unfold wideWidthContribution
  split_ifs
  · exact Finset.sum_nonneg (fun j _ => wideEntryWeight_nonneg s n h j)
  · exact le_rfl

theorem wideRow_weighted_sum (s n : ℕ) :
    (∑ m ∈ Finset.range n, classBinaryWideRow s n m * classMomentRatio s m) =
      ∑ h ∈ Finset.range (n + 1), wideWidthContribution s n h := by
  unfold classBinaryWideRow
  rw [classWideDirectRow_weighted_sum s _ _ _ _ BinaryOriginalWideEntry.prefix_le]
  rfl

/-- The wide binary sector against the class moment ratios. -/
theorem wide_classRecurrence (s n : ℕ) :
    familyClassSum s (BinaryOriginalWidePhysical.physicalFamily n) / classBenchmark s n ≤
      ∑ m ∈ Finset.range n, classBinaryWideRow s n m * classMomentRatio s m := by
  have hc := familyClassSum_union_le s (BinaryOriginalWidePhysical.physicalFamily n)
    (fun j : BinaryOriginalWidePhysical.Action n =>
      FusionCanonicalFamily (BinaryOriginalWidePhysical.action j)
        (BinaryOriginalWidePhysical.width_properties j.1).2 (fun _ => True))
    (BinaryOriginalWidePhysical.cover n)
  calc
    _ ≤ (∑ j : BinaryOriginalWidePhysical.Action n,
        familyClassSum s (FusionCanonicalFamily (BinaryOriginalWidePhysical.action j)
          (BinaryOriginalWidePhysical.width_properties j.1).2 (fun _ => True))) /
          classBenchmark s n :=
      div_le_div_of_nonneg_right hc (classBenchmark_pos s n).le
    _ = ∑ h : BinaryOriginalWidePhysical.widths n,
        ∑ i : BinaryTransitiveActionClass (Fin (2 * h.1)),
        familyClassSum s (FusionCanonicalFamily i.representative
          (BinaryOriginalWidePhysical.width_properties h).2 (fun _ => True)) /
            classBenchmark s n := by
      rw [Finset.sum_div, Fintype.sum_sigma]
      rfl
    _ ≤ ∑ h : BinaryOriginalWidePhysical.widths n,
        ∑ i : BinaryTransitiveActionClass (Fin (2 * h.1)),
        ∑ N : {N : Subgroup i.representative // N.Normal},
          wideEntryWeight s n h.1 (BinaryOriginalWidePhysical.zeroEntry
            (BinaryOriginalWidePhysical.width_properties h).1 ⟨i, N⟩) := by
      apply Finset.sum_le_sum
      intro h _
      exact Finset.sum_le_sum (fun i _ =>
        wideLocal_classSum_le s (BinaryOriginalWidePhysical.width_properties h).1
          (BinaryOriginalWidePhysical.width_properties h).2 i)
    _ ≤ ∑ h : BinaryOriginalWidePhysical.widths n,
        ∑ j : BinaryOriginalWideEntry h.1, wideEntryWeight s n h.1 j :=
      Finset.sum_le_sum (fun h _ =>
        wideZero_sum_le s n h.1 (BinaryOriginalWidePhysical.width_properties h).1)
    _ = ∑ h ∈ BinaryOriginalWidePhysical.widths n, wideWidthContribution s n h := by
      calc
        _ = ∑ h : BinaryOriginalWidePhysical.widths n, wideWidthContribution s n h.1 := by
          apply Finset.sum_congr rfl
          intro h _
          exact (if_pos ⟨BinaryOriginalWidePhysical.admissible_ge
            (BinaryOriginalWidePhysical.width_properties h).1,
            (BinaryOriginalWidePhysical.width_properties h).2⟩).symm
        _ = _ := Finset.sum_coe_sort (BinaryOriginalWidePhysical.widths n)
          (wideWidthContribution s n)
    _ ≤ ∑ h ∈ Finset.range (n + 1), wideWidthContribution s n h :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun h _ _ => wideWidthContribution_nonneg s n h)
    _ = _ := (wideRow_weighted_sum s n).symm

end SymmetricSubgroupAsymptotics.WideClassRow

end
