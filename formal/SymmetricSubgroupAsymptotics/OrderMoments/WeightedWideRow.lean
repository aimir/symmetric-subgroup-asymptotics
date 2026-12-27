module

public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderUnion
public import SymmetricSubgroupAsymptotics.Capacity.FusionWideDirectRow

@[expose] public section

/-!
# The weighted varying-width direct row

The weighted form of the varying-width direct row (`fusionWideDirectRow`). Each entry at
half-width `h` carries a multiplier `c ≤ (2h)^{2hs}`, which covers the factor `|U|^s` of an
original action `U ≤ S_{2h}`. The multiplier is polynomial in the ambient degree for each
width, and the per-width bound decays like `2^{-hn/128}`, so the weighted row decays at the
same rate `2^{-n/16}` as the unweighted one (`weightedWideDirectRow_decay`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- A subgroup of `S_w` has order at most `w^w`. -/
theorem card_subgroup_perm_le_pow_width {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w))) :
    (Nat.card U : ℝ) ≤ (w : ℝ) ^ w := by
  have h1 : Nat.card U ≤ Nat.card (Equiv.Perm (Fin w)) := Subgroup.card_le_card_group U
  have h2 : Nat.card (Equiv.Perm (Fin w)) = w.factorial := by
    rw [Nat.card_perm, Nat.card_fin]
  have h3 := Nat.factorial_le_pow w
  exact_mod_cast h1.trans (h2 ▸ h3)

theorem card_subgroup_perm_pow_le {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w))) (s : ℕ) :
    (Nat.card U : ℝ) ^ s ≤ (w : ℝ) ^ (w * s) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (card_subgroup_perm_le_pow_width U) s

private theorem weightedDirectKernel_pointing_identity (s b h r : ℕ) (hr : r ≤ h)
    (D a e : ℝ) :
    weightedDirectKernel s b h (2 * r) D a e =
      (((b + 2 * r).factorial : ℝ) / (b.factorial : ℝ)) *
        weightedPointingRatio s (b + 2 * r) (h - r) * (D / a) *
          (2 : ℝ) ^ (((((2 * h : ℕ) : ℝ) - ((2 * r : ℕ) : ℝ) - 16 * e) / 8) * (b : ℝ)) := by
  have hn : b + 2 * r + 2 * (h - r) = b + 2 * h := by omega
  have hm : ((b + 2 * r).factorial : ℝ) ≠ 0 := by positivity
  have h1 := ne_of_gt (weightedBenchmark_pos s (b + 2 * h))
  have h2 := ne_of_gt (weightedBenchmark_pos s (b + 2 * r))
  unfold weightedDirectKernel weightedNormalizedPointing fusionLocalFactor weightedPointingRatio
  rw [hn]
  field_simp

/-- The weighted form of `fusionDirectKernel_le_uniform`: an extra factor `2^{s²/4}`. -/
theorem weightedDirectKernel_le_uniform (s b h r : ℕ) (hr : r ≤ h)
    {D a e : ℝ} (hD : 0 ≤ D) (ha : 0 < a) :
    weightedDirectKernel s b h (2 * r) D a e ≤
      (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * (D / a)) *
        ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + r + 1) *
          (2 : ℝ) ^ (-2 * e * (b : ℝ) - ((h : ℝ) ^ 2 - (r : ℝ) ^ 2) / 4 +
            ((h : ℝ) - (r : ℝ) + 1) / 4)) := by
  have hn : b + 2 * r + 2 * (h - r) = b + 2 * h := by omega
  have hpoint := weightedPointingRatio_le s (b + 2 * r) (h - r)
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
        weightedPointingRatio s (b + 2 * r) (h - r) * (D / a) *
          (2 : ℝ) ^ (((((2 * h : ℕ) : ℝ) - ((2 * r : ℕ) : ℝ) - 16 * e) / 8) * (b : ℝ)) :=
      weightedDirectKernel_pointing_identity s b h r hr D a e
    _ ≤ ((b + 2 * r : ℕ) : ℝ) ^ (2 * r) *
        ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 *
          (2 : ℝ) ^ ((((h - r : ℕ) : ℝ) + 1) / 4)) *
          ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h - r + 1) *
            (2 : ℝ) ^ (-((h - r : ℕ) : ℝ) * ((b + 2 * r : ℕ) : ℝ) / 4 -
              ((h - r : ℕ) : ℝ) ^ 2 / 4))) * (D / a) *
          (2 : ℝ) ^ (((((2 * h : ℕ) : ℝ) - ((2 * r : ℕ) : ℝ) - 16 * e) / 8) * (b : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (div_nonneg hD ha.le)
      exact mul_le_mul (fusion_factorial_ratio_le b (2 * r)) hpoint
        (weightedPointingRatio_nonneg _ _ _) (by positivity)
    _ = (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * (D / a)) *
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

/-- The weighted form of `fusionDirectKernel_le_wide`. -/
theorem weightedDirectKernel_le_wide (s b h r : ℕ) (hprefix : 16 * r ≤ 13 * h)
    {D a e : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hgap : ((2 * h : ℕ) : ℝ) / 32 ≤ 16 * e) :
    weightedDirectKernel s b h (2 * r) D a e ≤
      (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * (D / a)) *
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
  apply (weightedDirectKernel_le_uniform s b h r hr hD ha).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- For each fixed degree `k`, eventually `(n+1)^k · 2^{1/2} ≤ 2^{n/256}`. -/
theorem polynomial_base_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 256) := by
  filter_upwards [eventually_shifted_natpow_mul_exponential_le 1 k
    (show (0 : ℝ) < 1 / 256 by norm_num), eventually_ge_atTop (512 * k + 256)] with n hn hlarge
  have hnr : 512 * (k : ℝ) + 256 ≤ n := by exact_mod_cast hlarge
  have h2k : ((1 + 1 : ℕ) : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  have hbound : (((n + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 256) ≤
      (2 : ℝ) ^ ((k : ℝ) + 1 / 2 - (n : ℝ) / 512) := by
    calc
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) *
          (((n + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (-(1 / 256 : ℝ) * (n : ℝ))) := by
        have he : -(n : ℝ) / 256 = -(1 / 256 : ℝ) * (n : ℝ) := by ring
        rw [he]
        ring
      _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) *
          (((1 + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (-((1 / 256 : ℝ) / 2) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by
        rw [h2k, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  have hone : (2 : ℝ) ^ ((k : ℝ) + 1 / 2 - (n : ℝ) / 512) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (show (k : ℝ) + 1 / 2 - (n : ℝ) / 512 ≤ 0 by linarith)
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos
    (by norm_num : (0 : ℝ) < 2) (-(n : ℝ) / 256))).mp
  calc
    (2 : ℝ) ^ (-(n : ℝ) / 256) * (((n + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (1 / 2 : ℝ)) =
        (((n + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 256) :=
      mul_comm _ _
    _ ≤ 1 := hbound.trans hone
    _ = (2 : ℝ) ^ (-(n : ℝ) / 256) * (2 : ℝ) ^ ((n : ℝ) / 256) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [show -(n : ℝ) / 256 + (n : ℝ) / 256 = 0 by ring, Real.rpow_zero]

/-- The weighted form of `fusionDirect_width_sum_le`. Each entry carries a multiplier
`c i ≤ (2h)^{2hs}`. -/
theorem weightedDirect_width_sum_le (s : ℕ) {ι : Type*} [Fintype ι]
    (b h : ℕ) (hh : 1 ≤ h) (r : ι → ℕ) (c D a e : ι → ℝ) (H : ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c i ≤ ((2 * h : ℕ) : ℝ) ^ (2 * h * s))
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i)
    (hprefix : ∀ i, 16 * r i ≤ 13 * h)
    (hgap : ∀ i, ((2 * h : ℕ) : ℝ) / 32 ≤ 16 * e i)
    (hmass : (∑ i, D i / a i) ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 32 + H))
    (hpoly : ((b + 2 * h + 1 : ℕ) : ℝ) ^ (3 + 2 * s) * (2 : ℝ) ^ (1 / 2 : ℝ) ≤
      (2 : ℝ) ^ (((b + 2 * h : ℕ) : ℝ) / 256)) :
    (∑ i, weightedDirectKernel s b h (2 * r i) (c i * D i) (a i) (e i)) ≤
      ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ H) *
        (2 : ℝ) ^ (-(h : ℝ) * ((b + 2 * h : ℕ) : ℝ) / 256) := by
  let X : ℝ := ((b + 2 * h + 1 : ℕ) : ℝ)
  let Y : ℝ := X ^ (3 + 2 * s)
  let E : ℝ := -(h : ℝ) * (b : ℝ) / 128 - 87 * (h : ℝ) ^ 2 / 1024 + (h : ℝ) / 2
  let S : ℝ := (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4)
  have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast (show 1 ≤ b + 2 * h + 1 by omega)
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hφ := euler_positive
  have hS : 0 < S := by dsimp [S]; positivity
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hcX (i : ι) : c i ≤ X ^ (2 * h * s) := by
    apply (hc i).trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [X]
    exact_mod_cast (show 2 * h ≤ b + 2 * h + 1 by omega)
  have hentry (i : ι) : weightedDirectKernel s b h (2 * r i) (c i * D i) (a i) (e i) ≤
      (D i / a i) * (S * eulerProduct⁻¹ ^ 2 * Y ^ h * (2 : ℝ) ^ E) := by
    have hDi := hD i
    have hai := ha i
    have hr : r i ≤ h := by have := hprefix i; omega
    have hp : h + r i + 1 ≤ 3 * h := by omega
    have he : -((2 * h : ℕ) : ℝ) * (b : ℝ) / 256 -
        87 * ((2 * h : ℕ) : ℝ) ^ 2 / 4096 + ((2 * h : ℕ) : ℝ) / 8 + 1 / 4 ≤ E := by
      dsimp [E]
      push_cast
      linarith
    have hY : X ^ (2 * h * s) * X ^ (3 * h) = Y ^ h := by
      dsimp [Y]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [weightedDirectKernel_mul_left]
    calc
      _ ≤ X ^ (2 * h * s) * (S * ((eulerProduct⁻¹ ^ 2 * (D i / a i)) * X ^ (h + r i + 1) *
          (2 : ℝ) ^ (-((2 * h : ℕ) : ℝ) * (b : ℝ) / 256 -
            87 * ((2 * h : ℕ) : ℝ) ^ 2 / 4096 + ((2 * h : ℕ) : ℝ) / 8 + 1 / 4))) :=
        mul_le_mul (hcX i) (weightedDirectKernel_le_wide s b h (r i) (hprefix i) hDi hai
          (hgap i)) (weightedDirectKernel_nonneg _ _ _ _ hDi hai) (by positivity)
      _ ≤ X ^ (2 * h * s) * (S * ((eulerProduct⁻¹ ^ 2 * (D i / a i)) * X ^ (3 * h) *
          (2 : ℝ) ^ E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hS.le
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hp) (by positivity)
        · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
        · positivity
        · positivity
      _ = (D i / a i) * (S * eulerProduct⁻¹ ^ 2 * (X ^ (2 * h * s) * X ^ (3 * h)) *
          (2 : ℝ) ^ E) := by ring
      _ = _ := by rw [hY]
  have hmassBound : (∑ i, weightedDirectKernel s b h (2 * r i) (c i * D i) (a i) (e i)) ≤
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

variable {ι : ℕ → Type*} [∀ h, Fintype (ι h)]

/-- The weighted form of `fusionWideDirectSum`. -/
def weightedWideDirectSum (s : ℕ) (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (n + 1), if 32 ≤ h ∧ 2 * h ≤ n then
    ∑ i, weightedDirectKernel s (n - 2 * h) h (2 * r h i) (c h i * D h i) (a h i) (e h i)
  else 0

/-- The weighted form of `fusionWideDirectSum_eventually`. -/
theorem weightedWideDirectSum_eventually (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ) (H : ℝ)
    (hc0 : ∀ h i, 0 ≤ c h i) (hc : ∀ h i, c h i ≤ ((2 * h : ℕ) : ℝ) ^ (2 * h * s))
    (hD : ∀ h i, 0 ≤ D h i) (ha : ∀ h i, 0 < a h i)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h)
    (hgap : ∀ h i, ((2 * h : ℕ) : ℝ) / 32 ≤ 16 * e h i)
    (hmass : ∀ h, 32 ≤ h → (∑ i, D h i / a h i) ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 32 + H)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      weightedWideDirectSum s r c D a e n ≤ C * (2 : ℝ) ^ (-(n : ℝ) / 16) := by
  let A : ℝ := (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ H
  have hφ := euler_positive
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [polynomial_base_eventually (3 + 2 * s),
    eventually_shifted_natpow_mul_exponential_le 1 1
      (show (0 : ℝ) < 1 / 8 by norm_num)] with n hpoly hdecay
  have hentry (h : ℕ) :
      (if 32 ≤ h ∧ 2 * h ≤ n then
        ∑ i, weightedDirectKernel s (n - 2 * h) h (2 * r h i) (c h i * D h i) (a h i) (e h i)
      else 0) ≤ A * (2 : ℝ) ^ (-(n : ℝ) / 8) := by
    split_ifs with hh
    · have hn : n - 2 * h + 2 * h = n := Nat.sub_add_cancel hh.2
      have hb := weightedDirect_width_sum_le s (n - 2 * h) h (by omega)
        (r h) (c h) (D h) (a h) (e h) H (hc0 h) (hc h) (hD h) (ha h) (hprefix h) (hgap h)
        (hmass h hh.1) (by simpa only [hn] using hpoly)
      rw [hn] at hb
      apply hb.trans
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hhr : (32 : ℝ) ≤ h := by exact_mod_cast hh.1
      nlinarith [mul_nonneg (sub_nonneg.mpr hhr) (Nat.cast_nonneg (α := ℝ) n)]
    · positivity
  have hsum : weightedWideDirectSum s r c D a e n ≤
      A * (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 8)) := by
    unfold weightedWideDirectSum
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

/-- The weighted form of `fusionWideDirectRow`. -/
def weightedWideDirectRow (s : ℕ) (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ)
    (n m : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (n + 1), if 32 ≤ h ∧ 2 * h ≤ n then
    ∑ i, if n - 2 * h + 2 * r h i = m then
      weightedDirectKernel s (n - 2 * h) h (2 * r h i) (c h i * D h i) (a h i) (e h i)
    else 0
  else 0

theorem weightedWideDirectRow_nonneg (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ) (hc0 : ∀ h i, 0 ≤ c h i)
    (hD : ∀ h i, 0 ≤ D h i) (ha : ∀ h i, 0 < a h i) (n m : ℕ) :
    0 ≤ weightedWideDirectRow s r c D a e n m := by
  unfold weightedWideDirectRow
  apply Finset.sum_nonneg
  intro h _
  split_ifs
  · apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact weightedDirectKernel_nonneg _ _ _ _ (mul_nonneg (hc0 h i) (hD h i)) (ha h i)
    · exact le_rfl
  · exact le_rfl

theorem weightedWideDirectRow_forward (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h)
    {n m : ℕ} (hnm : n ≤ m) : weightedWideDirectRow s r c D a e n m = 0 := by
  unfold weightedWideDirectRow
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
theorem weightedWideDirectRow_weighted_sum (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h) (f : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range n, weightedWideDirectRow s r c D a e n m * f m) =
      ∑ h ∈ Finset.range (n + 1), if 32 ≤ h ∧ 2 * h ≤ n then
        ∑ i, weightedDirectKernel s (n - 2 * h) h (2 * r h i) (c h i * D h i) (a h i)
          (e h i) * f (n - 2 * h + 2 * r h i)
      else 0 := by
  unfold weightedWideDirectRow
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

theorem weightedWideDirectRow_sum (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h) (n : ℕ) :
    (∑ m ∈ Finset.range n, weightedWideDirectRow s r c D a e n m) =
      weightedWideDirectSum s r c D a e n := by
  have h := weightedWideDirectRow_weighted_sum s r c D a e hprefix (fun _ => 1) n
  simp only [mul_one] at h
  rw [h]
  rfl

/-- The weighted form of `fusionWideDirectRow_decay`. -/
theorem weightedWideDirectRow_decay (s : ℕ)
    (r : ∀ h, ι h → ℕ) (c D a e : ∀ h, ι h → ℝ) (H : ℝ)
    (hc0 : ∀ h i, 0 ≤ c h i) (hc : ∀ h i, c h i ≤ ((2 * h : ℕ) : ℝ) ^ (2 * h * s))
    (hD : ∀ h i, 0 ≤ D h i) (ha : ∀ h i, 0 < a h i)
    (hprefix : ∀ h i, 16 * r h i ≤ 13 * h)
    (hgap : ∀ h i, ((2 * h : ℕ) : ℝ) / 32 ≤ 16 * e h i)
    (hmass : ∀ h, 32 ≤ h → (∑ i, D h i / a h i) ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 32 + H)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, weightedWideDirectRow s r c D a e n m) ≤
        C * (2 : ℝ) ^ (-(n : ℝ) / 16) := by
  obtain ⟨C, hC, hbound⟩ :=
    weightedWideDirectSum_eventually s r c D a e H hc0 hc hD ha hprefix hgap hmass
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with n hn
  rw [weightedWideDirectRow_sum s r c D a e hprefix n]
  exact hn

end SymmetricSubgroupAsymptotics.OrderMoments

end
