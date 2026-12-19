module

public import SymmetricSubgroupAsymptotics.Capacity.FusionFiniteMenu
public import SymmetricSubgroupAsymptotics.Capacity.FusionCold
public import SymmetricSubgroupAsymptotics.Capacity.FusionHot
public import SymmetricSubgroupAsymptotics.Capacity.FusionShiftedMenu

@[expose] public section

/-!
# Physical original-weight fusion installed in the numerical kernels

The local quotient envelope and same-source graph moments imply a bound
on the actual physical subgroup family. Zero-width prefixes have no hot
contribution, by all positive moments. Original action divisors are kept.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
attribute [local instance] Fintype.ofFinite

namespace SymmetricSubgroupAsymptotics

def fusionLocalFactor (b h v : ℕ) (D e : ℝ) : ℝ :=
  D*(2:ℝ)^((((2*h:ℕ):ℝ)-(v:ℝ)-16*e)/8*(b:ℝ))

def fusionLocalThreshold (b v : ℕ) (e : ℝ) : ℝ :=
  (2:ℝ)^(((v:ℝ)/8+e)*(b:ℝ))

def fusionNormalizedPointing (b h : ℕ) (a : ℝ) : ℝ :=
  (((b+2*h).factorial:ℝ)/((b.factorial:ℝ)*a))/exactBenchmark (b+2*h)

theorem fusionLocalThreshold_pos (b v : ℕ) (e : ℝ) :
    0<fusionLocalThreshold b v e := Real.rpow_pos_of_pos (by norm_num) _

theorem fusionLocalThreshold_one_le (b v : ℕ) {e : ℝ} (he : 0≤e) :
    1≤fusionLocalThreshold b v e := by
  exact Real.one_le_rpow (by norm_num) (by positivity)

theorem fusionLocalThreshold_pow (b v q : ℕ) (hq : 1≤q) (e : ℝ) :
    (fusionLocalThreshold b v e)^(q-1) =
      (2:ℝ)^(((q:ℝ)-1)*((v:ℝ)/8+e)*(b:ℝ)) := by
  unfold fusionLocalThreshold
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  rw [Nat.cast_sub hq,Nat.cast_one]
  ring

/-- Exact cold normalization, before any asymptotic estimate. -/
theorem fusionKernel_cold_identity (b h v : ℕ) (D a e s : ℝ) :
    fusionNormalizedPointing b h a * (s*fusionLocalFactor b h v D e*
      fusionLocalThreshold b v e) =
      fusionColdKernel b h D a (16*e) * (s/exactBenchmark b) := by
  have hb := ne_of_gt (exactBenchmark_pos b)
  unfold fusionNormalizedPointing fusionLocalFactor fusionLocalThreshold
    fusionColdKernel fusionPointingRatio
  have he : ((((2*h:ℕ):ℝ)-(v:ℝ)-16*e)/8*(b:ℝ)) +
      (((v:ℝ)/8+e)*(b:ℝ)) = (((h:ℝ)/4-(16*e)/16)*(b:ℝ)) := by
    push_cast
    ring
  rw [← he,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  field_simp

/-- Exact hot normalization at the same-source moment used by the kernel. -/
theorem fusionKernel_hot_identity (s : ℕ → ℝ) (b h v : ℕ) (D a e : ℝ) :
    fusionNormalizedPointing b h a *
      (fusionLocalFactor b h v D e /
        (fusionLocalThreshold b v e)^(fusionMoment e v b-1) *
          s (b+fusionMoment e v b*v)) =
      fusionHotKernel s b h v D a e := by
  rw [fusionLocalThreshold_pow b v _ (fusionMoment_pos e v b)]
  unfold fusionNormalizedPointing fusionLocalFactor fusionHotKernel
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  ring

theorem fusionNormalizedPointing_nonneg (b h : ℕ) {a : ℝ} (ha : 0<a) :
    0≤fusionNormalizedPointing b h a := by
  have hn := exactBenchmark_pos (b+2*h)
  unfold fusionNormalizedPointing
  positivity

end SymmetricSubgroupAsymptotics
