import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineImprimitiveComponentTransfer

/-!
# The unbounded imprimitive affine margin

The actual wreath tower already bounds its source exponent by Tracey's
half-induced-module theorem and an actual composition series of the literal
primitive component.  This file closes the numerical margin for local degree
at least forty-five from the published Glasby--Praeger--Rosa--Verret
composition-length theorem.  No finite affine catalogue is used here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics

/-- The exact rational upper bound used in the affine-capacity arithmetic.
It follows from the integer inequality `3^32 < 2^51`. -/
theorem fixedTargetCompositionGamma_lt_seventeen_thirtyTwo :
    fixedTargetCompositionGamma < (17 : ℝ) / 32 := by
  have hp : (3 : ℝ) ^ (32 : ℕ) < (2 : ℝ) ^ (51 : ℕ) := by
    norm_num
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 3 ^ (32 : ℕ)) hp
  simp only [Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  unfold fixedTargetCompositionGamma
  norm_num [div_eq_mul_inv] at hlog ⊢
  linarith

namespace Non2UnipotentPrefixFiniteMenu

/-- An integer composition length at most eleven already gives the required
pre-E7 margin from local degree twenty-five.  This is the finite-range
counterpart of the logarithmic tail theorem and keeps the parity loss in
`evenWidth` explicit. -/
theorem primitiveAffine_margin_of_length_le_eleven
    (r s w : ℕ) (hr : 25 ≤ r) (hs : 2 ≤ s) (hw : w = r * s)
    (eta : ℝ)
    (heta : eta ≤ fixedTargetCompositionGamma * ((s : ℝ) / 2) * 11) :
    preE7CharacterRho * w ≤ ((evenWidth w : ℝ) - s) / 8 - eta := by
  have hgamma := fixedTargetCompositionGamma_lt_seventeen_thirtyTwo
  have heta' : eta < (187 : ℝ) / 64 * s := by
    calc
      eta ≤ fixedTargetCompositionGamma * ((s : ℝ) / 2) * 11 := heta
      _ < ((17 : ℝ) / 32) * ((s : ℝ) / 2) * 11 := by
        have hsPos : 0 < (s : ℝ) := by positivity
        nlinarith
      _ = (187 : ℝ) / 64 * s := by ring
  have heven : (w : ℝ) ≤ evenWidth w + 1 := by
    exact_mod_cast width_le_evenWidth_add_one w
  have hrR : (25 : ℝ) ≤ r := by exact_mod_cast hr
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hwR : (w : ℝ) = r * s := by exact_mod_cast hw
  unfold preE7CharacterRho
  rw [hwR]
  nlinarith

/-- An integer composition length at most fourteen gives the required
pre-E7 margin from local degree thirty-two. -/
theorem primitiveAffine_margin_of_length_le_fourteen
    (r s w : ℕ) (hr : 32 ≤ r) (hs : 2 ≤ s) (hw : w = r * s)
    (eta : ℝ)
    (heta : eta ≤ fixedTargetCompositionGamma * ((s : ℝ) / 2) * 14) :
    preE7CharacterRho * w ≤ ((evenWidth w : ℝ) - s) / 8 - eta := by
  have hgamma := fixedTargetCompositionGamma_lt_seventeen_thirtyTwo
  have heta' : eta < (119 : ℝ) / 32 * s := by
    calc
      eta ≤ fixedTargetCompositionGamma * ((s : ℝ) / 2) * 14 := heta
      _ < ((17 : ℝ) / 32) * ((s : ℝ) / 2) * 14 := by
        have hsPos : 0 < (s : ℝ) := by positivity
        nlinarith
      _ = (119 : ℝ) / 32 * s := by ring
  have heven : (w : ℝ) ≤ evenWidth w + 1 := by
    exact_mod_cast width_le_evenWidth_add_one w
  have hrR : (32 : ℝ) ≤ r := by exact_mod_cast hr
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hwR : (w : ℝ) = r * s := by exact_mod_cast hw
  unfold preE7CharacterRho
  rw [hwR]
  nlinarith

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
