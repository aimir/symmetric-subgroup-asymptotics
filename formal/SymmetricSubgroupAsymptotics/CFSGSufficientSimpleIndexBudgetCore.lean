module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

@[expose] public section

/-! Minimal outer-order budget boundary. These are the original structure,
monotonicity and sharp-budget constructor moved verbatim from
CFSGSufficientSimpleIndexBounds. The classifier and compression numerics
are deliberately downstream. This file is to be used with the accompanying
Bounds compatibility refactor, never alongside duplicate declarations. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure

structure SufficientOuterOrderBudget (ell out : ℕ) : Prop where
  log_six : (out : ℝ) ≤ 6 * Real.logb 2 ell
  log_three_of_small : ell < 27 → (out : ℝ) ≤ 3 * Real.logb 2 ell
  le_twentyFour_of_small : ell < 30 → out ≤ 24

namespace SufficientOuterOrderBudget

theorem mono {ell a b : ℕ} (h : SufficientOuterOrderBudget ell b) (hab : a ≤ b) :
    SufficientOuterOrderBudget ell a := by
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact ⟨habR.trans h.log_six, fun he => habR.trans (h.log_three_of_small he),
    fun he => hab.trans (h.le_twentyFour_of_small he)⟩

theorem of_sharp {ell out : ℕ} (hell : 5 ≤ ell)
    (hout : (out : ℝ) ≤ 3 * Real.logb 2 ell) :
    SufficientOuterOrderBudget ell out := by
  have hL : 0 ≤ Real.logb 2 (ell : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (show 1 ≤ ell by omega))
  refine ⟨by linarith, fun _ => hout, ?_⟩
  intro hs
  have he : (ell : ℝ) ≤ (2 : ℝ) ^ 5 := by
    exact_mod_cast (show ell ≤ 2 ^ 5 by omega)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast (show 0 < ell by omega)) he
  simp only [Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hl
  norm_num at hl
  have ho : (out : ℝ) ≤ 24 := by linarith
  exact_mod_cast ho

end SufficientOuterOrderBudget
end SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure
