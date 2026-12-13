import SymmetricSubgroupAsymptotics.Analysis.NumericalOuterTwoTransport
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NumericalOuterBoundSix
open PrimitiveSocleRawStructure

/-- The least proper index is at least five, so even an outer bound six
pays the original three numerical fields. Sharp outer order two is unnecessary. -/
theorem sufficient_budget {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hn : ¬IsMulCommutative G) (h : Nat.card (Outer G) ≤ 6)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  have h5 : 5 ≤ ell := nonabelianSimple_leastProperIndex_five_le
    (fun hc => hn (isMulCommutative_iff.mpr hc)) hell.1
  have hlog : (2 : ℝ) ≤ Real.logb 2 (ell : ℝ) := by
    -- Lean 4.35: the cast is stated in ℝ first (the inline `exact_mod_cast` met `↑(2 ^ 2) ≤ ?m`).
    have h4 : ((2 : ℝ)^2) ≤ (ell : ℝ) := by exact_mod_cast (show 2^2 ≤ ell by omega)
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
      (by norm_num : (0 : ℝ)<(2 : ℝ)^2) h4
    simpa only [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2), mul_one, Nat.cast_ofNat] using hh
  apply SufficientOuterOrderBudget.of_sharp h5
  have hout : (Nat.card (Outer G) : ℝ) ≤ 6 := by exact_mod_cast h
  linarith

end SymmetricSubgroupAsymptotics.NumericalOuterBoundSix
