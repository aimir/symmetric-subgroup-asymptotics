import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientSimpleIndexBounds
import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NumericalOuterTwoTransport
open PrimitiveSocleRawStructure
/-- Both conventions use the actual range of conjugation in MulAut G. -/
def outerConventionEquiv (G : Type) [Group G] :
    Outer G ≃* CFSG.ComponentClassification.OuterAutomorphisms.Outer G :=
  QuotientGroup.quotientMulEquivOfEq
    -- `Inner` is qualified: Mathlib now also has a root-level `Inner` (port to Lean 4.35, 2026-12-06).
    (show PrimitiveSocleRawStructure.Inner G =
      CFSG.ComponentClassification.OuterAutomorphisms.inner G from rfl)

theorem outer_card_le_of_actual_equiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) {b : ℕ}
    (h : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer H) ≤ b) :
    Nat.card (Outer G) ≤ b := by
  rw [CFSGReduction.outer_card_congr e,
    Nat.card_congr (outerConventionEquiv H).toEquiv]
  exact h

/-- A bound2 is already sufficient for all three required outer payloads at
any genuine least proper index of a nonabelian simple group. -/
theorem sufficient_budget_of_le_two {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hn : ¬IsMulCommutative G) (h : Nat.card (Outer G) ≤ 2)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  have h5 : 5 ≤ ell := nonabelianSimple_leastProperIndex_five_le
    (fun hc => hn (isMulCommutative_iff.mpr hc)) hell.1
  have hlog : (1 : ℝ) ≤ Real.logb 2 (ell : ℝ) := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
      (by norm_num : (0 : ℝ)<2)
      (show (2 : ℝ) ≤ (ell : ℝ) by exact_mod_cast (show 2 ≤ ell by omega))
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)] using hh
  apply SufficientOuterOrderBudget.of_sharp h5
  have hout : (Nat.card (Outer G) : ℝ) ≤ 2 := by exact_mod_cast h
  linarith

end SymmetricSubgroupAsymptotics.NumericalOuterTwoTransport
