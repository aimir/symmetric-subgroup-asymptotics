module

public import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientSimpleIndexBudgetCore
public import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientSimpleIndexNumerics
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawSimpleIndex
public import SymmetricSubgroupAsymptotics.GroupTheory.NonabelianSimpleProperIndex

@[expose] public section

/-! An internal sufficient boundary, strictly separated from the unchanged
published coefficient-three theorem. This is not installed as a public
assumption: actual model proofs must supply it before a final CFSG endpoint
can consume it. The small bounds retain the original finite frontiers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped IsMulCommutative
namespace SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure

namespace SufficientOuterOrderBudget

theorem square_bound {ell out : ℕ} (h : SufficientOuterOrderBudget ell out)
    (hell : 5 ≤ ell) : 4 * out ≤ ell ^ 2 := by
  by_cases hs : ell < 27
  · exact primitive_outerOrder_square_bound ell out hell (h.log_three_of_small hs)
  · exact CFSGSufficientSimpleIndexNumerics.square_bound (by omega) h.log_six

theorem log_six_of_le {ell out r : ℕ} (h : SufficientOuterOrderBudget ell out)
    (hell : 0 < ell) (her : ell ≤ r) : (out : ℝ) ≤ 6 * Real.logb 2 r := by
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hell) (by exact_mod_cast her : (ell : ℝ) ≤ r)
  linarith [h.log_six]

theorem rounding_gap {ell out r : ℕ} (h : SufficientOuterOrderBudget ell out)
    (hell : 0 < ell) (her : ell ≤ r) (hr : 27 ≤ r) (h63 : r ≤ 63) :
    max 2 out + 1 ≤ evenWidth r := by
  by_cases h30 : r < 30
  · exact CFSGSufficientSimpleIndexNumerics.rounding_gap_of_le_twentyFour hr
      (h.le_twentyFour_of_small (by omega))
  · exact CFSGSufficientSimpleIndexNumerics.rounding_gap_thirtyToSixtyThree
      (by omega) h63 (h.log_six_of_le hell her)

end SufficientOuterOrderBudget

def SufficientSimpleIndexBounds : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → ∀ ell : ℕ, LeastProperIndex S ell →
      ell ^ 2 < Nat.card S ∧ SufficientOuterOrderBudget ell (Nat.card (Outer S))

theorem sufficientSimpleIndexBounds_of_published (h : PublishedSimpleIndexBounds) :
    SufficientSimpleIndexBounds := by
  intro S _ _ _ hn ell he
  obtain ⟨ho, hb⟩ := h S hn ell he
  have hf : 5 ≤ ell := nonabelianSimple_leastProperIndex_five_le
    (fun hc => hn (isMulCommutative_iff.mpr hc)) he.1
  exact ⟨ho, SufficientOuterOrderBudget.of_sharp hf hb⟩

end SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure
