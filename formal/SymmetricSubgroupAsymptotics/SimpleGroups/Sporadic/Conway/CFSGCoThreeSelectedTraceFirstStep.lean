module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CFSGCoThreeSelectedTraceData
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exactly the first of fourteen already selected Co3 word applications.
Each of its two actual 22-dimensional matrix-vector transitions is a
kernel-checked coordinate statement. This bounded pilot precedes any
expansion to the other fixed transitions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGCoThreeSelectedTraceFirstStep
open CFSGCoThreeSelectedTraceData

theorem b_first : b *ᵥ vectors 0 = afterB 0 := by
  funext j
  simp only [Matrix.mulVec, dotProduct, a, b, CFSG.Models.MatrixData.matrix,
    String.toUTF8_eq_toByteArray]
  fin_cases j <;> decide +kernel

theorem a_first : a *ᵥ afterB 0 = vectors 1 := by
  funext j
  simp only [Matrix.mulVec, dotProduct, a, b, CFSG.Models.MatrixData.matrix,
    String.toUTF8_eq_toByteArray]
  fin_cases j <;> decide +kernel

end SymmetricSubgroupAsymptotics.CFSGCoThreeSelectedTraceFirstStep
