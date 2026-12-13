module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierDisplayedPairPilot
section

@[expose] public section

/-! Bounded scalar pair-table rows 0, 2, 3, 4, 5, 6. Each declaration
checks one literal displayed row against its 41 original columns.
No actual normal-subgroup coverage or physical weighting is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

open BinaryCarrierCone BinaryCarrierStarEnvelope BinaryCarrierDisplayedPairTable

private theorem vec_six_zero {α : Type*} (a b c d e f : α) :
    ![a,b,c,d,e,f] (0 : Fin 6) = a := rfl

private theorem vec_six_one {α : Type*} (a b c d e f : α) :
    ![a,b,c,d,e,f] (1 : Fin 6) = b := rfl

private theorem vec_six_two {α : Type*} (a b c d e f : α) :
    ![a,b,c,d,e,f] (2 : Fin 6) = c := rfl

private theorem vec_six_three {α : Type*} (a b c d e f : α) :
    ![a,b,c,d,e,f] (3 : Fin 6) = d := rfl

private theorem vec_six_four {α : Type*} (a b c d e f : α) :
    ![a,b,c,d,e,f] (4 : Fin 6) = e := rfl

private theorem vec_six_five {α : Type*} (a b c d e f : α) :
    ![a,b,c,d,e,f] (5 : Fin 6) = f := rfl

theorem row00_le (j : Fin 41) :
    (displayedRows 0).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 0) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 0) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨0, 0, 0, 0, 1, 6⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (2 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row02_le (j : Fin 41) :
    (displayedRows 2).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 2) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 2) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 2, 1, 1, 4, 4⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row03_le (j : Fin 41) :
    (displayedRows 3).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 3) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 3) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 3, 2, 2, 3, 3⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row04_le (j : Fin 41) :
    (displayedRows 4).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 4) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 4) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 4, 2, 2, 4, 2⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row05_le (j : Fin 41) :
    (displayedRows 5).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 5) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 5) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨3, 6, 3, 3, 6, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row06_le (j : Fin 41) :
    (displayedRows 6).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 6) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 6) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨4, 6, 4, 4, 5, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

end SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

end
end

end

section

@[expose] public section

/-! Bounded scalar pair-table rows 7, 8, 9, 10, 11, 12. Each declaration
checks one literal displayed row against its 41 original columns.
No actual normal-subgroup coverage or physical weighting is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

open BinaryCarrierCone BinaryCarrierStarEnvelope BinaryCarrierDisplayedPairTable

theorem row07_le (j : Fin 41) :
    (displayedRows 7).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 7) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 7) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨4, 7, 4, 4, 4, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row08_le (j : Fin 41) :
    (displayedRows 8).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 8) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 8) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨4, 8, 4, 4, 3, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row09_le (j : Fin 41) :
    (displayedRows 9).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 9) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 9) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨5, 11, 3, 3, 1, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (0 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row10_le (j : Fin 41) :
    (displayedRows 10).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 10) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 10) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨5, 11, 4, 4, 0, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (1 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row11_le (j : Fin 41) :
    (displayedRows 11).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 11) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 11) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨6, 12, 3, 3, 0, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (2 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (1 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row12_le (j : Fin 41) :
    (displayedRows 12).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 12) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 12) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨0, 0, 0, 0, 1, 3⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (2 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

end SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

end
end

end

section

@[expose] public section

/-! Bounded scalar pair-table rows 13, 14, 15, 16, 17, 18. Each declaration
checks one literal displayed row against its 41 original columns.
No actual normal-subgroup coverage or physical weighting is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

open BinaryCarrierCone BinaryCarrierStarEnvelope BinaryCarrierDisplayedPairTable

theorem row13_le (j : Fin 41) :
    (displayedRows 13).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 13) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 13) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 1, 1, 0, 2, 2⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row14_le (j : Fin 41) :
    (displayedRows 14).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 14) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 14) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 2, 1, 1, 2, 1⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row15_le (j : Fin 41) :
    (displayedRows 15).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 15) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 15) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 3, 1, 1, 1, 1⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row16_le (j : Fin 41) :
    (displayedRows 16).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 16) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 16) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 4, 2, 2, 2, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row17_le (j : Fin 41) :
    (displayedRows 17).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 17) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 17) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 3, 2, 1, 3, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row18_le (j : Fin 41) :
    (displayedRows 18).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 18) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 18) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 4, 2, 1, 2, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

end SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

end
end

end

section

@[expose] public section

/-! Bounded scalar pair-table rows 19, 20, 21, 22, 23, 24. Each declaration
checks one literal displayed row against its 41 original columns.
No actual normal-subgroup coverage or physical weighting is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

open BinaryCarrierCone BinaryCarrierStarEnvelope BinaryCarrierDisplayedPairTable

theorem row19_le (j : Fin 41) :
    (displayedRows 19).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 19) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 19) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 5, 2, 2, 1, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row20_le (j : Fin 41) :
    (displayedRows 20).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 20) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 20) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨3, 6, 2, 2, 0, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (1 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row21_le (j : Fin 41) :
    (displayedRows 21).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 21) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 21) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨0, 0, 0, 0, 1, 3⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (2 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row22_le (j : Fin 41) :
    (displayedRows 22).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 22) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 22) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 1, 1, 0, 1, 2⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (3 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row23_le (j : Fin 41) :
    (displayedRows 23).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 23) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 23) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 2, 1, 1, 2, 1⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row24_le (j : Fin 41) :
    (displayedRows 24).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 24) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 24) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 3, 1, 1, 1, 1⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

end SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

end
end

end

section

@[expose] public section

/-! Bounded scalar pair-table rows 25, 26, 27, 28, 29, 30. Each declaration
checks one literal displayed row against its 41 original columns.
No actual normal-subgroup coverage or physical weighting is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

open BinaryCarrierCone BinaryCarrierStarEnvelope BinaryCarrierDisplayedPairTable

theorem row25_le (j : Fin 41) :
    (displayedRows 25).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 25) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 25) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 3, 1, 1, 3, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row26_le (j : Fin 41) :
    (displayedRows 26).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 26) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 26) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 4, 1, 1, 2, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row27_le (j : Fin 41) :
    (displayedRows 27).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 27) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 27) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 5, 1, 2, 1, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row28_le (j : Fin 41) :
    (displayedRows 28).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 28) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 28) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 4, 1, 1, 2, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row29_le (j : Fin 41) :
    (displayedRows 29).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 29) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 29) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 5, 1, 1, 1, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row30_le (j : Fin 41) :
    (displayedRows 30).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 30) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 30) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 6, 1, 2, 0, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (1 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

end SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

end
end

end

section

@[expose] public section

/-! Bounded scalar pair-table rows 31, 32, 33, 34, 35, 36. Each declaration
checks one literal displayed row against its 41 original columns.
No actual normal-subgroup coverage or physical weighting is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

open BinaryCarrierCone BinaryCarrierStarEnvelope BinaryCarrierDisplayedPairTable

theorem row31_le (j : Fin 41) :
    (displayedRows 31).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 31) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 31) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨0, 0, 0, 0, 1, 4⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (2 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row32_le (j : Fin 41) :
    (displayedRows 32).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 32) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 32) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 1, 1, 0, 1, 3⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (3 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row33_le (j : Fin 41) :
    (displayedRows 33).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 33) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 33) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 2, 1, 1, 2, 2⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row34_le (j : Fin 41) :
    (displayedRows 34).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 34) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 34) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 3, 1, 1, 2, 1⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row35_le (j : Fin 41) :
    (displayedRows 35).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 35) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 35) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 4, 1, 1, 1, 1⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (4 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row36_le (j : Fin 41) :
    (displayedRows 36).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 36) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 36) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨1, 5, 2, 2, 2, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

end SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

end
end

end

section

@[expose] public section

/-! Bounded scalar pair-table rows 37, 38, 39, 40. Each declaration
checks one literal displayed row against its 41 original columns.
No actual normal-subgroup coverage or physical weighting is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

open BinaryCarrierCone BinaryCarrierStarEnvelope BinaryCarrierDisplayedPairTable

theorem row37_le (j : Fin 41) :
    (displayedRows 37).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 37) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 37) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 4, 2, 1, 3, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row38_le (j : Fin 41) :
    (displayedRows 38).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 38) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 38) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 5, 2, 1, 2, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row39_le (j : Fin 41) :
    (displayedRows 39).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 39) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 39) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨2, 6, 2, 2, 1, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (5 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

theorem row40_le (j : Fin 41) :
    (displayedRows 40).symmetricSupport (displayedRows j) ≤
      (4 * displayedScale 40) * (4 * displayedScale j) *
        pairMatrix64 (displayedColor 40) (displayedColor j) / 64 := by
  apply displayed_pair_le_of_budget
  change (⟨3, 7, 2, 2, 0, 0⟩ : JointCapacityRow).polygonPairBudget (displayedRows j) ≤
    (4 * (1 : ℝ)) * (4 * displayedScale j) * pairMatrix64 (1 : Fin 6) (displayedColor j) / 64
  fin_cases j <;>
    norm_num [JointCapacityRow.polygonPairBudget, jointCapacityPolygonBudget,
      displayedRows, displayedScale, displayedColor, pairMatrix64,
      vec_six_zero, vec_six_one, vec_six_two, vec_six_three, vec_six_four, vec_six_five]

end SymmetricSubgroupAsymptotics.BinaryCarrierDisplayedPairs

end
end

end
