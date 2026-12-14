import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegular46HeadThreeMonomialData
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
namespace SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

theorem labels_case_0 : ∀ a b : Fin 32,
 colour 0 a = colour 0 b → rank 0 a = rank 0 b → a = b := by decide
theorem advance_case_0 : ∀ a b : Fin 32,
 colour 0 a = colour 0 b → rank 0 a < rank 0 b →
 colour 0 (next 0 a) = colour 0 a ∧ rank 0 (next 0 a) = rank 0 a + 1 := by decide
theorem paths_case_0 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 0) (successorPath 0 a) a = some (next 0 a) := by decide

theorem labels_case_1 : ∀ a b : Fin 32,
 colour 1 a = colour 1 b → rank 1 a = rank 1 b → a = b := by decide
theorem advance_case_1 : ∀ a b : Fin 32,
 colour 1 a = colour 1 b → rank 1 a < rank 1 b →
 colour 1 (next 1 a) = colour 1 a ∧ rank 1 (next 1 a) = rank 1 a + 1 := by decide
theorem paths_case_1 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 1) (successorPath 1 a) a = some (next 1 a) := by decide

theorem labels_case_2 : ∀ a b : Fin 32,
 colour 2 a = colour 2 b → rank 2 a = rank 2 b → a = b := by decide
theorem advance_case_2 : ∀ a b : Fin 32,
 colour 2 a = colour 2 b → rank 2 a < rank 2 b →
 colour 2 (next 2 a) = colour 2 a ∧ rank 2 (next 2 a) = rank 2 a + 1 := by decide
theorem paths_case_2 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 2) (successorPath 2 a) a = some (next 2 a) := by decide

theorem labels_case_3 : ∀ a b : Fin 32,
 colour 3 a = colour 3 b → rank 3 a = rank 3 b → a = b := by decide
theorem advance_case_3 : ∀ a b : Fin 32,
 colour 3 a = colour 3 b → rank 3 a < rank 3 b →
 colour 3 (next 3 a) = colour 3 a ∧ rank 3 (next 3 a) = rank 3 a + 1 := by decide
theorem paths_case_3 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 3) (successorPath 3 a) a = some (next 3 a) := by decide

theorem labels_case_4 : ∀ a b : Fin 32,
 colour 4 a = colour 4 b → rank 4 a = rank 4 b → a = b := by decide
theorem advance_case_4 : ∀ a b : Fin 32,
 colour 4 a = colour 4 b → rank 4 a < rank 4 b →
 colour 4 (next 4 a) = colour 4 a ∧ rank 4 (next 4 a) = rank 4 a + 1 := by decide
theorem paths_case_4 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 4) (successorPath 4 a) a = some (next 4 a) := by decide

theorem labels_case_5 : ∀ a b : Fin 32,
 colour 5 a = colour 5 b → rank 5 a = rank 5 b → a = b := by decide
theorem advance_case_5 : ∀ a b : Fin 32,
 colour 5 a = colour 5 b → rank 5 a < rank 5 b →
 colour 5 (next 5 a) = colour 5 a ∧ rank 5 (next 5 a) = rank 5 a + 1 := by decide
theorem paths_case_5 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 5) (successorPath 5 a) a = some (next 5 a) := by decide

end SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
namespace SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

theorem labels_case_6 : ∀ a b : Fin 32,
 colour 6 a = colour 6 b → rank 6 a = rank 6 b → a = b := by decide
theorem advance_case_6 : ∀ a b : Fin 32,
 colour 6 a = colour 6 b → rank 6 a < rank 6 b →
 colour 6 (next 6 a) = colour 6 a ∧ rank 6 (next 6 a) = rank 6 a + 1 := by decide
theorem paths_case_6 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 6) (successorPath 6 a) a = some (next 6 a) := by decide

theorem labels_case_7 : ∀ a b : Fin 32,
 colour 7 a = colour 7 b → rank 7 a = rank 7 b → a = b := by decide
theorem advance_case_7 : ∀ a b : Fin 32,
 colour 7 a = colour 7 b → rank 7 a < rank 7 b →
 colour 7 (next 7 a) = colour 7 a ∧ rank 7 (next 7 a) = rank 7 a + 1 := by decide
theorem paths_case_7 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 7) (successorPath 7 a) a = some (next 7 a) := by decide

theorem labels_case_8 : ∀ a b : Fin 32,
 colour 8 a = colour 8 b → rank 8 a = rank 8 b → a = b := by decide
theorem advance_case_8 : ∀ a b : Fin 32,
 colour 8 a = colour 8 b → rank 8 a < rank 8 b →
 colour 8 (next 8 a) = colour 8 a ∧ rank 8 (next 8 a) = rank 8 a + 1 := by decide
theorem paths_case_8 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 8) (successorPath 8 a) a = some (next 8 a) := by decide

theorem labels_case_9 : ∀ a b : Fin 32,
 colour 9 a = colour 9 b → rank 9 a = rank 9 b → a = b := by decide
theorem advance_case_9 : ∀ a b : Fin 32,
 colour 9 a = colour 9 b → rank 9 a < rank 9 b →
 colour 9 (next 9 a) = colour 9 a ∧ rank 9 (next 9 a) = rank 9 a + 1 := by decide
theorem paths_case_9 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 9) (successorPath 9 a) a = some (next 9 a) := by decide

theorem labels_case_10 : ∀ a b : Fin 32,
 colour 10 a = colour 10 b → rank 10 a = rank 10 b → a = b := by decide
theorem advance_case_10 : ∀ a b : Fin 32,
 colour 10 a = colour 10 b → rank 10 a < rank 10 b →
 colour 10 (next 10 a) = colour 10 a ∧ rank 10 (next 10 a) = rank 10 a + 1 := by decide
theorem paths_case_10 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 10) (successorPath 10 a) a = some (next 10 a) := by decide

theorem labels_case_11 : ∀ a b : Fin 32,
 colour 11 a = colour 11 b → rank 11 a = rank 11 b → a = b := by decide
theorem advance_case_11 : ∀ a b : Fin 32,
 colour 11 a = colour 11 b → rank 11 a < rank 11 b →
 colour 11 (next 11 a) = colour 11 a ∧ rank 11 (next 11 a) = rank 11 a + 1 := by decide
theorem paths_case_11 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 11) (successorPath 11 a) a = some (next 11 a) := by decide

end SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
namespace SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

theorem labels_case_12 : ∀ a b : Fin 32,
 colour 12 a = colour 12 b → rank 12 a = rank 12 b → a = b := by decide
theorem advance_case_12 : ∀ a b : Fin 32,
 colour 12 a = colour 12 b → rank 12 a < rank 12 b →
 colour 12 (next 12 a) = colour 12 a ∧ rank 12 (next 12 a) = rank 12 a + 1 := by decide
theorem paths_case_12 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 12) (successorPath 12 a) a = some (next 12 a) := by decide

theorem labels_case_13 : ∀ a b : Fin 32,
 colour 13 a = colour 13 b → rank 13 a = rank 13 b → a = b := by decide
theorem advance_case_13 : ∀ a b : Fin 32,
 colour 13 a = colour 13 b → rank 13 a < rank 13 b →
 colour 13 (next 13 a) = colour 13 a ∧ rank 13 (next 13 a) = rank 13 a + 1 := by decide
theorem paths_case_13 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 13) (successorPath 13 a) a = some (next 13 a) := by decide

theorem labels_case_14 : ∀ a b : Fin 32,
 colour 14 a = colour 14 b → rank 14 a = rank 14 b → a = b := by decide
theorem advance_case_14 : ∀ a b : Fin 32,
 colour 14 a = colour 14 b → rank 14 a < rank 14 b →
 colour 14 (next 14 a) = colour 14 a ∧ rank 14 (next 14 a) = rank 14 a + 1 := by decide
theorem paths_case_14 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 14) (successorPath 14 a) a = some (next 14 a) := by decide

theorem labels_case_15 : ∀ a b : Fin 32,
 colour 15 a = colour 15 b → rank 15 a = rank 15 b → a = b := by decide
theorem advance_case_15 : ∀ a b : Fin 32,
 colour 15 a = colour 15 b → rank 15 a < rank 15 b →
 colour 15 (next 15 a) = colour 15 a ∧ rank 15 (next 15 a) = rank 15 a + 1 := by decide
theorem paths_case_15 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 15) (successorPath 15 a) a = some (next 15 a) := by decide

theorem labels_case_16 : ∀ a b : Fin 32,
 colour 16 a = colour 16 b → rank 16 a = rank 16 b → a = b := by decide
theorem advance_case_16 : ∀ a b : Fin 32,
 colour 16 a = colour 16 b → rank 16 a < rank 16 b →
 colour 16 (next 16 a) = colour 16 a ∧ rank 16 (next 16 a) = rank 16 a + 1 := by decide
theorem paths_case_16 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 16) (successorPath 16 a) a = some (next 16 a) := by decide

theorem labels_case_17 : ∀ a b : Fin 32,
 colour 17 a = colour 17 b → rank 17 a = rank 17 b → a = b := by decide
theorem advance_case_17 : ∀ a b : Fin 32,
 colour 17 a = colour 17 b → rank 17 a < rank 17 b →
 colour 17 (next 17 a) = colour 17 a ∧ rank 17 (next 17 a) = rank 17 a + 1 := by decide
theorem paths_case_17 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 17) (successorPath 17 a) a = some (next 17 a) := by decide

end SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
namespace SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

theorem labels_case_18 : ∀ a b : Fin 32,
 colour 18 a = colour 18 b → rank 18 a = rank 18 b → a = b := by decide
theorem advance_case_18 : ∀ a b : Fin 32,
 colour 18 a = colour 18 b → rank 18 a < rank 18 b →
 colour 18 (next 18 a) = colour 18 a ∧ rank 18 (next 18 a) = rank 18 a + 1 := by decide
theorem paths_case_18 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 18) (successorPath 18 a) a = some (next 18 a) := by decide

theorem labels_case_19 : ∀ a b : Fin 32,
 colour 19 a = colour 19 b → rank 19 a = rank 19 b → a = b := by decide
theorem advance_case_19 : ∀ a b : Fin 32,
 colour 19 a = colour 19 b → rank 19 a < rank 19 b →
 colour 19 (next 19 a) = colour 19 a ∧ rank 19 (next 19 a) = rank 19 a + 1 := by decide
theorem paths_case_19 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 19) (successorPath 19 a) a = some (next 19 a) := by decide

theorem labels_case_20 : ∀ a b : Fin 32,
 colour 20 a = colour 20 b → rank 20 a = rank 20 b → a = b := by decide
theorem advance_case_20 : ∀ a b : Fin 32,
 colour 20 a = colour 20 b → rank 20 a < rank 20 b →
 colour 20 (next 20 a) = colour 20 a ∧ rank 20 (next 20 a) = rank 20 a + 1 := by decide
theorem paths_case_20 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 20) (successorPath 20 a) a = some (next 20 a) := by decide

theorem labels_case_21 : ∀ a b : Fin 32,
 colour 21 a = colour 21 b → rank 21 a = rank 21 b → a = b := by decide
theorem advance_case_21 : ∀ a b : Fin 32,
 colour 21 a = colour 21 b → rank 21 a < rank 21 b →
 colour 21 (next 21 a) = colour 21 a ∧ rank 21 (next 21 a) = rank 21 a + 1 := by decide
theorem paths_case_21 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 21) (successorPath 21 a) a = some (next 21 a) := by decide

theorem labels_case_22 : ∀ a b : Fin 32,
 colour 22 a = colour 22 b → rank 22 a = rank 22 b → a = b := by decide
theorem advance_case_22 : ∀ a b : Fin 32,
 colour 22 a = colour 22 b → rank 22 a < rank 22 b →
 colour 22 (next 22 a) = colour 22 a ∧ rank 22 (next 22 a) = rank 22 a + 1 := by decide
theorem paths_case_22 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 22) (successorPath 22 a) a = some (next 22 a) := by decide

theorem labels_case_23 : ∀ a b : Fin 32,
 colour 23 a = colour 23 b → rank 23 a = rank 23 b → a = b := by decide
theorem advance_case_23 : ∀ a b : Fin 32,
 colour 23 a = colour 23 b → rank 23 a < rank 23 b →
 colour 23 (next 23 a) = colour 23 a ∧ rank 23 (next 23 a) = rank 23 a + 1 := by decide
theorem paths_case_23 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 23) (successorPath 23 a) a = some (next 23 a) := by decide

end SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
namespace SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

theorem labels_case_24 : ∀ a b : Fin 32,
 colour 24 a = colour 24 b → rank 24 a = rank 24 b → a = b := by decide
theorem advance_case_24 : ∀ a b : Fin 32,
 colour 24 a = colour 24 b → rank 24 a < rank 24 b →
 colour 24 (next 24 a) = colour 24 a ∧ rank 24 (next 24 a) = rank 24 a + 1 := by decide
theorem paths_case_24 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 24) (successorPath 24 a) a = some (next 24 a) := by decide

theorem labels_case_25 : ∀ a b : Fin 32,
 colour 25 a = colour 25 b → rank 25 a = rank 25 b → a = b := by decide
theorem advance_case_25 : ∀ a b : Fin 32,
 colour 25 a = colour 25 b → rank 25 a < rank 25 b →
 colour 25 (next 25 a) = colour 25 a ∧ rank 25 (next 25 a) = rank 25 a + 1 := by decide
theorem paths_case_25 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 25) (successorPath 25 a) a = some (next 25 a) := by decide

theorem labels_case_26 : ∀ a b : Fin 32,
 colour 26 a = colour 26 b → rank 26 a = rank 26 b → a = b := by decide
theorem advance_case_26 : ∀ a b : Fin 32,
 colour 26 a = colour 26 b → rank 26 a < rank 26 b →
 colour 26 (next 26 a) = colour 26 a ∧ rank 26 (next 26 a) = rank 26 a + 1 := by decide
theorem paths_case_26 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 26) (successorPath 26 a) a = some (next 26 a) := by decide

theorem labels_case_27 : ∀ a b : Fin 32,
 colour 27 a = colour 27 b → rank 27 a = rank 27 b → a = b := by decide
theorem advance_case_27 : ∀ a b : Fin 32,
 colour 27 a = colour 27 b → rank 27 a < rank 27 b →
 colour 27 (next 27 a) = colour 27 a ∧ rank 27 (next 27 a) = rank 27 a + 1 := by decide
theorem paths_case_27 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 27) (successorPath 27 a) a = some (next 27 a) := by decide

theorem labels_case_28 : ∀ a b : Fin 32,
 colour 28 a = colour 28 b → rank 28 a = rank 28 b → a = b := by decide
theorem advance_case_28 : ∀ a b : Fin 32,
 colour 28 a = colour 28 b → rank 28 a < rank 28 b →
 colour 28 (next 28 a) = colour 28 a ∧ rank 28 (next 28 a) = rank 28 a + 1 := by decide
theorem paths_case_28 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 28) (successorPath 28 a) a = some (next 28 a) := by decide

theorem labels_case_29 : ∀ a b : Fin 32,
 colour 29 a = colour 29 b → rank 29 a = rank 29 b → a = b := by decide
theorem advance_case_29 : ∀ a b : Fin 32,
 colour 29 a = colour 29 b → rank 29 a < rank 29 b →
 colour 29 (next 29 a) = colour 29 a ∧ rank 29 (next 29 a) = rank 29 a + 1 := by decide
theorem paths_case_29 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 29) (successorPath 29 a) a = some (next 29 a) := by decide

end SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
namespace SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

theorem labels_case_30 : ∀ a b : Fin 32,
 colour 30 a = colour 30 b → rank 30 a = rank 30 b → a = b := by decide
theorem advance_case_30 : ∀ a b : Fin 32,
 colour 30 a = colour 30 b → rank 30 a < rank 30 b →
 colour 30 (next 30 a) = colour 30 a ∧ rank 30 (next 30 a) = rank 30 a + 1 := by decide
theorem paths_case_30 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 30) (successorPath 30 a) a = some (next 30 a) := by decide

theorem labels_case_31 : ∀ a b : Fin 32,
 colour 31 a = colour 31 b → rank 31 a = rank 31 b → a = b := by decide
theorem advance_case_31 : ∀ a b : Fin 32,
 colour 31 a = colour 31 b → rank 31 a < rank 31 b →
 colour 31 (next 31 a) = colour 31 a ∧ rank 31 (next 31 a) = rank 31 a + 1 := by decide
theorem paths_case_31 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 31) (successorPath 31 a) a = some (next 31 a) := by decide

theorem labels_case_32 : ∀ a b : Fin 32,
 colour 32 a = colour 32 b → rank 32 a = rank 32 b → a = b := by decide
theorem advance_case_32 : ∀ a b : Fin 32,
 colour 32 a = colour 32 b → rank 32 a < rank 32 b →
 colour 32 (next 32 a) = colour 32 a ∧ rank 32 (next 32 a) = rank 32 a + 1 := by decide
theorem paths_case_32 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 32) (successorPath 32 a) a = some (next 32 a) := by decide

theorem labels_case_33 : ∀ a b : Fin 32,
 colour 33 a = colour 33 b → rank 33 a = rank 33 b → a = b := by decide
theorem advance_case_33 : ∀ a b : Fin 32,
 colour 33 a = colour 33 b → rank 33 a < rank 33 b →
 colour 33 (next 33 a) = colour 33 a ∧ rank 33 (next 33 a) = rank 33 a + 1 := by decide
theorem paths_case_33 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 33) (successorPath 33 a) a = some (next 33 a) := by decide

theorem labels_case_34 : ∀ a b : Fin 32,
 colour 34 a = colour 34 b → rank 34 a = rank 34 b → a = b := by decide
theorem advance_case_34 : ∀ a b : Fin 32,
 colour 34 a = colour 34 b → rank 34 a < rank 34 b →
 colour 34 (next 34 a) = colour 34 a ∧ rank 34 (next 34 a) = rank 34 a + 1 := by decide
theorem paths_case_34 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 34) (successorPath 34 a) a = some (next 34 a) := by decide

theorem labels_case_35 : ∀ a b : Fin 32,
 colour 35 a = colour 35 b → rank 35 a = rank 35 b → a = b := by decide
theorem advance_case_35 : ∀ a b : Fin 32,
 colour 35 a = colour 35 b → rank 35 a < rank 35 b →
 colour 35 (next 35 a) = colour 35 a ∧ rank 35 (next 35 a) = rank 35 a + 1 := by decide
theorem paths_case_35 : ∀ a : Fin 32,
 ModuleLeadingOperatorWords.run (step 35) (successorPath 35 a) a = some (next 35 a) := by decide

end SymmetricSubgroupAsymptotics.BinaryRegular46HeadThreeMonomial

end
