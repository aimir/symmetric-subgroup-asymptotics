import SymmetricSubgroupAsymptotics.Binary.RDT.RDTDegreeEightNormalWords
import SymmetricSubgroupAsymptotics.Certificates.Normal8.Registry8T
import SymmetricSubgroupAsymptotics.Certificates.RDTNormal8T28.Registry
import SymmetricSubgroupAsymptotics.Certificates.RDTNormal8T29.Registry
import SymmetricSubgroupAsymptotics.Certificates.RDTNormal8T31.Registry
section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T15
open BinaryNormal8T15
local instance : Group Source := BinaryMenuCayley8T15.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N3.kernel
    N3.normalGenerators N3.state.generated).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N5.kernel
    N5.normalGenerators N5.state.generated).trans (by decide)

theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N6.kernel
    N6.normalGenerators N6.state.generated).trans (by decide)

theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N7.kernel
    N7.normalGenerators N7.state.generated).trans (by decide)

theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N8.kernel
    N8.normalGenerators N8.state.generated).trans (by decide)

theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N9.kernel
    N9.normalGenerators N9.state.generated).trans (by decide)

theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N10.kernel
    N10.normalGenerators N10.state.generated).trans (by decide)

theorem normal_bound_11 : MarkedC4.normalGen N11.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N11.kernel
    N11.normalGenerators N11.state.generated).trans (by decide)

private def selected12 : Fin 2 → Fin 3 := ![1,2]
private def words12 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨0⟩,1),(⟨3⟩,1)],
  [(⟨4⟩,0)],
  [(⟨2⟩,1)]]
private theorem words12_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N12.normalGenerators ∘ selected12) (words12 j) =
      N12.normalGenerators j := by decide +kernel
theorem normal_bound_12 : MarkedC4.normalGen N12.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N12.kernel
    N12.normalGenerators N12.state.generated selected12 words12 words12_checked).trans (by decide)

theorem normal_bound_13 : MarkedC4.normalGen N13.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N13.kernel
    N13.normalGenerators N13.state.generated).trans (by decide)

private def selected14 : Fin 2 → Fin 3 := ![1,2]
private def words14 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨0⟩,1),(⟨4⟩,1)],
  [(⟨4⟩,0)],
  [(⟨5⟩,1)]]
private theorem words14_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N14.normalGenerators ∘ selected14) (words14 j) =
      N14.normalGenerators j := by decide +kernel
theorem normal_bound_14 : MarkedC4.normalGen N14.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N14.kernel
    N14.normalGenerators N14.state.generated selected14 words14 words14_checked).trans (by decide)

theorem normal_bound_15 : MarkedC4.normalGen N15.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N15.kernel
    N15.normalGenerators N15.state.generated).trans (by decide)

theorem normal_bound_16 : MarkedC4.normalGen N16.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N16.kernel
    N16.normalGenerators N16.state.generated).trans (by decide)

theorem normal_bound_17 : MarkedC4.normalGen N17.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N17.kernel
    N17.normalGenerators N17.state.generated).trans (by decide)

theorem normal_bound_18 : MarkedC4.normalGen N18.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N18.kernel
    N18.normalGenerators N18.state.generated).trans (by decide)

theorem normal_bound_19 (hproper : N19.kernel ≠ ⊤) : MarkedC4.normalGen N19.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N19.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11
  · exact normal_bound_12
  · exact normal_bound_13
  · exact normal_bound_14
  · exact normal_bound_15
  · exact normal_bound_16
  · exact normal_bound_17
  · exact normal_bound_18
  · exact normal_bound_19 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T15

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T16
open BinaryNormal8T16
local instance : Group Source := BinaryMenuCayley8T16.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N3.kernel
    N3.normalGenerators N3.state.generated).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

private def selected5 : Fin 1 → Fin 3 := ![2]
private def words5 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨4⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨4⟩,0)]]
private theorem words5_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N5.normalGenerators ∘ selected5) (words5 j) =
      N5.normalGenerators j := by decide +kernel
theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N5.kernel
    N5.normalGenerators N5.state.generated selected5 words5 words5_checked).trans (by decide)

theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N6.kernel
    N6.normalGenerators N6.state.generated).trans (by decide)

theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N7.kernel
    N7.normalGenerators N7.state.generated).trans (by decide)

theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N8.kernel
    N8.normalGenerators N8.state.generated).trans (by decide)

private def selected9 : Fin 1 → Fin 3 := ![0]
private def words9 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨12⟩,0)],
  [(⟨8⟩,0)],
  [(⟨0⟩,0)]]
private theorem words9_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N9.normalGenerators ∘ selected9) (words9 j) =
      N9.normalGenerators j := by decide +kernel
theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N9.kernel
    N9.normalGenerators N9.state.generated selected9 words9 words9_checked).trans (by decide)

private def selected10 : Fin 2 → Fin 4 := ![0,1]
private def words10 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨1⟩,0)],
  [(⟨12⟩,1)],
  [(⟨8⟩,1)],
  [(⟨0⟩,1)]]
private theorem words10_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N10.normalGenerators ∘ selected10) (words10 j) =
      N10.normalGenerators j := by decide +kernel
theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N10.kernel
    N10.normalGenerators N10.state.generated selected10 words10 words10_checked).trans (by decide)

theorem normal_bound_11 (hproper : N11.kernel ≠ ⊤) : MarkedC4.normalGen N11.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N11.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T16

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T17
open BinaryNormal8T17
local instance : Group Source := BinaryMenuCayley8T17.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N3.kernel
    N3.normalGenerators N3.state.generated).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N5.kernel
    N5.normalGenerators N5.state.generated).trans (by decide)

theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N6.kernel
    N6.normalGenerators N6.state.generated).trans (by decide)

private def selected7 : Fin 2 → Fin 3 := ![0,1]
private def words7 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,1)],
  [(⟨12⟩,1)]]
private theorem words7_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N7.normalGenerators ∘ selected7) (words7 j) =
      N7.normalGenerators j := by decide +kernel
theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N7.kernel
    N7.normalGenerators N7.state.generated selected7 words7 words7_checked).trans (by decide)

private def selected8 : Fin 1 → Fin 4 := ![0]
private def words8 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)]]
private theorem words8_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N8.normalGenerators ∘ selected8) (words8 j) =
      N8.normalGenerators j := by decide +kernel
theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N8.kernel
    N8.normalGenerators N8.state.generated selected8 words8 words8_checked).trans (by decide)

private def selected9 : Fin 2 → Fin 4 := ![1,3]
private def words9 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,1),(⟨1⟩,1)],
  [(⟨0⟩,0)],
  [(⟨12⟩,0)],
  [(⟨0⟩,1)]]
private theorem words9_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N9.normalGenerators ∘ selected9) (words9 j) =
      N9.normalGenerators j := by decide +kernel
theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N9.kernel
    N9.normalGenerators N9.state.generated selected9 words9 words9_checked).trans (by decide)

theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N10.kernel
    N10.normalGenerators N10.state.generated).trans (by decide)

theorem normal_bound_11 (hproper : N11.kernel ≠ ⊤) : MarkedC4.normalGen N11.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N11.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T17

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T18
open BinaryNormal8T18
local instance : Group Source := BinaryMenuCayley8T18.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N3.kernel
    N3.normalGenerators N3.state.generated).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N5.kernel
    N5.normalGenerators N5.state.generated).trans (by decide)

theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N6.kernel
    N6.normalGenerators N6.state.generated).trans (by decide)

theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N7.kernel
    N7.normalGenerators N7.state.generated).trans (by decide)

theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N8.kernel
    N8.normalGenerators N8.state.generated).trans (by decide)

theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N9.kernel
    N9.normalGenerators N9.state.generated).trans (by decide)

theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N10.kernel
    N10.normalGenerators N10.state.generated).trans (by decide)

private def selected11 : Fin 2 → Fin 3 := ![0,1]
private def words11 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,1)],
  [(⟨0⟩,0),(⟨12⟩,1)]]
private theorem words11_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N11.normalGenerators ∘ selected11) (words11 j) =
      N11.normalGenerators j := by decide +kernel
theorem normal_bound_11 : MarkedC4.normalGen N11.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N11.kernel
    N11.normalGenerators N11.state.generated selected11 words11 words11_checked).trans (by decide)

private def selected12 : Fin 2 → Fin 3 := ![0,1]
private def words12 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,1)],
  [(⟨12⟩,0)]]
private theorem words12_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N12.normalGenerators ∘ selected12) (words12 j) =
      N12.normalGenerators j := by decide +kernel
theorem normal_bound_12 : MarkedC4.normalGen N12.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N12.kernel
    N12.normalGenerators N12.state.generated selected12 words12 words12_checked).trans (by decide)

private def selected13 : Fin 2 → Fin 3 := ![0,2]
private def words13 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨12⟩,0)],
  [(⟨0⟩,1)]]
private theorem words13_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N13.normalGenerators ∘ selected13) (words13 j) =
      N13.normalGenerators j := by decide +kernel
theorem normal_bound_13 : MarkedC4.normalGen N13.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N13.kernel
    N13.normalGenerators N13.state.generated selected13 words13 words13_checked).trans (by decide)

private def selected14 : Fin 1 → Fin 3 := ![2]
private def words14 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨2⟩,0)]]
private theorem words14_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N14.normalGenerators ∘ selected14) (words14 j) =
      N14.normalGenerators j := by decide +kernel
theorem normal_bound_14 : MarkedC4.normalGen N14.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N14.kernel
    N14.normalGenerators N14.state.generated selected14 words14 words14_checked).trans (by decide)

private def selected15 : Fin 1 → Fin 3 := ![2]
private def words15 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨2⟩,0)]]
private theorem words15_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N15.normalGenerators ∘ selected15) (words15 j) =
      N15.normalGenerators j := by decide +kernel
theorem normal_bound_15 : MarkedC4.normalGen N15.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N15.kernel
    N15.normalGenerators N15.state.generated selected15 words15 words15_checked).trans (by decide)

private def selected16 : Fin 1 → Fin 3 := ![2]
private def words16 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨2⟩,0)]]
private theorem words16_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N16.normalGenerators ∘ selected16) (words16 j) =
      N16.normalGenerators j := by decide +kernel
theorem normal_bound_16 : MarkedC4.normalGen N16.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N16.kernel
    N16.normalGenerators N16.state.generated selected16 words16 words16_checked).trans (by decide)

private def selected17 : Fin 1 → Fin 3 := ![2]
private def words17 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨2⟩,0)]]
private theorem words17_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N17.normalGenerators ∘ selected17) (words17 j) =
      N17.normalGenerators j := by decide +kernel
theorem normal_bound_17 : MarkedC4.normalGen N17.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N17.kernel
    N17.normalGenerators N17.state.generated selected17 words17 words17_checked).trans (by decide)

private def selected18 : Fin 2 → Fin 4 := ![0,1]
private def words18 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,1)],
  [(⟨12⟩,0),(⟨12⟩,1)],
  [(⟨12⟩,1)]]
private theorem words18_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N18.normalGenerators ∘ selected18) (words18 j) =
      N18.normalGenerators j := by decide +kernel
theorem normal_bound_18 : MarkedC4.normalGen N18.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N18.kernel
    N18.normalGenerators N18.state.generated selected18 words18 words18_checked).trans (by decide)

private def selected19 : Fin 2 → Fin 4 := ![0,3]
private def words19 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨3⟩,1)],
  [(⟨0⟩,1),(⟨2⟩,1)],
  [(⟨2⟩,1)]]
private theorem words19_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N19.normalGenerators ∘ selected19) (words19 j) =
      N19.normalGenerators j := by decide +kernel
theorem normal_bound_19 : MarkedC4.normalGen N19.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N19.kernel
    N19.normalGenerators N19.state.generated selected19 words19 words19_checked).trans (by decide)

private def selected20 : Fin 2 → Fin 4 := ![0,3]
private def words20 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨0⟩,1)],
  [(⟨0⟩,1),(⟨1⟩,1)],
  [(⟨2⟩,1)]]
private theorem words20_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N20.normalGenerators ∘ selected20) (words20 j) =
      N20.normalGenerators j := by decide +kernel
theorem normal_bound_20 : MarkedC4.normalGen N20.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N20.kernel
    N20.normalGenerators N20.state.generated selected20 words20 words20_checked).trans (by decide)

private def selected21 : Fin 2 → Fin 4 := ![0,3]
private def words21 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨3⟩,1)],
  [(⟨12⟩,0)],
  [(⟨2⟩,1)]]
private theorem words21_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N21.normalGenerators ∘ selected21) (words21 j) =
      N21.normalGenerators j := by decide +kernel
theorem normal_bound_21 : MarkedC4.normalGen N21.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N21.kernel
    N21.normalGenerators N21.state.generated selected21 words21 words21_checked).trans (by decide)

private def selected22 : Fin 2 → Fin 4 := ![0,3]
private def words22 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨0⟩,1)],
  [(⟨12⟩,0)],
  [(⟨2⟩,1)]]
private theorem words22_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N22.normalGenerators ∘ selected22) (words22 j) =
      N22.normalGenerators j := by decide +kernel
theorem normal_bound_22 : MarkedC4.normalGen N22.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N22.kernel
    N22.normalGenerators N22.state.generated selected22 words22 words22_checked).trans (by decide)

private def selected23 : Fin 2 → Fin 4 := ![0,3]
private def words23 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨12⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨2⟩,1)],
  [(⟨2⟩,1)]]
private theorem words23_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N23.normalGenerators ∘ selected23) (words23 j) =
      N23.normalGenerators j := by decide +kernel
theorem normal_bound_23 : MarkedC4.normalGen N23.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N23.kernel
    N23.normalGenerators N23.state.generated selected23 words23 words23_checked).trans (by decide)

private def selected24 : Fin 2 → Fin 4 := ![0,3]
private def words24 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨12⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨0⟩,1)],
  [(⟨2⟩,1)]]
private theorem words24_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N24.normalGenerators ∘ selected24) (words24 j) =
      N24.normalGenerators j := by decide +kernel
theorem normal_bound_24 : MarkedC4.normalGen N24.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N24.kernel
    N24.normalGenerators N24.state.generated selected24 words24 words24_checked).trans (by decide)

theorem normal_bound_25 (hproper : N25.kernel ≠ ⊤) : MarkedC4.normalGen N25.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N25.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11
  · exact normal_bound_12
  · exact normal_bound_13
  · exact normal_bound_14
  · exact normal_bound_15
  · exact normal_bound_16
  · exact normal_bound_17
  · exact normal_bound_18
  · exact normal_bound_19
  · exact normal_bound_20
  · exact normal_bound_21
  · exact normal_bound_22
  · exact normal_bound_23
  · exact normal_bound_24
  · exact normal_bound_25 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T18

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T19
open BinaryNormal8T19
local instance : Group Source := BinaryMenuCayley8T19.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N3.kernel
    N3.normalGenerators N3.state.generated).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

private def selected5 : Fin 1 → Fin 3 := ![0]
private def words5 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)]]
private theorem words5_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N5.normalGenerators ∘ selected5) (words5 j) =
      N5.normalGenerators j := by decide +kernel
theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N5.kernel
    N5.normalGenerators N5.state.generated selected5 words5 words5_checked).trans (by decide)

private def selected6 : Fin 2 → Fin 3 := ![0,1]
private def words6 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,1)],
  [(⟨1⟩,1)]]
private theorem words6_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N6.normalGenerators ∘ selected6) (words6 j) =
      N6.normalGenerators j := by decide +kernel
theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N6.kernel
    N6.normalGenerators N6.state.generated selected6 words6 words6_checked).trans (by decide)

private def selected7 : Fin 1 → Fin 3 := ![0]
private def words7 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨1⟩,0)]]
private theorem words7_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N7.normalGenerators ∘ selected7) (words7 j) =
      N7.normalGenerators j := by decide +kernel
theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N7.kernel
    N7.normalGenerators N7.state.generated selected7 words7 words7_checked).trans (by decide)

private def selected8 : Fin 1 → Fin 3 := ![0]
private def words8 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨4⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨16⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨12⟩,0)]]
private theorem words8_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N8.normalGenerators ∘ selected8) (words8 j) =
      N8.normalGenerators j := by decide +kernel
theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N8.kernel
    N8.normalGenerators N8.state.generated selected8 words8 words8_checked).trans (by decide)

private def selected9 : Fin 1 → Fin 3 := ![1]
private def words9 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)]]
private theorem words9_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N9.normalGenerators ∘ selected9) (words9 j) =
      N9.normalGenerators j := by decide +kernel
theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N9.kernel
    N9.normalGenerators N9.state.generated selected9 words9 words9_checked).trans (by decide)

private def selected10 : Fin 2 → Fin 4 := ![0,2]
private def words10 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,1),(⟨1⟩,1)],
  [(⟨2⟩,1)],
  [(⟨0⟩,1),(⟨3⟩,1)]]
private theorem words10_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N10.normalGenerators ∘ selected10) (words10 j) =
      N10.normalGenerators j := by decide +kernel
theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N10.kernel
    N10.normalGenerators N10.state.generated selected10 words10 words10_checked).trans (by decide)

theorem normal_bound_11 (hproper : N11.kernel ≠ ⊤) : MarkedC4.normalGen N11.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N11.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T19

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T20
open BinaryNormal8T20
local instance : Group Source := BinaryMenuCayley8T20.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N3.kernel
    N3.normalGenerators N3.state.generated).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N5.kernel
    N5.normalGenerators N5.state.generated).trans (by decide)

private def selected6 : Fin 2 → Fin 3 := ![0,1]
private def words6 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨4⟩,0)],
  [(⟨1⟩,1)],
  [(⟨0⟩,0),(⟨4⟩,0)]]
private theorem words6_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N6.normalGenerators ∘ selected6) (words6 j) =
      N6.normalGenerators j := by decide +kernel
theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N6.kernel
    N6.normalGenerators N6.state.generated selected6 words6 words6_checked).trans (by decide)

private def selected7 : Fin 1 → Fin 3 := ![0]
private def words7 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨2⟩,0)]]
private theorem words7_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N7.normalGenerators ∘ selected7) (words7 j) =
      N7.normalGenerators j := by decide +kernel
theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N7.kernel
    N7.normalGenerators N7.state.generated selected7 words7 words7_checked).trans (by decide)

private def selected8 : Fin 1 → Fin 3 := ![0]
private def words8 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨1⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨2⟩,0)]]
private theorem words8_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N8.normalGenerators ∘ selected8) (words8 j) =
      N8.normalGenerators j := by decide +kernel
theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N8.kernel
    N8.normalGenerators N8.state.generated selected8 words8 words8_checked).trans (by decide)

private def selected9 : Fin 1 → Fin 3 := ![0]
private def words9 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨12⟩,0)],
  [(⟨8⟩,0)],
  [(⟨0⟩,0)]]
private theorem words9_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N9.normalGenerators ∘ selected9) (words9 j) =
      N9.normalGenerators j := by decide +kernel
theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N9.kernel
    N9.normalGenerators N9.state.generated selected9 words9 words9_checked).trans (by decide)

private def selected10 : Fin 2 → Fin 4 := ![0,2]
private def words10 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨12⟩,0)],
  [(⟨8⟩,0)],
  [(⟨1⟩,1)],
  [(⟨0⟩,0)]]
private theorem words10_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N10.normalGenerators ∘ selected10) (words10 j) =
      N10.normalGenerators j := by decide +kernel
theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N10.kernel
    N10.normalGenerators N10.state.generated selected10 words10 words10_checked).trans (by decide)

theorem normal_bound_11 (hproper : N11.kernel ≠ ⊤) : MarkedC4.normalGen N11.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N11.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T20

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T21
open BinaryNormal8T21
local instance : Group Source := BinaryMenuCayley8T21.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N3.kernel
    N3.normalGenerators N3.state.generated).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

private def selected5 : Fin 1 → Fin 3 := ![0]
private def words5 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨5⟩,0)],
  [(⟨0⟩,0),(⟨4⟩,0)],
  [(⟨0⟩,0),(⟨5⟩,0)]]
private theorem words5_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N5.normalGenerators ∘ selected5) (words5 j) =
      N5.normalGenerators j := by decide +kernel
theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N5.kernel
    N5.normalGenerators N5.state.generated selected5 words5 words5_checked).trans (by decide)

private def selected6 : Fin 1 → Fin 3 := ![1]
private def words6 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨5⟩,0)],
  [(⟨4⟩,0)],
  [(⟨0⟩,0),(⟨4⟩,0)]]
private theorem words6_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N6.normalGenerators ∘ selected6) (words6 j) =
      N6.normalGenerators j := by decide +kernel
theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N6.kernel
    N6.normalGenerators N6.state.generated selected6 words6 words6_checked).trans (by decide)

private def selected7 : Fin 2 → Fin 3 := ![0,1]
private def words7 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨8⟩,0)],
  [(⟨4⟩,1)],
  [(⟨0⟩,1)]]
private theorem words7_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N7.normalGenerators ∘ selected7) (words7 j) =
      N7.normalGenerators j := by decide +kernel
theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N7.kernel
    N7.normalGenerators N7.state.generated selected7 words7 words7_checked).trans (by decide)

private def selected8 : Fin 1 → Fin 3 := ![0]
private def words8 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨10⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨8⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨10⟩,0)]]
private theorem words8_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N8.normalGenerators ∘ selected8) (words8 j) =
      N8.normalGenerators j := by decide +kernel
theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N8.kernel
    N8.normalGenerators N8.state.generated selected8 words8 words8_checked).trans (by decide)

private def selected9 : Fin 2 → Fin 4 := ![0,2]
private def words9 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨8⟩,0)],
  [(⟨0⟩,1),(⟨5⟩,1)],
  [(⟨4⟩,1)],
  [(⟨0⟩,1),(⟨4⟩,1)]]
private theorem words9_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N9.normalGenerators ∘ selected9) (words9 j) =
      N9.normalGenerators j := by decide +kernel
theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N9.kernel
    N9.normalGenerators N9.state.generated selected9 words9 words9_checked).trans (by decide)

private def selected10 : Fin 1 → Fin 4 := ![0]
private def words10 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨5⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨4⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨5⟩,0)]]
private theorem words10_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N10.normalGenerators ∘ selected10) (words10 j) =
      N10.normalGenerators j := by decide +kernel
theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N10.kernel
    N10.normalGenerators N10.state.generated selected10 words10 words10_checked).trans (by decide)

theorem normal_bound_11 (hproper : N11.kernel ≠ ⊤) : MarkedC4.normalGen N11.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N11.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T21

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T28
open RDTBinaryNormal8T28
local instance : Group Source := BinaryMenuCayley8T28.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

private def selected3 : Fin 1 → Fin 3 := ![2]
private def words3 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0),(⟨8⟩,0)],
  [(⟨8⟩,0)]]
private theorem words3_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N3.normalGenerators ∘ selected3) (words3 j) =
      N3.normalGenerators j := by decide +kernel
theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N3.kernel
    N3.normalGenerators N3.state.generated selected3 words3 words3_checked).trans (by decide)

private def selected4 : Fin 1 → Fin 3 := ![2]
private def words4 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨3⟩,0)]]
private theorem words4_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N4.normalGenerators ∘ selected4) (words4 j) =
      N4.normalGenerators j := by decide +kernel
theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N4.kernel
    N4.normalGenerators N4.state.generated selected4 words4 words4_checked).trans (by decide)

private def selected5 : Fin 1 → Fin 3 := ![2]
private def words5 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨18⟩,0)],
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨18⟩,0)]]
private theorem words5_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N5.normalGenerators ∘ selected5) (words5 j) =
      N5.normalGenerators j := by decide +kernel
theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N5.kernel
    N5.normalGenerators N5.state.generated selected5 words5 words5_checked).trans (by decide)

private def selected6 : Fin 2 → Fin 4 := ![2,3]
private def words6 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0),(⟨8⟩,0)],
  [(⟨8⟩,0)],
  [(⟨3⟩,1)]]
private theorem words6_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N6.normalGenerators ∘ selected6) (words6 j) =
      N6.normalGenerators j := by decide +kernel
theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N6.kernel
    N6.normalGenerators N6.state.generated selected6 words6 words6_checked).trans (by decide)

private def selected7 : Fin 1 → Fin 4 := ![3]
private def words7 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨1⟩,0),(⟨8⟩,0),(⟨9⟩,0)],
  [(⟨8⟩,0),(⟨9⟩,0)],
  [(⟨1⟩,0),(⟨9⟩,0)],
  [(⟨8⟩,0)]]
private theorem words7_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N7.normalGenerators ∘ selected7) (words7 j) =
      N7.normalGenerators j := by decide +kernel
theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N7.kernel
    N7.normalGenerators N7.state.generated selected7 words7 words7_checked).trans (by decide)

private def selected8 : Fin 1 → Fin 4 := ![3]
private def words8 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨10⟩,0)],
  [(⟨11⟩,0)]]
private theorem words8_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N8.normalGenerators ∘ selected8) (words8 j) =
      N8.normalGenerators j := by decide +kernel
theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N8.kernel
    N8.normalGenerators N8.state.generated selected8 words8 words8_checked).trans (by decide)

private def selected9 : Fin 1 → Fin 5 := ![4]
private def words9 : Fin 5 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨9⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨17⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0)]]
private theorem words9_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N9.normalGenerators ∘ selected9) (words9 j) =
      N9.normalGenerators j := by decide +kernel
theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N9.kernel
    N9.normalGenerators N9.state.generated selected9 words9 words9_checked).trans (by decide)

private def selected10 : Fin 1 → Fin 5 := ![4]
private def words10 : Fin 5 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨4⟩,0)],
  [(⟨2⟩,0)]]
private theorem words10_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N10.normalGenerators ∘ selected10) (words10 j) =
      N10.normalGenerators j := by decide +kernel
theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N10.kernel
    N10.normalGenerators N10.state.generated selected10 words10 words10_checked).trans (by decide)

private def selected11 : Fin 2 → Fin 5 := ![3,4]
private def words11 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨1⟩,1),(⟨9⟩,1)],
  [(⟨3⟩,0)],
  [(⟨8⟩,1)]]
private theorem words11_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N11.normalGenerators ∘ selected11) (words11 j) =
      N11.normalGenerators j := by decide +kernel
theorem normal_bound_11 : MarkedC4.normalGen N11.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N11.kernel
    N11.normalGenerators N11.state.generated selected11 words11 words11_checked).trans (by decide)

theorem normal_bound_12 (hproper : N12.kernel ≠ ⊤) : MarkedC4.normalGen N12.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N12.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11
  · exact normal_bound_12 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T28

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T29
open RDTBinaryNormal8T29
local instance : Group Source := BinaryMenuCayley8T29.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N3.kernel
    N3.normalGenerators N3.state.generated).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

private def selected5 : Fin 2 → Fin 3 := ![1,2]
private def words5 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)],
  [(⟨0⟩,1)]]
private theorem words5_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N5.normalGenerators ∘ selected5) (words5 j) =
      N5.normalGenerators j := by decide +kernel
theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N5.kernel
    N5.normalGenerators N5.state.generated selected5 words5 words5_checked).trans (by decide)

private def selected6 : Fin 1 → Fin 3 := ![2]
private def words6 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0)]]
private theorem words6_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N6.normalGenerators ∘ selected6) (words6 j) =
      N6.normalGenerators j := by decide +kernel
theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N6.kernel
    N6.normalGenerators N6.state.generated selected6 words6 words6_checked).trans (by decide)

private def selected7 : Fin 1 → Fin 3 := ![2]
private def words7 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0)]]
private theorem words7_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N7.normalGenerators ∘ selected7) (words7 j) =
      N7.normalGenerators j := by decide +kernel
theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N7.kernel
    N7.normalGenerators N7.state.generated selected7 words7 words7_checked).trans (by decide)

private def selected8 : Fin 1 → Fin 3 := ![2]
private def words8 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨1⟩,0)]]
private theorem words8_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N8.normalGenerators ∘ selected8) (words8 j) =
      N8.normalGenerators j := by decide +kernel
theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N8.kernel
    N8.normalGenerators N8.state.generated selected8 words8 words8_checked).trans (by decide)

private def selected9 : Fin 1 → Fin 3 := ![2]
private def words9 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨1⟩,0)]]
private theorem words9_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N9.normalGenerators ∘ selected9) (words9 j) =
      N9.normalGenerators j := by decide +kernel
theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N9.kernel
    N9.normalGenerators N9.state.generated selected9 words9 words9_checked).trans (by decide)

private def selected10 : Fin 1 → Fin 3 := ![2]
private def words10 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨1⟩,0)]]
private theorem words10_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N10.normalGenerators ∘ selected10) (words10 j) =
      N10.normalGenerators j := by decide +kernel
theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N10.kernel
    N10.normalGenerators N10.state.generated selected10 words10 words10_checked).trans (by decide)

private def selected11 : Fin 1 → Fin 3 := ![2]
private def words11 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨10⟩,0)],
  [(⟨0⟩,0),(⟨8⟩,0)],
  [(⟨10⟩,0)]]
private theorem words11_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N11.normalGenerators ∘ selected11) (words11 j) =
      N11.normalGenerators j := by decide +kernel
theorem normal_bound_11 : MarkedC4.normalGen N11.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N11.kernel
    N11.normalGenerators N11.state.generated selected11 words11 words11_checked).trans (by decide)

private def selected12 : Fin 2 → Fin 4 := ![1,3]
private def words12 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨3⟩,1)],
  [(⟨1⟩,1)]]
private theorem words12_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N12.normalGenerators ∘ selected12) (words12 j) =
      N12.normalGenerators j := by decide +kernel
theorem normal_bound_12 : MarkedC4.normalGen N12.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N12.kernel
    N12.normalGenerators N12.state.generated selected12 words12 words12_checked).trans (by decide)

private def selected13 : Fin 1 → Fin 4 := ![3]
private def words13 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨1⟩,0),(⟨24⟩,0),(⟨25⟩,0)],
  [(⟨1⟩,0),(⟨25⟩,0)],
  [(⟨1⟩,0),(⟨24⟩,0)],
  [(⟨0⟩,0)]]
private theorem words13_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N13.normalGenerators ∘ selected13) (words13 j) =
      N13.normalGenerators j := by decide +kernel
theorem normal_bound_13 : MarkedC4.normalGen N13.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N13.kernel
    N13.normalGenerators N13.state.generated selected13 words13 words13_checked).trans (by decide)

private def selected14 : Fin 1 → Fin 4 := ![3]
private def words14 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨26⟩,0)],
  [(⟨0⟩,0),(⟨27⟩,0)],
  [(⟨3⟩,0)]]
private theorem words14_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N14.normalGenerators ∘ selected14) (words14 j) =
      N14.normalGenerators j := by decide +kernel
theorem normal_bound_14 : MarkedC4.normalGen N14.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N14.kernel
    N14.normalGenerators N14.state.generated selected14 words14 words14_checked).trans (by decide)

private def selected15 : Fin 2 → Fin 4 := ![2,3]
private def words15 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,1),(⟨3⟩,1)],
  [(⟨0⟩,0)],
  [(⟨0⟩,1)]]
private theorem words15_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N15.normalGenerators ∘ selected15) (words15 j) =
      N15.normalGenerators j := by decide +kernel
theorem normal_bound_15 : MarkedC4.normalGen N15.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N15.kernel
    N15.normalGenerators N15.state.generated selected15 words15 words15_checked).trans (by decide)

private def selected16 : Fin 2 → Fin 4 := ![1,3]
private def words16 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)],
  [(⟨0⟩,1),(⟨3⟩,1)],
  [(⟨1⟩,1)]]
private theorem words16_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N16.normalGenerators ∘ selected16) (words16 j) =
      N16.normalGenerators j := by decide +kernel
theorem normal_bound_16 : MarkedC4.normalGen N16.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N16.kernel
    N16.normalGenerators N16.state.generated selected16 words16 words16_checked).trans (by decide)

private def selected17 : Fin 1 → Fin 4 := ![3]
private def words17 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨7⟩,0)],
  [(⟨0⟩,0),(⟨5⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)]]
private theorem words17_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N17.normalGenerators ∘ selected17) (words17 j) =
      N17.normalGenerators j := by decide +kernel
theorem normal_bound_17 : MarkedC4.normalGen N17.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N17.kernel
    N17.normalGenerators N17.state.generated selected17 words17 words17_checked).trans (by decide)

private def selected18 : Fin 1 → Fin 4 := ![3]
private def words18 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨7⟩,0)],
  [(⟨0⟩,0),(⟨4⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨5⟩,0)]]
private theorem words18_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N18.normalGenerators ∘ selected18) (words18 j) =
      N18.normalGenerators j := by decide +kernel
theorem normal_bound_18 : MarkedC4.normalGen N18.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N18.kernel
    N18.normalGenerators N18.state.generated selected18 words18 words18_checked).trans (by decide)

private def selected19 : Fin 2 → Fin 5 := ![3,4]
private def words19 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨1⟩,1),(⟨25⟩,1)],
  [(⟨1⟩,1),(⟨24⟩,1)],
  [(⟨1⟩,0)],
  [(⟨0⟩,1)]]
private theorem words19_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N19.normalGenerators ∘ selected19) (words19 j) =
      N19.normalGenerators j := by decide +kernel
theorem normal_bound_19 : MarkedC4.normalGen N19.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N19.kernel
    N19.normalGenerators N19.state.generated selected19 words19 words19_checked).trans (by decide)

private def selected20 : Fin 2 → Fin 5 := ![3,4]
private def words20 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,1),(⟨3⟩,1)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨2⟩,0),(⟨2⟩,1)],
  [(⟨1⟩,0)],
  [(⟨0⟩,1)]]
private theorem words20_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N20.normalGenerators ∘ selected20) (words20 j) =
      N20.normalGenerators j := by decide +kernel
theorem normal_bound_20 : MarkedC4.normalGen N20.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N20.kernel
    N20.normalGenerators N20.state.generated selected20 words20 words20_checked).trans (by decide)

private def selected21 : Fin 2 → Fin 5 := ![3,4]
private def words21 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,1),(⟨5⟩,1)],
  [(⟨0⟩,1),(⟨1⟩,1)],
  [(⟨1⟩,0)],
  [(⟨0⟩,1)]]
private theorem words21_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N21.normalGenerators ∘ selected21) (words21 j) =
      N21.normalGenerators j := by decide +kernel
theorem normal_bound_21 : MarkedC4.normalGen N21.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N21.kernel
    N21.normalGenerators N21.state.generated selected21 words21 words21_checked).trans (by decide)

private def selected22 : Fin 2 → Fin 5 := ![3,4]
private def words22 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,1),(⟨1⟩,1)],
  [(⟨0⟩,1),(⟨3⟩,1)],
  [(⟨1⟩,0),(⟨24⟩,0)],
  [(⟨0⟩,0)],
  [(⟨0⟩,1)]]
private theorem words22_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N22.normalGenerators ∘ selected22) (words22 j) =
      N22.normalGenerators j := by decide +kernel
theorem normal_bound_22 : MarkedC4.normalGen N22.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N22.kernel
    N22.normalGenerators N22.state.generated selected22 words22 words22_checked).trans (by decide)

private def selected23 : Fin 2 → Fin 5 := ![3,4]
private def words23 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,1),(⟨0⟩,1)],
  [(⟨1⟩,0),(⟨25⟩,0)],
  [(⟨0⟩,1),(⟨3⟩,1)],
  [(⟨0⟩,0)],
  [(⟨1⟩,1)]]
private theorem words23_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N23.normalGenerators ∘ selected23) (words23 j) =
      N23.normalGenerators j := by decide +kernel
theorem normal_bound_23 : MarkedC4.normalGen N23.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N23.kernel
    N23.normalGenerators N23.state.generated selected23 words23 words23_checked).trans (by decide)

private def selected24 : Fin 2 → Fin 5 := ![3,4]
private def words24 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨26⟩,0)],
  [(⟨0⟩,0),(⟨27⟩,0)],
  [(⟨3⟩,0)],
  [(⟨0⟩,1)]]
private theorem words24_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N24.normalGenerators ∘ selected24) (words24 j) =
      N24.normalGenerators j := by decide +kernel
theorem normal_bound_24 : MarkedC4.normalGen N24.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N24.kernel
    N24.normalGenerators N24.state.generated selected24 words24 words24_checked).trans (by decide)

private def selected25 : Fin 2 → Fin 5 := ![3,4]
private def words25 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨26⟩,0)],
  [(⟨0⟩,0),(⟨27⟩,0)],
  [(⟨3⟩,0)],
  [(⟨1⟩,1)]]
private theorem words25_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N25.normalGenerators ∘ selected25) (words25 j) =
      N25.normalGenerators j := by decide +kernel
theorem normal_bound_25 : MarkedC4.normalGen N25.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N25.kernel
    N25.normalGenerators N25.state.generated selected25 words25 words25_checked).trans (by decide)

theorem normal_bound_26 (hproper : N26.kernel ≠ ⊤) : MarkedC4.normalGen N26.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N26.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11
  · exact normal_bound_12
  · exact normal_bound_13
  · exact normal_bound_14
  · exact normal_bound_15
  · exact normal_bound_16
  · exact normal_bound_17
  · exact normal_bound_18
  · exact normal_bound_19
  · exact normal_bound_20
  · exact normal_bound_21
  · exact normal_bound_22
  · exact normal_bound_23
  · exact normal_bound_24
  · exact normal_bound_25
  · exact normal_bound_26 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T29

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T30
open BinaryNormal8T30
local instance : Group Source := BinaryMenuCayley8T30.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

private def selected3 : Fin 1 → Fin 3 := ![2]
private def words3 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨2⟩,0)]]
private theorem words3_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N3.normalGenerators ∘ selected3) (words3 j) =
      N3.normalGenerators j := by decide +kernel
theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N3.kernel
    N3.normalGenerators N3.state.generated selected3 words3 words3_checked).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

private def selected5 : Fin 1 → Fin 3 := ![2]
private def words5 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨9⟩,0)],
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨10⟩,0)]]
private theorem words5_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N5.normalGenerators ∘ selected5) (words5 j) =
      N5.normalGenerators j := by decide +kernel
theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N5.kernel
    N5.normalGenerators N5.state.generated selected5 words5 words5_checked).trans (by decide)

theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N6.kernel
    N6.normalGenerators N6.state.generated).trans (by decide)

private def selected7 : Fin 1 → Fin 3 := ![0]
private def words7 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨18⟩,0)],
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨2⟩,0)]]
private theorem words7_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N7.normalGenerators ∘ selected7) (words7 j) =
      N7.normalGenerators j := by decide +kernel
theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N7.kernel
    N7.normalGenerators N7.state.generated selected7 words7 words7_checked).trans (by decide)

private def selected8 : Fin 2 → Fin 4 := ![0,1]
private def words8 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨9⟩,0)],
  [(⟨18⟩,1)],
  [(⟨0⟩,0),(⟨9⟩,0)],
  [(⟨2⟩,1)]]
private theorem words8_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N8.normalGenerators ∘ selected8) (words8 j) =
      N8.normalGenerators j := by decide +kernel
theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N8.kernel
    N8.normalGenerators N8.state.generated selected8 words8 words8_checked).trans (by decide)

private def selected9 : Fin 1 → Fin 4 := ![1]
private def words9 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨9⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0),(⟨0⟩,0),(⟨8⟩,0)]]
private theorem words9_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N9.normalGenerators ∘ selected9) (words9 j) =
      N9.normalGenerators j := by decide +kernel
theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N9.kernel
    N9.normalGenerators N9.state.generated selected9 words9 words9_checked).trans (by decide)

theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N10.kernel
    N10.normalGenerators N10.state.generated).trans (by decide)

private def selected11 : Fin 2 → Fin 5 := ![0,2]
private def words11 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨18⟩,0)],
  [(⟨10⟩,0)],
  [(⟨25⟩,1)],
  [(⟨2⟩,0)],
  [(⟨0⟩,1)]]
private theorem words11_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N11.normalGenerators ∘ selected11) (words11 j) =
      N11.normalGenerators j := by decide +kernel
theorem normal_bound_11 : MarkedC4.normalGen N11.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N11.kernel
    N11.normalGenerators N11.state.generated selected11 words11 words11_checked).trans (by decide)

theorem normal_bound_12 (hproper : N12.kernel ≠ ⊤) : MarkedC4.normalGen N12.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N12.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11
  · exact normal_bound_12 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T30

end

end

section

/-! One selected source: actual proper ambient normal generation from checked words. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 100000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T31
open RDTBinaryNormal8T31
local instance : Group Source := BinaryMenuCayley8T31.group

theorem normal_bound_0 : MarkedC4.normalGen N0.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N0.kernel
    N0.normalGenerators N0.state.generated).trans (by decide)

theorem normal_bound_1 : MarkedC4.normalGen N1.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N1.kernel
    N1.normalGenerators N1.state.generated).trans (by decide)

theorem normal_bound_2 : MarkedC4.normalGen N2.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N2.kernel
    N2.normalGenerators N2.state.generated).trans (by decide)

theorem normal_bound_3 : MarkedC4.normalGen N3.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N3.kernel
    N3.normalGenerators N3.state.generated).trans (by decide)

theorem normal_bound_4 : MarkedC4.normalGen N4.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_closure_tuple N4.kernel
    N4.normalGenerators N4.state.generated).trans (by decide)

private def selected5 : Fin 1 → Fin 3 := ![2]
private def words5 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨5⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)]]
private theorem words5_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N5.normalGenerators ∘ selected5) (words5 j) =
      N5.normalGenerators j := by decide +kernel
theorem normal_bound_5 : MarkedC4.normalGen N5.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N5.kernel
    N5.normalGenerators N5.state.generated selected5 words5 words5_checked).trans (by decide)

private def selected6 : Fin 1 → Fin 3 := ![2]
private def words6 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨4⟩,0)],
  [(⟨5⟩,0)]]
private theorem words6_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N6.normalGenerators ∘ selected6) (words6 j) =
      N6.normalGenerators j := by decide +kernel
theorem normal_bound_6 : MarkedC4.normalGen N6.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N6.kernel
    N6.normalGenerators N6.state.generated selected6 words6 words6_checked).trans (by decide)

private def selected7 : Fin 2 → Fin 3 := ![1,2]
private def words7 : Fin 3 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨16⟩,0)],
  [(⟨16⟩,0)],
  [(⟨8⟩,1)]]
private theorem words7_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N7.normalGenerators ∘ selected7) (words7 j) =
      N7.normalGenerators j := by decide +kernel
theorem normal_bound_7 : MarkedC4.normalGen N7.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N7.kernel
    N7.normalGenerators N7.state.generated selected7 words7 words7_checked).trans (by decide)

private def selected8 : Fin 1 → Fin 3 := ![2]
private def words8 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)]]
private theorem words8_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N8.normalGenerators ∘ selected8) (words8 j) =
      N8.normalGenerators j := by decide +kernel
theorem normal_bound_8 : MarkedC4.normalGen N8.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N8.kernel
    N8.normalGenerators N8.state.generated selected8 words8 words8_checked).trans (by decide)

private def selected9 : Fin 1 → Fin 3 := ![2]
private def words9 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨3⟩,0)]]
private theorem words9_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N9.normalGenerators ∘ selected9) (words9 j) =
      N9.normalGenerators j := by decide +kernel
theorem normal_bound_9 : MarkedC4.normalGen N9.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N9.kernel
    N9.normalGenerators N9.state.generated selected9 words9 words9_checked).trans (by decide)

private def selected10 : Fin 1 → Fin 3 := ![2]
private def words10 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)]]
private theorem words10_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N10.normalGenerators ∘ selected10) (words10 j) =
      N10.normalGenerators j := by decide +kernel
theorem normal_bound_10 : MarkedC4.normalGen N10.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N10.kernel
    N10.normalGenerators N10.state.generated selected10 words10 words10_checked).trans (by decide)

private def selected11 : Fin 1 → Fin 3 := ![2]
private def words11 : Fin 3 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨3⟩,0)]]
private theorem words11_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N11.normalGenerators ∘ selected11) (words11 j) =
      N11.normalGenerators j := by decide +kernel
theorem normal_bound_11 : MarkedC4.normalGen N11.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N11.kernel
    N11.normalGenerators N11.state.generated selected11 words11 words11_checked).trans (by decide)

private def selected12 : Fin 2 → Fin 4 := ![2,3]
private def words12 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨5⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)],
  [(⟨5⟩,1)]]
private theorem words12_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N12.normalGenerators ∘ selected12) (words12 j) =
      N12.normalGenerators j := by decide +kernel
theorem normal_bound_12 : MarkedC4.normalGen N12.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N12.kernel
    N12.normalGenerators N12.state.generated selected12 words12 words12_checked).trans (by decide)

private def selected13 : Fin 2 → Fin 4 := ![1,3]
private def words13 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨16⟩,0)],
  [(⟨16⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨1⟩,1)],
  [(⟨0⟩,1)]]
private theorem words13_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N13.normalGenerators ∘ selected13) (words13 j) =
      N13.normalGenerators j := by decide +kernel
theorem normal_bound_13 : MarkedC4.normalGen N13.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N13.kernel
    N13.normalGenerators N13.state.generated selected13 words13 words13_checked).trans (by decide)

private def selected14 : Fin 1 → Fin 4 := ![3]
private def words14 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨10⟩,0)],
  [(⟨0⟩,0),(⟨11⟩,0)],
  [(⟨1⟩,0)]]
private theorem words14_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N14.normalGenerators ∘ selected14) (words14 j) =
      N14.normalGenerators j := by decide +kernel
theorem normal_bound_14 : MarkedC4.normalGen N14.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N14.kernel
    N14.normalGenerators N14.state.generated selected14 words14 words14_checked).trans (by decide)

private def selected15 : Fin 2 → Fin 4 := ![1,3]
private def words15 : Fin 4 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨16⟩,0)],
  [(⟨16⟩,0)],
  [(⟨0⟩,1),(⟨1⟩,1)],
  [(⟨0⟩,1)]]
private theorem words15_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N15.normalGenerators ∘ selected15) (words15 j) =
      N15.normalGenerators j := by decide +kernel
theorem normal_bound_15 : MarkedC4.normalGen N15.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N15.kernel
    N15.normalGenerators N15.state.generated selected15 words15 words15_checked).trans (by decide)

private def selected16 : Fin 1 → Fin 4 := ![3]
private def words16 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨10⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨9⟩,0)]]
private theorem words16_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N16.normalGenerators ∘ selected16) (words16 j) =
      N16.normalGenerators j := by decide +kernel
theorem normal_bound_16 : MarkedC4.normalGen N16.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N16.kernel
    N16.normalGenerators N16.state.generated selected16 words16 words16_checked).trans (by decide)

private def selected17 : Fin 1 → Fin 4 := ![3]
private def words17 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨4⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨20⟩,0)],
  [(⟨17⟩,0)]]
private theorem words17_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N17.normalGenerators ∘ selected17) (words17 j) =
      N17.normalGenerators j := by decide +kernel
theorem normal_bound_17 : MarkedC4.normalGen N17.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N17.kernel
    N17.normalGenerators N17.state.generated selected17 words17 words17_checked).trans (by decide)

private def selected18 : Fin 1 → Fin 4 := ![3]
private def words18 : Fin 4 → List (Source × Fin 1) := ![
  [(⟨0⟩,0),(⟨8⟩,0),(⟨16⟩,0),(⟨24⟩,0)],
  [(⟨0⟩,0),(⟨8⟩,0)],
  [(⟨0⟩,0),(⟨16⟩,0)],
  [(⟨24⟩,0)]]
private theorem words18_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N18.normalGenerators ∘ selected18) (words18 j) =
      N18.normalGenerators j := by decide +kernel
theorem normal_bound_18 : MarkedC4.normalGen N18.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N18.kernel
    N18.normalGenerators N18.state.generated selected18 words18 words18_checked).trans (by decide)

private def selected19 : Fin 2 → Fin 5 := ![2,4]
private def words19 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨5⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)],
  [(⟨0⟩,1),(⟨1⟩,0),(⟨2⟩,1)],
  [(⟨0⟩,1)]]
private theorem words19_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N19.normalGenerators ∘ selected19) (words19 j) =
      N19.normalGenerators j := by decide +kernel
theorem normal_bound_19 : MarkedC4.normalGen N19.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N19.kernel
    N19.normalGenerators N19.state.generated selected19 words19 words19_checked).trans (by decide)

private def selected20 : Fin 2 → Fin 5 := ![2,4]
private def words20 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨5⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨8⟩,1)],
  [(⟨1⟩,1)]]
private theorem words20_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N20.normalGenerators ∘ selected20) (words20 j) =
      N20.normalGenerators j := by decide +kernel
theorem normal_bound_20 : MarkedC4.normalGen N20.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N20.kernel
    N20.normalGenerators N20.state.generated selected20 words20 words20_checked).trans (by decide)

private def selected21 : Fin 2 → Fin 5 := ![2,4]
private def words21 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨5⟩,0)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)],
  [(⟨0⟩,0),(⟨0⟩,1),(⟨17⟩,1)],
  [(⟨17⟩,1)]]
private theorem words21_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N21.normalGenerators ∘ selected21) (words21 j) =
      N21.normalGenerators j := by decide +kernel
theorem normal_bound_21 : MarkedC4.normalGen N21.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N21.kernel
    N21.normalGenerators N21.state.generated selected21 words21 words21_checked).trans (by decide)

private def selected22 : Fin 2 → Fin 5 := ![3,4]
private def words22 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,1),(⟨10⟩,1)],
  [(⟨0⟩,1),(⟨11⟩,1)],
  [(⟨0⟩,0)],
  [(⟨1⟩,1)]]
private theorem words22_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N22.normalGenerators ∘ selected22) (words22 j) =
      N22.normalGenerators j := by decide +kernel
theorem normal_bound_22 : MarkedC4.normalGen N22.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N22.kernel
    N22.normalGenerators N22.state.generated selected22 words22 words22_checked).trans (by decide)

private def selected23 : Fin 2 → Fin 5 := ![3,4]
private def words23 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,1),(⟨10⟩,1)],
  [(⟨0⟩,1),(⟨0⟩,1)],
  [(⟨0⟩,0)],
  [(⟨9⟩,1)]]
private theorem words23_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N23.normalGenerators ∘ selected23) (words23 j) =
      N23.normalGenerators j := by decide +kernel
theorem normal_bound_23 : MarkedC4.normalGen N23.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N23.kernel
    N23.normalGenerators N23.state.generated selected23 words23 words23_checked).trans (by decide)

private def selected24 : Fin 2 → Fin 5 := ![3,4]
private def words24 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨2⟩,0)],
  [(⟨0⟩,0),(⟨10⟩,0)],
  [(⟨0⟩,0),(⟨11⟩,0)],
  [(⟨1⟩,0)],
  [(⟨0⟩,1)]]
private theorem words24_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N24.normalGenerators ∘ selected24) (words24 j) =
      N24.normalGenerators j := by decide +kernel
theorem normal_bound_24 : MarkedC4.normalGen N24.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N24.kernel
    N24.normalGenerators N24.state.generated selected24 words24 words24_checked).trans (by decide)

private def selected25 : Fin 2 → Fin 5 := ![3,4]
private def words25 : Fin 5 → List (Source × Fin 2) := ![
  [(⟨0⟩,0),(⟨3⟩,0)],
  [(⟨0⟩,1),(⟨10⟩,1)],
  [(⟨0⟩,0),(⟨1⟩,0)],
  [(⟨0⟩,0)],
  [(⟨9⟩,1)]]
private theorem words25_checked : ∀ j,
    RDTDegreeEightNormalWords.eval (N25.normalGenerators ∘ selected25) (words25 j) =
      N25.normalGenerators j := by decide +kernel
theorem normal_bound_25 : MarkedC4.normalGen N25.kernel ≤ 2 :=
  (RDTDegreeEightNormalWords.normalGen_le_of_words N25.kernel
    N25.normalGenerators N25.state.generated selected25 words25 words25_checked).trans (by decide)

theorem normal_bound_26 (hproper : N26.kernel ≠ ⊤) : MarkedC4.normalGen N26.kernel ≤ 2 := by
  exact False.elim (hproper (Subgroup.eq_top_of_card_eq _ (N26.kernel_card.trans source_card.symm)))

theorem all_normal_bound (N : Subgroup Source) [N.Normal] :
    (hproper : N ≠ ⊤) → MarkedC4.normalGen N ≤ 2 := by
  intro hproper
  obtain ⟨i,rfl⟩ := complete N
  fin_cases i
  · exact normal_bound_0
  · exact normal_bound_1
  · exact normal_bound_2
  · exact normal_bound_3
  · exact normal_bound_4
  · exact normal_bound_5
  · exact normal_bound_6
  · exact normal_bound_7
  · exact normal_bound_8
  · exact normal_bound_9
  · exact normal_bound_10
  · exact normal_bound_11
  · exact normal_bound_12
  · exact normal_bound_13
  · exact normal_bound_14
  · exact normal_bound_15
  · exact normal_bound_16
  · exact normal_bound_17
  · exact normal_bound_18
  · exact normal_bound_19
  · exact normal_bound_20
  · exact normal_bound_21
  · exact normal_bound_22
  · exact normal_bound_23
  · exact normal_bound_24
  · exact normal_bound_25
  · exact normal_bound_26 hproper

end SymmetricSubgroupAsymptotics.RDTDegreeEightProperNormalWords8T31

end

end
