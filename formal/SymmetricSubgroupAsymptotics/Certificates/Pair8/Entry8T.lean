module

public import SymmetricSubgroupAsymptotics.Binary.BinaryNormalFiniteEntry8
public import SymmetricSubgroupAsymptotics.Certificates.Pair8.Installed8T
public import SymmetricSubgroupAsymptotics.Certificates.Character8.Characters8T
section

@[expose] public section

/-! All original normal states of 8T1 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T1
local instance : Group BinaryNormal8T1.Source := BinaryMenuCayley8T1.group
abbrev Original := BinaryPairInstalled8T1.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T1.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T1.frame
      generatorCount := 1
      generators := BinaryPairInstalled8T1.generators
      generators_full := BinaryPairInstalled8T1.generators_full
      localCertificate := BinaryPairInstalled8T1.physicalCertificates j
      physical_width := BinaryPairInstalled8T1.physical_width j }⟩
  · fin_cases i
    · exact False.elim ((by decide +kernel : ¬(0 : Fin 4)∈BinaryPairInstalled8T1.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 4)∈BinaryPairInstalled8T1.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 4)∈BinaryPairInstalled8T1.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 4)∈BinaryPairInstalled8T1.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T1

end
end

end

section

@[expose] public section

/-! All original normal states of 8T2 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T2
local instance : Group BinaryNormal8T2.Source := BinaryMenuCayley8T2.group
abbrev Original := BinaryPairInstalled8T2.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T2.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T2.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T2.generators
      generators_full := BinaryPairInstalled8T2.generators_full
      localCertificate := BinaryPairInstalled8T2.physicalCertificates j
      physical_width := BinaryPairInstalled8T2.physical_width j }⟩
  · fin_cases i
    · exact False.elim ((by decide +kernel : ¬(0 : Fin 8)∈BinaryPairInstalled8T2.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 8)∈BinaryPairInstalled8T2.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 8)∈BinaryPairInstalled8T2.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 8)∈BinaryPairInstalled8T2.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 8)∈BinaryPairInstalled8T2.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 8)∈BinaryPairInstalled8T2.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 8)∈BinaryPairInstalled8T2.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 8)∈BinaryPairInstalled8T2.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T2

end
end

end

section

@[expose] public section

/-! All original normal states of 8T3 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T3
local instance : Group BinaryNormal8T3.Source := BinaryMenuCayley8T3.group
abbrev Original := BinaryPairInstalled8T3.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T3.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T3.frame
      generatorCount := 3
      generators := BinaryPairInstalled8T3.generators
      generators_full := BinaryPairInstalled8T3.generators_full
      localCertificate := BinaryPairInstalled8T3.physicalCertificates j
      physical_width := BinaryPairInstalled8T3.physical_width j }⟩
  · fin_cases i
    · exact False.elim ((by decide +kernel : ¬(0 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(12 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(13 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(14 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(15 : Fin 16)∈BinaryPairInstalled8T3.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T3

end
end

end

section

@[expose] public section

/-! All original normal states of 8T4 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T4
local instance : Group BinaryNormal8T4.Source := BinaryMenuCayley8T4.group
abbrev Original := BinaryPairInstalled8T4.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T4.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T4.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T4.generators
      generators_full := BinaryPairInstalled8T4.generators_full
      localCertificate := BinaryPairInstalled8T4.physicalCertificates j
      physical_width := BinaryPairInstalled8T4.physical_width j }⟩
  · fin_cases i
    · exact False.elim ((by decide +kernel : ¬(0 : Fin 6)∈BinaryPairInstalled8T4.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 6)∈BinaryPairInstalled8T4.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 6)∈BinaryPairInstalled8T4.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 6)∈BinaryPairInstalled8T4.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 6)∈BinaryPairInstalled8T4.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 6)∈BinaryPairInstalled8T4.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T4

end
end

end

section

@[expose] public section

/-! All original normal states of 8T5 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T5
local instance : Group BinaryNormal8T5.Source := BinaryMenuCayley8T5.group
abbrev Original := BinaryPairInstalled8T5.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T5.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T5.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T5.generators
      generators_full := BinaryPairInstalled8T5.generators_full
      localCertificate := BinaryPairInstalled8T5.physicalCertificates j
      physical_width := BinaryPairInstalled8T5.physical_width j }⟩
  · fin_cases i
    · exact False.elim ((by decide +kernel : ¬(0 : Fin 6)∈BinaryPairInstalled8T5.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 6)∈BinaryPairInstalled8T5.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 6)∈BinaryPairInstalled8T5.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 6)∈BinaryPairInstalled8T5.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 6)∈BinaryPairInstalled8T5.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 6)∈BinaryPairInstalled8T5.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T5

end
end

end

section

@[expose] public section

/-! All original normal states of 8T6 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T6
local instance : Group BinaryNormal8T6.Source := BinaryMenuCayley8T6.group
abbrev Original := BinaryPairInstalled8T6.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T6.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T6.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T6.generators
      generators_full := BinaryPairInstalled8T6.generators_full
      localCertificate := BinaryPairInstalled8T6.physicalCertificates j
      physical_width := BinaryPairInstalled8T6.physical_width j }⟩
  · fin_cases i
    · exact False.elim ((by decide +kernel : ¬(0 : Fin 7)∈BinaryPairInstalled8T6.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 7)∈BinaryPairInstalled8T6.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 7)∈BinaryPairInstalled8T6.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 7)∈BinaryPairInstalled8T6.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 7)∈BinaryPairInstalled8T6.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 7)∈BinaryPairInstalled8T6.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 7)∈BinaryPairInstalled8T6.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T6

end
end

end

section

@[expose] public section

/-! All original normal states of 8T7 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T7
local instance : Group BinaryNormal8T7.Source := BinaryMenuCayley8T7.group
abbrev Original := BinaryPairInstalled8T7.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T7.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T7.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T7.generators
      generators_full := BinaryPairInstalled8T7.generators_full
      localCertificate := BinaryPairInstalled8T7.physicalCertificates j
      physical_width := BinaryPairInstalled8T7.physical_width j }⟩
  · fin_cases i
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T7.N0.physicalCriterion⟩)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 9)∈BinaryPairInstalled8T7.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 9)∈BinaryPairInstalled8T7.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 9)∈BinaryPairInstalled8T7.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 9)∈BinaryPairInstalled8T7.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 9)∈BinaryPairInstalled8T7.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 9)∈BinaryPairInstalled8T7.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 9)∈BinaryPairInstalled8T7.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 9)∈BinaryPairInstalled8T7.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T7

end
end

end

section

@[expose] public section

/-! All original normal states of 8T8 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T8
local instance : Group BinaryNormal8T8.Source := BinaryMenuCayley8T8.group
abbrev Original := BinaryPairInstalled8T8.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T8.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T8.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T8.generators
      generators_full := BinaryPairInstalled8T8.generators_full
      localCertificate := BinaryPairInstalled8T8.physicalCertificates j
      physical_width := BinaryPairInstalled8T8.physical_width j }⟩
  · fin_cases i
    · exact False.elim ((by decide +kernel : ¬(0 : Fin 7)∈BinaryPairInstalled8T8.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 7)∈BinaryPairInstalled8T8.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 7)∈BinaryPairInstalled8T8.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 7)∈BinaryPairInstalled8T8.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 7)∈BinaryPairInstalled8T8.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 7)∈BinaryPairInstalled8T8.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 7)∈BinaryPairInstalled8T8.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T8

end
end

end

section

@[expose] public section

/-! All original normal states of 8T9 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T9
local instance : Group BinaryNormal8T9.Source := BinaryMenuCayley8T9.group
abbrev Original := BinaryPairInstalled8T9.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T9.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T9.frame
      generatorCount := 4
      generators := BinaryPairInstalled8T9.generators
      generators_full := BinaryPairInstalled8T9.generators_full
      localCertificate := BinaryPairInstalled8T9.physicalCertificates j
      physical_width := BinaryPairInstalled8T9.physical_width j }⟩
  · fin_cases i
    · exact False.elim ((by decide +kernel : ¬(0 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(12 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(13 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(14 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(15 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(16 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(17 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(18 : Fin 19)∈BinaryPairInstalled8T9.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T9

end
end

end

section

@[expose] public section

/-! All original normal states of 8T10 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T10
local instance : Group BinaryNormal8T10.Source := BinaryMenuCayley8T10.group
abbrev Original := BinaryPairInstalled8T10.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T10.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T10.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T10.generators
      generators_full := BinaryPairInstalled8T10.generators_full
      localCertificate := BinaryPairInstalled8T10.physicalCertificates j
      physical_width := BinaryPairInstalled8T10.physical_width j }⟩
  · fin_cases i
    · exact False.elim ((by decide +kernel : ¬(0 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 11)∈BinaryPairInstalled8T10.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T10

end
end

end

section

@[expose] public section

/-! All original normal states of 8T11 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T11
local instance : Group BinaryNormal8T11.Source := BinaryMenuCayley8T11.group
abbrev Original := BinaryPairInstalled8T11.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T11.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T11.frame
      generatorCount := 3
      generators := BinaryPairInstalled8T11.generators
      generators_full := BinaryPairInstalled8T11.generators_full
      localCertificate := BinaryPairInstalled8T11.physicalCertificates j
      physical_width := BinaryPairInstalled8T11.physical_width j }⟩
  · fin_cases i
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T11.N0.physicalCriterion⟩)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(12 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(13 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(14 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(15 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(16 : Fin 17)∈BinaryPairInstalled8T11.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T11

end
end

end

section

@[expose] public section

/-! All original normal states of 8T15 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T15
local instance : Group BinaryNormal8T15.Source := BinaryMenuCayley8T15.group
abbrev Original := BinaryPairInstalled8T15.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T15.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T15.frame
      generatorCount := 3
      generators := BinaryPairInstalled8T15.generators
      generators_full := BinaryPairInstalled8T15.generators_full
      localCertificate := BinaryPairInstalled8T15.physicalCertificates j
      physical_width := BinaryPairInstalled8T15.physical_width j }⟩
  · fin_cases i
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T15.N0.physicalCriterion⟩)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(12 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(13 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(14 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(15 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(16 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(17 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(18 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(19 : Fin 20)∈BinaryPairInstalled8T15.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T15

end
end

end

section

@[expose] public section

/-! All original normal states of 8T16 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T16
local instance : Group BinaryNormal8T16.Source := BinaryMenuCayley8T16.group
abbrev Original := BinaryPairInstalled8T16.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T16.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T16.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T16.generators
      generators_full := BinaryPairInstalled8T16.generators_full
      localCertificate := BinaryPairInstalled8T16.physicalCertificates j
      physical_width := BinaryPairInstalled8T16.physical_width j }⟩
  · fin_cases i
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T16.N0.physicalCriterion⟩)
    · cases he
      exact Or.inr (Or.inr ⟨0,BinaryNormalTransport8T16.source_eq,
        BinaryNormalTransport8T16.axis_eq⟩)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 12)∈BinaryPairInstalled8T16.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T16

end
end

end

section

@[expose] public section

/-! All original normal states of 8T17 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T17
local instance : Group BinaryNormal8T17.Source := BinaryMenuCayley8T17.group
abbrev Original := BinaryPairInstalled8T17.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T17.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T17.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T17.generators
      generators_full := BinaryPairInstalled8T17.generators_full
      localCertificate := BinaryPairInstalled8T17.physicalCertificates j
      physical_width := BinaryPairInstalled8T17.physical_width j }⟩
  · fin_cases i
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T17.N0.physicalCriterion⟩)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 12)∈BinaryPairInstalled8T17.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T17

end
end

end

section

@[expose] public section

/-! All original normal states of 8T19 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T19
local instance : Group BinaryNormal8T19.Source := BinaryMenuCayley8T19.group
abbrev Original := BinaryPairInstalled8T19.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T19.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T19.frame
      generatorCount := 4
      generators := BinaryPairInstalled8T19.generators
      generators_full := BinaryPairInstalled8T19.generators_full
      localCertificate := BinaryPairInstalled8T19.physicalCertificates j
      physical_width := BinaryPairInstalled8T19.physical_width j }⟩
  · fin_cases i
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T19.N0.physicalCriterion⟩)
    · exact False.elim ((by decide +kernel : ¬(1 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 12)∈BinaryPairInstalled8T19.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T19

end
end

end

section

@[expose] public section

/-! All original normal states of 8T20 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T20
local instance : Group BinaryNormal8T20.Source := BinaryMenuCayley8T20.group
abbrev Original := BinaryPairInstalled8T20.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T20.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T20.frame
      generatorCount := 2
      generators := BinaryPairInstalled8T20.generators
      generators_full := BinaryPairInstalled8T20.generators_full
      localCertificate := BinaryPairInstalled8T20.physicalCertificates j
      physical_width := BinaryPairInstalled8T20.physical_width j }⟩
  · fin_cases i
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T20.N0.physicalCriterion⟩)
    · cases he
      exact Or.inr (Or.inr ⟨1,BinaryNormalTransport8T20.source_eq,
        BinaryNormalTransport8T20.axis_eq⟩)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 12)∈BinaryPairInstalled8T20.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T20

end
end

end

section

@[expose] public section

/-! All original normal states of 8T21 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T21
local instance : Group BinaryNormal8T21.Source := BinaryMenuCayley8T21.group
abbrev Original := BinaryPairInstalled8T21.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T21.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T21.frame
      generatorCount := 3
      generators := BinaryPairInstalled8T21.generators
      generators_full := BinaryPairInstalled8T21.generators_full
      localCertificate := BinaryPairInstalled8T21.physicalCertificates j
      physical_width := BinaryPairInstalled8T21.physical_width j }⟩
  · fin_cases i
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T21.N0.physicalCriterion⟩)
    · cases he
      exact Or.inr (Or.inr ⟨2,BinaryNormalTransport8T21.source_eq,
        BinaryNormalTransport8T21.axis_eq⟩)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 12)∈BinaryPairInstalled8T21.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T21

end
end

end

section

@[expose] public section

/-! All original normal states of 8T30 enter their checked finite branch.
Character counting and the whole-family weighted sum remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T30
local instance : Group BinaryNormal8T30.Source := BinaryMenuCayley8T30.group
abbrev Original := BinaryPairInstalled8T30.Original

/-- No semantic acceptance or normal-enumeration premise is required. -/
theorem finiteEntryCoverage (N : Subgroup Original) [N.Normal] : BinaryFiniteEntry8 Original N := by
  rcases BinaryPairInstalled8T30.normal_coverage N with ⟨j,rfl⟩|⟨i,hi,he⟩
  · exact Or.inl ⟨{
      pairCount := 4
      frame := BinaryPairInstalled8T30.frame
      generatorCount := 3
      generators := BinaryPairInstalled8T30.generators
      generators_full := BinaryPairInstalled8T30.generators_full
      localCertificate := BinaryPairInstalled8T30.physicalCertificates j
      physical_width := BinaryPairInstalled8T30.physical_width j }⟩
  · fin_cases i
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T30.N0.physicalCriterion⟩)
    · cases he
      exact Or.inr (Or.inl ⟨BinaryNormalCharacters8T30.N1.physicalCriterion⟩)
    · exact False.elim ((by decide +kernel : ¬(2 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(3 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(4 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(5 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(6 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(7 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(8 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(9 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(10 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(11 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
    · exact False.elim ((by decide +kernel : ¬(12 : Fin 13)∈BinaryPairInstalled8T30.residualIndices) hi)
end SymmetricSubgroupAsymptotics.BinaryFiniteEntry8T30

end
end

end
