import SymmetricSubgroupAsymptotics.Binary.BinaryMenuCayleyT
import SymmetricSubgroupAsymptotics.Binary.FinitePointWordCertificate
import SymmetricSubgroupAsymptotics.Binary.BinarySylowCoverage
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
section

/-! The first literal8T1 generator is the displayed8-cycle. Its first
eight powers give a small original-point transitivity certificate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed1Transitivity

private def g : FiniteGeneratorWord (Fin 1) := .generator 0

def certificate : FinitePointWordCertificate BinaryMenuCayley8T1.generators where
  basePoint := 0
  words := ![.one, g, .mul g g, .mul g (.mul g g),
    .mul (.mul g g) (.mul g g), .mul g (.mul (.mul g g) (.mul g g)),
    .mul (.mul g g) (.mul (.mul g g) (.mul g g)),
    .mul g (.mul (.mul g g) (.mul (.mul g g) (.mul g g)))]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T1.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed1Transitivity
end

end

section

/-! Eight explicit original-point words for literal8T2. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed2Transitivity

private def h : FiniteGeneratorWord (Fin 2) := .generator 0
private def b : FiniteGeneratorWord (Fin 2) := .generator 1
private def h2 : FiniteGeneratorWord (Fin 2) := .mul h h
private def h3 : FiniteGeneratorWord (Fin 2) := .mul h h2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T2.generators where
  basePoint := 0
  words := ![.one, h, h2, .mul h3 b, b, .mul h b, .mul h2 b, h3]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T2.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed2Transitivity
end

end

section

/-! Eight explicit original-point words for literal8T3. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed3Transitivity

private def a : FiniteGeneratorWord (Fin 3) := .generator 0
private def b : FiniteGeneratorWord (Fin 3) := .generator 1
private def c : FiniteGeneratorWord (Fin 3) := .generator 2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T3.generators where
  basePoint := 0
  words := ![.one, .mul a b, b, .mul a c, c, .mul a (.mul b c), .mul b c, a]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T3.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed3Transitivity
end

end

section

/-! Eight explicit original-point words for literal8T4. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed4Transitivity

private def h : FiniteGeneratorWord (Fin 2) := .generator 0
private def b : FiniteGeneratorWord (Fin 2) := .generator 1
private def h2 : FiniteGeneratorWord (Fin 2) := .mul h h
private def h3 : FiniteGeneratorWord (Fin 2) := .mul h h2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T4.generators where
  basePoint := 0
  words := ![.one, h, h2, .mul h2 b, .mul h3 b, b, .mul h b, h3]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T4.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed4Transitivity
end

end

section

/-! Eight explicit original-point words for literal8T5. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed5Transitivity

private def h : FiniteGeneratorWord (Fin 2) := .generator 0
private def b : FiniteGeneratorWord (Fin 2) := .generator 1
private def h2 : FiniteGeneratorWord (Fin 2) := .mul h h
private def h3 : FiniteGeneratorWord (Fin 2) := .mul h h2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T5.generators where
  basePoint := 0
  words := ![.one, h, h2, .mul h b, .mul h2 b, .mul h3 b, b, h3]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed5Transitivity
end

end

section

/-! The first literal8T6 generator is the displayed8-cycle. Its first
eight powers give a small original-point transitivity certificate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed6Transitivity

private def g : FiniteGeneratorWord (Fin 2) := .generator 0

def certificate : FinitePointWordCertificate BinaryMenuCayley8T6.generators where
  basePoint := 0
  words := ![.one, g, .mul g g, .mul g (.mul g g),
    .mul (.mul g g) (.mul g g), .mul g (.mul (.mul g g) (.mul g g)),
    .mul (.mul g g) (.mul (.mul g g) (.mul g g)),
    .mul g (.mul (.mul g g) (.mul (.mul g g) (.mul g g)))]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T6.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed6Transitivity
end

end

section

/-! The first literal8T7 generator is the displayed8-cycle. Its first
eight powers give a small original-point transitivity certificate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed7Transitivity

private def g : FiniteGeneratorWord (Fin 2) := .generator 0

def certificate : FinitePointWordCertificate BinaryMenuCayley8T7.generators where
  basePoint := 0
  words := ![.one, g, .mul g g, .mul g (.mul g g),
    .mul (.mul g g) (.mul g g), .mul g (.mul (.mul g g) (.mul g g)),
    .mul (.mul g g) (.mul (.mul g g) (.mul g g)),
    .mul g (.mul (.mul g g) (.mul (.mul g g) (.mul g g)))]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T7.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed7Transitivity
end

end

section

/-! The first literal8T8 generator is the displayed8-cycle. Its first
eight powers give a small original-point transitivity certificate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed8Transitivity

private def g : FiniteGeneratorWord (Fin 2) := .generator 0

def certificate : FinitePointWordCertificate BinaryMenuCayley8T8.generators where
  basePoint := 0
  words := ![.one, g, .mul g g, .mul g (.mul g g),
    .mul (.mul g g) (.mul g g), .mul g (.mul (.mul g g) (.mul g g)),
    .mul (.mul g g) (.mul (.mul g g) (.mul g g)),
    .mul g (.mul (.mul g g) (.mul (.mul g g) (.mul g g)))]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T8.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed8Transitivity
end

end

section

/-! Eight explicit original-point words for literal8T9. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed9Transitivity

private def a : FiniteGeneratorWord (Fin 4) := .generator 0
private def b : FiniteGeneratorWord (Fin 4) := .generator 1
private def c : FiniteGeneratorWord (Fin 4) := .generator 2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T9.generators where
  basePoint := 0
  words := ![.one, .mul a b, b, .mul a c, c, .mul a (.mul b c), .mul b c, a]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed9Transitivity
end

end

section

/-! Eight explicit original-point words for literal8T10. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed10Transitivity

private def a : FiniteGeneratorWord (Fin 2) := .generator 0
private def h : FiniteGeneratorWord (Fin 2) := .generator 1
private def h2 : FiniteGeneratorWord (Fin 2) := .mul h h
private def h3 : FiniteGeneratorWord (Fin 2) := .mul h h2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T10.generators where
  basePoint := 0
  words := ![.one, h, h2, .mul h3 a, a, .mul h a, .mul h2 a, h3]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed10Transitivity
end

end

section

/-! Eight explicit original-point words for literal8T11. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed11Transitivity

private def h : FiniteGeneratorWord (Fin 3) := .generator 1
private def k : FiniteGeneratorWord (Fin 3) := .generator 2
private def h2 : FiniteGeneratorWord (Fin 3) := .mul h h
private def h3 : FiniteGeneratorWord (Fin 3) := .mul h h2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T11.generators where
  basePoint := 0
  words := ![.one, .mul h3 k, h, k, h2, .mul h k, h3, .mul h2 k]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed11Transitivity
end

end

section

/-! The first literal8T15 generator is the displayed8-cycle. Its first
eight powers give a small original-point transitivity certificate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed15Transitivity

private def g : FiniteGeneratorWord (Fin 3) := .generator 0

def certificate : FinitePointWordCertificate BinaryMenuCayley8T15.generators where
  basePoint := 0
  words := ![.one, g, .mul g g, .mul g (.mul g g),
    .mul (.mul g g) (.mul g g), .mul g (.mul (.mul g g) (.mul g g)),
    .mul (.mul g g) (.mul (.mul g g) (.mul g g)),
    .mul g (.mul (.mul g g) (.mul (.mul g g) (.mul g g)))]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T15.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed15Transitivity
end

end

section

/-! The second literal8T16 generator is the displayed8-cycle. Its first
eight powers give a small original-point transitivity certificate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed16Transitivity

private def g : FiniteGeneratorWord (Fin 2) := .generator 1

def certificate : FinitePointWordCertificate BinaryMenuCayley8T16.generators where
  basePoint := 0
  words := ![.one, g, .mul g g, .mul g (.mul g g),
    .mul (.mul g g) (.mul g g), .mul g (.mul (.mul g g) (.mul g g)),
    .mul (.mul g g) (.mul (.mul g g) (.mul g g)),
    .mul g (.mul (.mul g g) (.mul (.mul g g) (.mul g g)))]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T16.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed16Transitivity
end

end

section

/-! Eight original point-orbit words establish transitivity for literal8T17.
No group-order or abstract action classification is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed17Transitivity

private def g : FiniteGeneratorWord (Fin 2) := .generator 0
private def h : FiniteGeneratorWord (Fin 2) := .generator 1

def certificate : FinitePointWordCertificate BinaryMenuCayley8T17.generators where
  basePoint := 0
  words := ![.one, g, .mul g g, .mul h (.mul g (.mul g g)),
    h, .mul h g, .mul h (.mul g g), .mul g (.mul g g)]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T17.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed17Transitivity
end

end

section

/-! Eight short orbit words in the original five-generator alphabet certify
transitivity of literal8T18 on its actual points. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed18Transitivity
private def g : FiniteGeneratorWord (Fin 5) := .generator 0
private def h : FiniteGeneratorWord (Fin 5) := .generator 1
private def k : FiniteGeneratorWord (Fin 5) := .generator 2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T18.generators where
  basePoint := 0
  words := ![.one, .mul g h, h, .mul g k, k, .mul g (.mul k h), .mul k h, g]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T18.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed18Transitivity
end

end

section

/-! Eight short orbit words in the original four-generator alphabet certify
transitivity of literal8T19 on its actual points. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed19Transitivity
private def g : FiniteGeneratorWord (Fin 4) := .generator 0
private def h : FiniteGeneratorWord (Fin 4) := .generator 1
private def k : FiniteGeneratorWord (Fin 4) := .generator 2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T19.generators where
  basePoint := 0
  words := ![.one, .mul g h, h, .mul g k, k, .mul g (.mul k h), .mul k h, g]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T19.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed19Transitivity
end

end

section

/-! Eight explicit original-point orbit words for literal8T20. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed20Transitivity
private def g : FiniteGeneratorWord (Fin 2) := .generator 0
private def h : FiniteGeneratorWord (Fin 2) := .generator 1
private def h2 : FiniteGeneratorWord (Fin 2) := .mul h h
private def h3 : FiniteGeneratorWord (Fin 2) := .mul h h2
private def u : FiniteGeneratorWord (Fin 2) := .mul g h

def certificate : FinitePointWordCertificate BinaryMenuCayley8T20.generators where
  basePoint := 0
  words := ![.one, h, h2, .mul h2 u, .mul h3 u, u, .mul h u, h3]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T20.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed20Transitivity
end

end

section

/-! Eight explicit original-point orbit words for literal8T21. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed21Transitivity
private def g : FiniteGeneratorWord (Fin 3) := .generator 0
private def h : FiniteGeneratorWord (Fin 3) := .generator 1
private def k : FiniteGeneratorWord (Fin 3) := .generator 2
private def h3 : FiniteGeneratorWord (Fin 3) := .mul h (.mul h h)

def certificate : FinitePointWordCertificate BinaryMenuCayley8T21.generators where
  basePoint := 0
  words := ![.one, .mul k h3, k, h, g, .mul k h, .mul g k, h3]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T21.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed21Transitivity
end

end

section

/-! Eight short orbit words in the original five-generator alphabet certify
transitivity of literal8T22 on its actual points. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightSeed22Transitivity
private def g : FiniteGeneratorWord (Fin 5) := .generator 0
private def h : FiniteGeneratorWord (Fin 5) := .generator 1
private def k : FiniteGeneratorWord (Fin 5) := .generator 2

def certificate : FinitePointWordCertificate BinaryMenuCayley8T22.generators where
  basePoint := 0
  words := ![.one, .mul g h, h, .mul g k, k, .mul g (.mul k h), .mul k h, g]
  reaches := by
    intro x
    fin_cases x <;> decide +kernel

theorem transitive : PermutationSubgroupTransitive
    (Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)) := by
  intro x y
  obtain ⟨g, hg⟩ := certificate.pretransitive.exists_smul_eq x y
  exact ⟨g.val, g.property, hg⟩

end SymmetricSubgroupAsymptotics.BinaryEightSeed22Transitivity
end

end
