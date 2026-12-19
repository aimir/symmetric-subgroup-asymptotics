import SymmetricSubgroupAsymptotics.Markers.LargeOrbitGeneratorConsequencesHead
import SymmetricSubgroupAsymptotics.Markers.LargeOrbitGeneratorConsequencesTrace
import SymmetricSubgroupAsymptotics.GroupTheory.LargeOrbitGeneratorNumerics

/-! Ordinary generation by weighted induction on the actual orbit list. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.LargeOrbitGeneratorConsequences
open MarkedC4

noncomputable def orbitWeight (n : ℕ) : ℝ :=
  (n : ℝ) / Real.sqrt (Real.logb 2 n)

@[simp] theorem orbitWeight_one : orbitWeight 1 = 0 := by simp [orbitWeight]

theorem orbitWeight_nonneg (n : ℕ) : 0 ≤ orbitWeight n :=
  div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

end SymmetricSubgroupAsymptotics.LargeOrbitGeneratorConsequences
