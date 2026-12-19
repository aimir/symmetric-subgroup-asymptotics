import SymmetricSubgroupAsymptotics.GroupTheory.EightPointHalfDegreeFiniteModelReduction

/-! Transport the bounded eight-point half-degree reduction through the
ACTUAL faithful action. The sporadic witness is a global minimal failed
action, not asserted to be a subquotient of this group. Full degree-three
S3 is not covered by the half-degree endpoint. No new finite-model bound
or current-degree induction premise occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.EightPointFaithfulActionHalfDegreeReduction
open EightPointHalfDegreeFiniteModelReduction

theorem counterexample_mono {b c : ℕ} (hbc : b ≤ c)
    (hbad : Nonempty (PrimitiveSporadicCounterexample b)) :
    Nonempty (PrimitiveSporadicCounterexample c) := by
  obtain ⟨w⟩ := hbad
  exact ⟨⟨w.degree,w.degree_ge_four,w.degree_le.trans hbc,w.group,
    w.transitive,w.primitive,w.failed,w.minimal,w.socle,w.sporadic,w.equiv⟩⟩

end SymmetricSubgroupAsymptotics.EightPointFaithfulActionHalfDegreeReduction
