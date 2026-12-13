import SymmetricSubgroupAsymptotics.Erdos1162FromClassification
import Comparator.Challenge

/-! Erdős problem 1162 without hypotheses.

`erdos_1162_of_cfsg_alone` proves the statement from the classification of finite simple groups,
stated as `TauCeti.ClassificationStatement`. AxiomMath's `CFSGComparator.classification` proves
that statement. -/

open Filter Asymptotics

namespace SymmetricSubgroupAsymptotics

/-- Erdős problem 1162, in the statement of formal-conjectures: the number of subgroups of the
symmetric group of degree `n` is asymptotic to `erdos_1162.answer`. -/
theorem erdos_1162 : (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  AxiomCFSGConditional.erdos_1162_of_cfsg_alone CFSGComparator.classification

end SymmetricSubgroupAsymptotics
