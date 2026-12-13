module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationCodeChecks
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationValidity
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONRelation0BasisClosed
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationRelator01To24Compact
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationRelator25To28Compact
import Mathlib.Tactic.IntervalCases
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationRelationsClosed
open CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.ONGPL.Native CFSG.KS.Words
open CertificateChecks.KernelSpor
open ONPresentationCodeChecks ONPresentationWordAlgebra ONPresentationWordAction
open ONPresentationValidity ONSchreierBasisPresentation

theorem relation0_adapted : wordProd image (relator 0) = 1 := by
  rw [← eval_substitute programs_valid, ← codeSubstitute_eq]
  change eval (codeProgram 0 ++ codeProgram 0) = 1
  rw [eval_append]
  have he : codeProgram 0 = decW (IMW.WC 0) (IMW.WL 0) := by
    rw [codeProgram, if_pos (by decide)]
  rw [he]
  exact ONRelation0BasisClosed.relation0

theorem relator_by_index : ∀ r < 29, wordProd image (relator r) = 1 := by
  intro r hr
  interval_cases r
  · exact relation0_adapted
  · exact ONPresentationRelator01Compact.relation
  · exact ONPresentationRelator02Compact.relation
  · exact ONPresentationRelator03Compact.relation
  · exact ONPresentationRelator04Compact.relation
  · exact ONPresentationRelator05Compact.relation
  · exact ONPresentationRelator06Compact.relation
  · exact ONPresentationRelator07Compact.relation
  · exact ONPresentationRelator08Compact.relation
  · exact ONPresentationRelator09Compact.relation
  · exact ONPresentationRelator10Compact.relation
  · exact ONPresentationRelator11Compact.relation
  · exact ONPresentationRelator12Compact.relation
  · exact ONPresentationRelator13Compact.relation
  · exact ONPresentationRelator14Compact.relation
  · exact ONPresentationRelator15Compact.relation
  · exact ONPresentationRelator16Compact.relation
  · exact ONPresentationRelator17Compact.relation
  · exact ONPresentationRelator18Compact.relation
  · exact ONPresentationRelator19Compact.relation
  · exact ONPresentationRelator20Compact.relation
  · exact ONPresentationRelator21Compact.relation
  · exact ONPresentationRelator22Compact.relation
  · exact ONPresentationRelator23Compact.relation
  · exact ONPresentationRelator24Compact.relation
  · exact ONPresentationRelator25Compact.relation
  · exact ONPresentationRelator26Compact.relation
  · exact ONPresentationRelator27Compact.relation
  · exact ONPresentationRelator28Compact.relation

theorem relators : ∀ r ∈ fixedPresentation.relatorLetters, wordProd image r = 1 := by
  intro r hr
  rw [fixed_relators_exact] at hr
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
  have hi29 : i < 29 := by simpa only [rels, List.length_cons, List.length_nil] using hi
  have h := relator_by_index i hi29
  change wordProd image ((rels ())[i]!) = 1 at h
  rw [getElem!_pos _ i hi, he] at h
  exact h
end SymmetricSubgroupAsymptotics.ONPresentationRelationsClosed
end
