module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationWordAlgebra
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.ONan
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationValidity
open CFSG.KS.Words CFSG.Sporadic.Bridge.ONGPL.Native
open CertificateChecks.KernelSpor
open ONPresentationWordAlgebra ONSchreierBasisPresentation

theorem codes_valid : ∀ k : Fin 7, Valid (decW (IMW.WC k.val) (IMW.WL k.val)) := by
  unfold Valid
  decide +kernel

theorem programs_valid : ∀ k, Valid (program k) :=
  programs_valid_of_codes (fun k hk => codes_valid ⟨k, hk⟩)

private theorem generator_count_defeq : fixedPresentation.generatorCount = 7 := rfl

theorem generator_count : fixedPresentation.generatorCount = 7 := generator_count_defeq

theorem recovery_codes_bounded : ∀ k : Fin 2,
    ∀ l ∈ (decW (SRW.WC k.val) (SRW.WL k.val)).map signedPair, l.1 < 7 := by
  decide +kernel

theorem recovery_bounded (k : Fin 2) :
    ∀ l ∈ (((surjWords ())[k.val]!).map signedPair), l.1 < fixedPresentation.generatorCount := by
  rw [generator_count, ONPresentationOriginalWords.surj_words]
  rw [getElem!_pos _ k.val (by simpa using k.isLt), Array.getElem_ofFn]
  exact recovery_codes_bounded k

end SymmetricSubgroupAsymptotics.ONPresentationValidity
end
