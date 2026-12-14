module
public import CFSG.Sporadic.He
public import CFSG.Sporadic.Bridge.TwoGen
public import Certificates.Kernel.Sporadic.He.Rels
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public section
namespace SymmetricSubgroupAsymptotics.HeldNativeRelators
open TauCeti CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen

theorem generatorCount_eq : Sporadic.hePresentation.generatorCount = 2 := by
  simp [GroupPresentation.generatorCount]

theorem relators_eval : ∀ v ∈ Sporadic.hePresentation.relatorLetters,
    wordProd (img2 CFSG.Sporadic.He.a CFSG.Sporadic.He.b) v = 1 :=
  CertificateChecks.KernelSpor.HeRels.relators

end SymmetricSubgroupAsymptotics.HeldNativeRelators
end
