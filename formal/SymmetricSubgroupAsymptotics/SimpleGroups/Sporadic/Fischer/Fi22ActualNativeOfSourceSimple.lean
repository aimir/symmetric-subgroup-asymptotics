import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import Certificates.Kernel.Sporadic.Fi22.Rels
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.PresentationTwoGeneratorSurjection
import Mathlib.GroupTheory.Subgroup.Simple
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi22ActualNativeOfSourceSimple
open TauCeti CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
open CFSG.Sporadic.Fi22
abbrev Actual := TauCeti.SporadicName.Fi22.Group
private theorem generatorCount_eq : Sporadic.fi22Presentation.generatorCount = 2 := by
  simp [GroupPresentation.generatorCount]
def hom : Actual →* J :=
  presHom Sporadic.fi22Presentation (img2 a b) CertificateChecks.KernelSpor.Fi22Rels.relators

theorem hom_zero : hom (presGen Sporadic.fi22Presentation 0) = a := by
  change (presHom Sporadic.fi22Presentation (img2 a b)
    CertificateChecks.KernelSpor.Fi22Rels.relators) (presGen Sporadic.fi22Presentation 0) = a
  exact (presHom_presGen Sporadic.fi22Presentation (img2 a b)
    CertificateChecks.KernelSpor.Fi22Rels.relators
    (show 0 < Sporadic.fi22Presentation.generatorCount by rw [generatorCount_eq]; decide)).trans
      (show img2 a b 0 = a by rfl)

theorem hom_surjective : Function.Surjective hom :=
  PresentationTwoGeneratorSurjection.surjective Sporadic.fi22Presentation generatorCount_eq
    a b closure_ab CertificateChecks.KernelSpor.Fi22Rels.relators

private theorem a_ne_one : a ≠ 1 := by
  intro h
  have hm := congrArg (fun x : J =>
    ((x : Matrix.GeneralLinearGroup (Fin 77) (ZMod 3)) : Matrix (Fin 77) (Fin 77) (ZMod 3))) h
  change mA = 1 at hm
  exact matrixFacts.A_ne hm

theorem hom_injective [IsSimpleGroup Actual] : Function.Injective hom := by
  rcases (inferInstance : hom.ker.Normal).eq_bot_or_eq_top with hk | hk
  · exact hom.ker_eq_bot_iff.1 hk
  · exfalso
    have hp : presGen Sporadic.fi22Presentation 0 ∈ hom.ker := by
      rw [hk]
      exact Subgroup.mem_top _
    have he : hom (presGen Sporadic.fi22Presentation 0) = 1 := hp
    exact a_ne_one (hom_zero.symm.trans he)

/-- Source simplicity is exactly the existing classified-carrier callback context.
No independent ATLAS cardinality bound, old simplicity, or recognition premise. -/
def actualToNative [IsSimpleGroup Actual] : Actual ≃* CFSG.Blueprint.NativeSporadic.Fi22 :=
  (MulEquiv.ofBijective hom ⟨hom_injective, hom_surjective⟩).trans fi22EquivJ.symm
end SymmetricSubgroupAsymptotics.Fi22ActualNativeOfSourceSimple
