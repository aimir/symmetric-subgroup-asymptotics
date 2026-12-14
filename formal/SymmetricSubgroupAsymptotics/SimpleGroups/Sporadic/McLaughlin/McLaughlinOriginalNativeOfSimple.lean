import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.CFSGMcLaughlinTauCetiPresentationEquiv
import CFSG.Sporadic.Bridge.McLSurj
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.PresentationTwoGeneratorSurjection

/-! The numerical callback already assumes simplicity of the OLD carrier.
The actual relators and native generating pair give a surjection. Source
simplicity and genuine native nontriviality make it injective, with no
presentation cardinal upper bound or McLExact coset-table input. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.McLaughlinOriginalNativeOfSimple
open TauCeti CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
abbrev Old := CFSG.Models.Presentations.McL.Model
abbrev JD := CFSG.Sporadic.McL.J

def tauHom : Sporadic.mclPresentation.Group →* JD :=
  presHom Sporadic.mclPresentation
    (img2 CFSG.Sporadic.McL.a CFSG.Sporadic.McL.b)
    CFSG.Sporadic.Bridge.McL.relators_eval

theorem tauHom_surjective : Function.Surjective tauHom :=
  PresentationTwoGeneratorSurjection.surjective Sporadic.mclPresentation
    CFSG.Sporadic.Bridge.McL.generatorCount_eq
    CFSG.Sporadic.McL.a CFSG.Sporadic.McL.b
    CFSG.Sporadic.McL.closure_ab CFSG.Sporadic.Bridge.McL.relators_eval

def hom : Old →* JD :=
  tauHom.comp CFSGMcLaughlinTauCetiPresentationEquiv.oldEquivTauCeti.toMonoidHom

theorem hom_surjective : Function.Surjective hom :=
  tauHom_surjective.comp CFSGMcLaughlinTauCetiPresentationEquiv.oldEquivTauCeti.surjective

def equiv [IsSimpleGroup Old] : Old ≃* CFSG.Blueprint.NativeSporadic.McL := by
  letI : IsSimpleGroup JD := CFSG.Sporadic.McL.isSimpleGroup_J
  have hker : hom.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal hom.ker with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := exists_ne (1 : JD)
      obtain ⟨x, rfl⟩ := hom_surjective z
      exact hz (MonoidHom.mem_ker.1 (h.symm ▸ Subgroup.mem_top x))
  exact (MulEquiv.ofBijective hom
    ⟨(MonoidHom.ker_eq_bot_iff hom).1 hker, hom_surjective⟩).trans
      CFSG.Sporadic.McL.mclEquivJ.symm
end SymmetricSubgroupAsymptotics.McLaughlinOriginalNativeOfSimple
