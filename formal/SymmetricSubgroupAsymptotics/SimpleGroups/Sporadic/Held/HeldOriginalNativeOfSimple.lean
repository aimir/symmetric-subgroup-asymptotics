import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.CFSGHeldTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldNativeRelators
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.PresentationTwoGeneratorSurjection

/-! The numerical callback already assumes simplicity of the OLD carrier.
The actual relators and native generating pair give a surjection. Source
simplicity and genuine native nontriviality make it injective, with no
presentation cardinal upper bound or HeExact coset-table input. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HeldOriginalNativeOfSimple
open TauCeti CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
abbrev Old := CFSG.Models.Presentations.He.Model
abbrev JD := CFSG.Sporadic.He.J

def tauHom : Sporadic.hePresentation.Group →* JD :=
  presHom Sporadic.hePresentation
    (img2 CFSG.Sporadic.He.a CFSG.Sporadic.He.b)
    HeldNativeRelators.relators_eval

theorem tauHom_surjective : Function.Surjective tauHom :=
  PresentationTwoGeneratorSurjection.surjective Sporadic.hePresentation
    HeldNativeRelators.generatorCount_eq
    CFSG.Sporadic.He.a CFSG.Sporadic.He.b
    CFSG.Sporadic.He.closure_ab HeldNativeRelators.relators_eval

def hom : Old →* JD :=
  tauHom.comp CFSGHeldTauCetiPresentationEquiv.oldEquivTauCeti.toMonoidHom

theorem hom_surjective : Function.Surjective hom :=
  tauHom_surjective.comp CFSGHeldTauCetiPresentationEquiv.oldEquivTauCeti.surjective

def equiv [IsSimpleGroup Old] : Old ≃* CFSG.Blueprint.NativeSporadic.He := by
  letI : IsSimpleGroup JD := CFSG.Sporadic.He.isSimpleGroup_J
  have hker : hom.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal hom.ker with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := exists_ne (1 : JD)
      obtain ⟨x, rfl⟩ := hom_surjective z
      exact hz (MonoidHom.mem_ker.1 (h.symm ▸ Subgroup.mem_top x))
  exact (MulEquiv.ofBijective hom
    ⟨(MonoidHom.ker_eq_bot_iff hom).1 hker, hom_surjective⟩).trans
      CFSG.Sporadic.He.heEquivJ.symm
end SymmetricSubgroupAsymptotics.HeldOriginalNativeOfSimple
