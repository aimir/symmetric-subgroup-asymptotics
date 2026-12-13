import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CFSGCoTwoTauCetiPresentationEquiv
import CFSG.Sporadic.Bridge.Co2Surj
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.PresentationTwoGeneratorSurjection

/-! A genuine surjection onto actual Co2 is injective under the SAME old
source simplicity already supplied by the normalizer callback. No order,
old finiteness, census or recognition hypothesis is required. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoTwoOriginalNativeEquivalenceOfSimple
open TauCeti CFSG.Sporadic.SmallF2 CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
abbrev Old := CFSG.Models.Presentations.Co2.Model
abbrev JD := CFSG.Sporadic.Bridge.Co2.JD

def tauHom : Sporadic.co2Presentation.Group →* JD :=
  presHom Sporadic.co2Presentation
    (img2 (a CFSG.Sporadic.Co2.Native.co2Data) (b CFSG.Sporadic.Co2.Native.co2Data))
    CFSG.Sporadic.Bridge.Co2.relators_eval

theorem tauHom_surjective : Function.Surjective tauHom :=
  PresentationTwoGeneratorSurjection.surjective Sporadic.co2Presentation
    CFSG.Sporadic.Bridge.Co2.generatorCount_eq
    (a CFSG.Sporadic.Co2.Native.co2Data) (b CFSG.Sporadic.Co2.Native.co2Data)
    (closure_ab CFSG.Sporadic.Co2.Native.co2Data)
    CFSG.Sporadic.Bridge.Co2.relators_eval

def hom : Old →* JD :=
  tauHom.comp CFSGCoTwoTauCetiPresentationEquiv.oldEquivTauCeti.toMonoidHom

theorem hom_surjective : Function.Surjective hom :=
  tauHom_surjective.comp CFSGCoTwoTauCetiPresentationEquiv.oldEquivTauCeti.surjective

def equiv [IsSimpleGroup Old] : Old ≃* CFSG.Blueprint.NativeSporadic.Co2 := by
  letI : IsSimpleGroup JD := @MulEquiv.isSimpleGroup _ _ _ _
    CFSG.Sporadic.Co2.isSimpleGroup_Co2 CFSG.Sporadic.Bridge.Co2.nativeEquiv.symm
  have hker : hom.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal hom.ker with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := exists_ne (1 : JD)
      obtain ⟨x, rfl⟩ := hom_surjective z
      exact hz (MonoidHom.mem_ker.1 (h.symm ▸ Subgroup.mem_top x))
  exact (MulEquiv.ofBijective hom
    ⟨(MonoidHom.ker_eq_bot_iff hom).1 hker, hom_surjective⟩).trans
      CFSG.Sporadic.Bridge.Co2.nativeEquiv.symm
end SymmetricSubgroupAsymptotics.CoTwoOriginalNativeEquivalenceOfSimple
