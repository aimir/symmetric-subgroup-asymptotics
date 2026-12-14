import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiReeFFourOriginalNativeFixed
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeReeFFourClassifiedFiniteDescent

/-! Exact actual classified carriers, with their original field parameter.
The fixed/derived/full-centre comparison precedes the existing native
finite-field/Steinberg descent, and also covers the separately indexed Tits
parameter m=0. No old-source simplicity or recognition hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiReeFFourAndTitsOldModels
open TauCeti CFSG.TauCetiBridge CFSGReeFFourFieldParameters
open TauCetiReeFFourOriginalNativeFixed
open TauCetiNativeReeFFourClassifiedFiniteDescent

def reeEquiv (m : ℕ) (hv : (LieTypeIndex.reeF4 m).Valid) :
    ValidLieTypeIndex.Group (⟨.reeF4 m, hv⟩ : ValidLieTypeIndex) ≃* CFSG.Models.ReeF4 m := by
  have he := reeActualCandidateEquiv m hv (Field m) (field_card m)
  exact (Classical.choice he).trans (originalReeEquivNativeCandidate m).symm

def titsEquiv (hv : LieTypeIndex.tits.Valid) :
    ValidLieTypeIndex.Group (⟨.tits, hv⟩ : ValidLieTypeIndex) ≃* CFSG.Models.Tits := by
  have he := titsActualCandidateEquiv hv (Field 0) (field_card 0)
  exact (Classical.choice he).trans originalTitsEquivNativeCandidate.symm

def reeOfEq (d : ValidLieTypeIndex) (m : ℕ) (hd : d.val = LieTypeIndex.reeF4 m) :
    d.Group ≃* CFSG.Models.ReeF4 m := by
  rcases d with ⟨d, hv⟩
  change d = LieTypeIndex.reeF4 m at hd
  subst d
  exact reeEquiv m hv

def titsOfEq (d : ValidLieTypeIndex) (hd : d.val = LieTypeIndex.tits) :
    d.Group ≃* CFSG.Models.Tits := by
  rcases d with ⟨d, hv⟩
  change d = LieTypeIndex.tits at hd
  subst d
  exact titsEquiv hv

end SymmetricSubgroupAsymptotics.TauCetiReeFFourAndTitsOldModels
