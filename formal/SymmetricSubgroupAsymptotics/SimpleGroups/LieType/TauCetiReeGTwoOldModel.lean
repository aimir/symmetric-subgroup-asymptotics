import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiReeGTwoOriginalNativeFixed
import CFSG.Adapters.TauCetiExceptional.ReeBridge

/-! Exact actual ReeG2 classified carrier versus its original model.
The prescribed root-power automorphism, its fixed subgroup, the derived
subgroup and the full centre are transported before the existing native
finite-field/Steinberg descent is applied. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiReeGTwoOldModel
open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge
open CFSGReeGTwoFieldParameters TauCetiReeGTwoOriginalNativeFixed

def equiv (m : ℕ) (hv : (LieTypeIndex.reeG2 m).Valid) :
    ValidLieTypeIndex.Group (⟨.reeG2 m,hv⟩ : ValidLieTypeIndex) ≃* CFSG.Models.ReeG2 m := by
  let K := Field m
  have he : Nonempty (CFSG.Blueprint.DerivedCentralQuotient
      (reeFixedGroup .G2 K reeG2Perm
        (fun i => if i ∈ reeG2Long then 3 ^ m else 3 ^ (m + 1))) ≃*
      ValidLieTypeIndex.Group (⟨.reeG2 m,hv⟩ : ValidLieTypeIndex)) :=
    reeG2Bridge m hv K (field_card m)
  exact (Classical.choice he).symm.trans
    ((Ree.nativeModelEquiv (K := K) m).trans (originalReeEquivNativeCandidate m).symm)

def equivOfEq (d : ValidLieTypeIndex) (m : ℕ) (hd : d.val = LieTypeIndex.reeG2 m) :
    d.Group ≃* CFSG.Models.ReeG2 m := by
  rcases d with ⟨d,hv⟩
  change d = LieTypeIndex.reeG2 m at hd
  subst d
  exact equiv m hv

end SymmetricSubgroupAsymptotics.TauCetiReeGTwoOldModel
