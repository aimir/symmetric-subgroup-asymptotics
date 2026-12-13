import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationNativeFixed
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanCheckedRowSeedUnitsEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ONanActualClassifiedOldEquivalence

def actualToNative : TauCeti.SporadicName.ONan.Group ≃*
    CFSG.Blueprint.NativeSporadic.ON :=
  (Classical.choice ONPresentationNativeFixed.nonempty_mulEquiv).symm

def actualEquivOld : TauCeti.SporadicName.ONan.Group ≃*
    CFSG.Models.MatrixGroups.ON.Model :=
  actualToNative.trans ONanCheckedRowSeedUnitsEquivalence.nativeToOld

theorem nonempty_actualEquivOld :
    Nonempty (TauCeti.SporadicName.ONan.Group ≃* CFSG.Models.MatrixGroups.ON.Model) :=
  ⟨actualEquivOld⟩

end SymmetricSubgroupAsymptotics.ONanActualClassifiedOldEquivalence
