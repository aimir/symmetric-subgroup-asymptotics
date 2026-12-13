import CFSG.Sporadic.Bridge.Co1Surj
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1CheckedRowSeedUnitsEquivalence

/-! SOURCE ONLY, UNCHECKED. Exact classified-to-native equivalence is closed
upstream. Compose its inverse with the row-certified native-to-old units
comparison. No old simplicity, finiteness, order or recognition premise. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co1ActualClassifiedOldEquivalence

def actualToNative : TauCeti.SporadicName.Co1.Group ≃*
    CFSG.Blueprint.NativeSporadic.Co1 :=
  (Classical.choice CFSG.Sporadic.Bridge.Co1.nonempty_mulEquiv).symm

def actualEquivOld : TauCeti.SporadicName.Co1.Group ≃*
    CFSG.Models.MatrixGroups.Co1.Model :=
  actualToNative.trans Co1CheckedRowSeedUnitsEquivalence.nativeToOld
end SymmetricSubgroupAsymptotics.Co1ActualClassifiedOldEquivalence
