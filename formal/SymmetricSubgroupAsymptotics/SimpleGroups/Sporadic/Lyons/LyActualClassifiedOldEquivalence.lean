import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyBrNativeFixed
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyCheckedRowSeedUnitsEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LyActualClassifiedOldEquivalence

def actualToNative : TauCeti.SporadicName.Ly.Group ≃*
    CFSG.Blueprint.NativeSporadic.Ly :=
  (Classical.choice LyBrNativeFixed.nonempty_mulEquiv).symm

-- Preserves the existing final catalogue lyWitness contract exactly.
def actualEquivOld : TauCeti.SporadicName.Ly.Group ≃*
    CFSG.Models.MatrixGroups.Ly.Model :=
  actualToNative.trans LyCheckedRowSeedUnitsEquivalence.nativeToOld
end SymmetricSubgroupAsymptotics.LyActualClassifiedOldEquivalence
