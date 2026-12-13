import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrNativeFixed
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNCheckedRowSeedUnitsEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HNActualClassifiedOldEquivalence

def actualToNative : TauCeti.SporadicName.HN.Group ≃*
    CFSG.Blueprint.NativeSporadic.HN :=
  (Classical.choice HNBrNativeFixed.nonempty_mulEquiv).symm

-- Preserves the existing final catalogue hnWitness contract exactly.
def actualEquivOld : TauCeti.SporadicName.HN.Group ≃*
    CFSG.Models.MatrixGroups.HN.Model :=
  actualToNative.trans HNCheckedRowSeedUnitsEquivalence.nativeToOld
end SymmetricSubgroupAsymptotics.HNActualClassifiedOldEquivalence
