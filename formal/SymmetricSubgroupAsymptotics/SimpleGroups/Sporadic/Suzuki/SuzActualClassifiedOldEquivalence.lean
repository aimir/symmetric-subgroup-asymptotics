import CFSG.Sporadic.Bridge.SuzSurj
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzCheckedRowSeedUnitsEquivalence

/-! SOURCE ONLY, UNCHECKED. The actual classified sporadic Suz carrier is
transported through the closed upstream native bridge and exact row-seed units
comparison. No old simplicity, finiteness, order, or recognition premise. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SuzActualClassifiedOldEquivalence

def actualToNative : TauCeti.SporadicName.Suz.Group ≃*
    CFSG.Blueprint.NativeSporadic.Suz :=
  (Classical.choice CFSG.Sporadic.Bridge.Suz.nonempty_mulEquiv).symm

def actualEquivOld : TauCeti.SporadicName.Suz.Group ≃*
    CFSG.Models.MatrixGroups.Suz.Model :=
  actualToNative.trans SuzCheckedRowSeedUnitsEquivalence.nativeToOld
end SymmetricSubgroupAsymptotics.SuzActualClassifiedOldEquivalence
