module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourCoxeterGeneration
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourFieldThreeGeneration

@[expose] public section

/-! One uniform entry point for the two literal F4 generating-pair
constructions. No source simplicity or classified-carrier comparison
is assumed. The field of size two is outside this statement. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeFFourAtLeastThreeGeneration
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem twoGenerated (K : Type) [Field K] [Finite K] (hq : 3 ≤ Nat.card K) :
    CFSGGeneration.TwoGenerated (adjointGroup .F4 K) := by
  by_cases he : Nat.card K = 3
  · exact NativeFFourFieldThreeGeneration.twoGenerated K he
  · exact NativeFFourCoxeterGeneration.twoGenerated K (by omega)

end SymmetricSubgroupAsymptotics.NativeFFourAtLeastThreeGeneration
