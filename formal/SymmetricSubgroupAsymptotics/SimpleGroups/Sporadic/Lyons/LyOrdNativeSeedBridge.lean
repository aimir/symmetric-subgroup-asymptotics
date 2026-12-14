module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyOrdIdentityChecks
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyPrimePartsSeed
public section
namespace SymmetricSubgroupAsymptotics.LyOrdNativeSeedBridge
open CFSG.Sporadic.Ly
theorem native_A : sA = CFSG.KS.Ord.ordMat 5 111 12 1332 (LyOrdFirstRaw.RWFirst 1) := by
  rw [LyPrimePartsSeed.s_mA, Nat.eq_of_beq_eq_true LyOrdIdentityChecks.register_A]
theorem native_B : sB = CFSG.KS.Ord.ordMat 5 111 12 1332 (LyOrdFirstRaw.RWFirst 2) := by
  rw [LyPrimePartsSeed.s_mB, Nat.eq_of_beq_eq_true LyOrdIdentityChecks.register_B]
end SymmetricSubgroupAsymptotics.LyOrdNativeSeedBridge
end
