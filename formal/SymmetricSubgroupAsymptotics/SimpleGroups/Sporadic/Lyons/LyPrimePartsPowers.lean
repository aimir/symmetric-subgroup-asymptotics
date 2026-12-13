module

public import CFSG.Certificates.Kernel.Fam.Lin
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyPrimePartsFirstPower
public import CFSG.Certificates.Kernel.Fam.LySeed.Data.Sel
import CFSG.Certificates.Kernel.Common.Harness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

public noncomputable section

namespace SymmetricSubgroupAsymptotics.LyPrimePartsPowers
open CFSG.KD.FamLySeed

theorem o_A : CFSG.KC.Fam.ordExact RW (CFSG.KC.Ord.mulR 5 12 1332 111 8 L H CM RM) ONE RWn 1 2 [2] =
    true := by
  exact SymmetricSubgroupAsymptotics.LyPrimePartsFirstPower.original_operation

theorem o_B : CFSG.KC.Fam.ordExact RW (CFSG.KC.Ord.mulR 5 12 1332 111 8 L H CM RM) ONE RWn 2 5 [5] =
    true := by
  quickRfl

end SymmetricSubgroupAsymptotics.LyPrimePartsPowers

end
