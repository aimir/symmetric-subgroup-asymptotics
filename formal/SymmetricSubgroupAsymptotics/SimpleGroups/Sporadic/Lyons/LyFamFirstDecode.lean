module
public import CFSG.Certificates.Kernel.Fam.Lin
public import CFSG.Certificates.Kernel.Fam.LySeed.Data.Sel
import CFSG.Certificates.Kernel.Common.Harness
public noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SymmetricSubgroupAsymptotics.LyFamFirstDecode
open CFSG.KD.FamLySeed
theorem original_operation : Nat.beq (CFSG.KC.Ord.decRun P1 256 18063 5 111 12 1332 RM (RW 1) (List.range 71) 1)
    49287 = true := by
  quickRfl

end SymmetricSubgroupAsymptotics.LyFamFirstDecode
end
