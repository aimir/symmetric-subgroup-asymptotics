module

public import CFSG.Certificates.Kernel.Orders.Cert
public import Certificates.Kernel.Sporadic.LyBr.Data
public import Certificates.Kernel.Sporadic.LyBr.Prog0
public import Certificates.Kernel.Sporadic.LyBr.Prog1
public import Certificates.Kernel.Sporadic.LyBr.Prog2
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Certificates.Kernel.Common.JsonGz
import CFSG.Certificates.Kernel.Common.Repo
section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.KD.BrLy

theorem hm0 : Nat.beq (CFSG.KC.Ord.runSlp RH (CFSG.KC.Ord.mulR (nat_lit 5) (nat_lit 12)
    (nat_lit 1332) (nat_lit 111) (nat_lit 8) L H CM RM)
    (CFSG.KC.Ord.validM (nat_lit 5) (nat_lit 147852) L H) ONE HM0 (nat_lit 7)) (nat_lit 1303) =
    true := by
  quickRfl

end CFSG.KD.BrLy

end

end

section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.KD.BrLy

theorem hm1 : Nat.beq (CFSG.KC.Ord.runSlp RH (CFSG.KC.Ord.mulR (nat_lit 5) (nat_lit 12)
    (nat_lit 1332) (nat_lit 111) (nat_lit 8) L H CM RM)
    (CFSG.KC.Ord.validM (nat_lit 5) (nat_lit 147852) L H) ONE HM1 (nat_lit 1303)) (nat_lit 2599) =
    true := by
  quickRfl

end CFSG.KD.BrLy

end

end

section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.KD.BrLy

theorem hm2 : Nat.beq (CFSG.KC.Ord.runSlp RH (CFSG.KC.Ord.mulR (nat_lit 5) (nat_lit 12)
    (nat_lit 1332) (nat_lit 111) (nat_lit 8) L H CM RM)
    (CFSG.KC.Ord.validM (nat_lit 5) (nat_lit 147852) L H) ONE HM2 (nat_lit 2599)) (nat_lit 3891) =
    true := by
  quickRfl

end CFSG.KD.BrLy

end

end
