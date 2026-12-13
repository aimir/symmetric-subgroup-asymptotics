module

public import CFSG.Certificates.Kernel.Orders.Cert
public import CFSG.Certificates.Kernel.Orders.Co3.Data.Sel
import CFSG.Certificates.Kernel.Common.Harness

public section
set_option maxRecDepth 400000

namespace SymmetricSubgroupAsymptotics.Co3CfFourPilot
open CFSG.KC.Ord CFSG.KD.OrdCo3

/-- Exact word (c*f)^4 in the original seven-generator packed certificate. -/
@[expose] def cfWord : List (Nat × Bool) :=
  [(2, true), (5, true), (2, true), (5, true),
   (2, true), (5, true), (2, true), (5, true)]

theorem cf_four_check :
    relOK RH (mulR 2 6 132 22 4 L H CM RM) [cfWord] 7 ONE 0 = true := by
  unfold cfWord
  decide +kernel

end SymmetricSubgroupAsymptotics.Co3CfFourPilot
