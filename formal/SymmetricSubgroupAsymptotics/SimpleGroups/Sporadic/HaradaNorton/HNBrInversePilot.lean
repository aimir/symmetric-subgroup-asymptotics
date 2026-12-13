module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrNativeSeedCore
public import CFSG.Certificates.Kernel.Orders.HN.Rels
import CFSG.Certificates.Kernel.Common.Harness
public section
set_option maxRecDepth 100000
namespace SymmetricSubgroupAsymptotics.HNBrInversePilot
open CFSG.KD.BrHN
theorem original_operation : CFSG.KC.Ord.invsOK RH (CFSG.KC.Ord.mulR 5 13 1729 133 9 L H CM RM)
    (CFSG.KC.Ord.validM 5 229957 L H) 5 ONE = true := by
  quickRfl

end SymmetricSubgroupAsymptotics.HNBrInversePilot
end
