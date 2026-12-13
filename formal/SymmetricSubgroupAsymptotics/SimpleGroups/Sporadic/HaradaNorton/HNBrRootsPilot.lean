module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrNativeSeedCore
public import CFSG.Certificates.Kernel.Orders.HN.Rels
import CFSG.Certificates.Kernel.Common.Harness
public section
set_option maxRecDepth 100000
namespace SymmetricSubgroupAsymptotics.HNBrRootsPilot
open CFSG.KD.BrHN
theorem original_operation : CFSG.KC.Ord.rootsOK RH (CFSG.KC.Ord.validM 5 229957 L H) 1 6 = true := by
  quickRfl

end SymmetricSubgroupAsymptotics.HNBrRootsPilot
end
