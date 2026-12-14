module

public import CFSG.Certificates.Kernel.Orders.HN.Data.Const
public import CFSG.Certificates.Kernel.Orders.HN.Data.RegsW0
public import CFSG.Certificates.Kernel.Orders.HN.Data.RegsW1
public import CFSG.Certificates.Kernel.Orders.HN.Data.RegsW2
public import CFSG.Certificates.Kernel.Orders.HN.Data.RegsW3
public import CFSG.Certificates.Kernel.Orders.HN.Data.RegsW4
public import CFSG.Certificates.Kernel.Orders.HN.Data.RegsW5
public import CFSG.Certificates.Kernel.Orders.HN.Data.RegsW6
public import CFSG.Certificates.Kernel.Orders.HN.Data.RegsW7
public import CFSG.Certificates.Kernel.Orders.HN.Data.Sel
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNOrdRegisterData
public section
namespace SymmetricSubgroupAsymptotics.HNOrdSelectorInitial
/-- Both exact original selector trees return the same W1 constant. -/
theorem select_A : CFSG.KD.OrdHN.RW 1 = CFSG.KD.OrdHN.RWFirst 1 := by rfl
/-- Both exact original selector trees return the same W2 constant. -/
theorem select_B : CFSG.KD.OrdHN.RW 2 = CFSG.KD.OrdHN.RWFirst 2 := by rfl
end SymmetricSubgroupAsymptotics.HNOrdSelectorInitial
end
