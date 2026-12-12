module
public import SymmetricSubgroupAsymptotics.HNOrdCanonicalRegisters
public import SymmetricSubgroupAsymptotics.HNOrdRegisterData
public section
namespace SymmetricSubgroupAsymptotics.HNOrdSelectorInitial
/-- Both exact original selector trees return the same W1 constant. -/
theorem select_A : CFSG.KD.OrdHN.RW 1 = CFSG.KD.OrdHN.RWFirst 1 := by rfl
/-- Both exact original selector trees return the same W2 constant. -/
theorem select_B : CFSG.KD.OrdHN.RW 2 = CFSG.KD.OrdHN.RWFirst 2 := by rfl
end SymmetricSubgroupAsymptotics.HNOrdSelectorInitial
end
