import SymmetricSubgroupAsymptotics.Binary.BinaryElementary16PhiZeroOuterCarriesDefinitions
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary16PhiZeroOuterCarriesSquare0
open BinaryElementary16PhiZeroOuterCarries
private def masks : Fin 11 → ℕ := ![167772161,274911461377,275045679104,33554433,0,0,0,0,0,0,0]
def certificate : BinaryLinearConstraintCertificate input (target 0) where
  support j := Finset.univ.filter fun k => (masks j).testBit k.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryElementary16PhiZeroOuterCarriesSquare0

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary16PhiZeroOuterCarriesSquare1
open BinaryElementary16PhiZeroOuterCarries
private def masks : Fin 11 → ℕ := ![0,9007199254740992,9007199254740992,0,0,7340032,7340032,6291584,6291584,1048576,1048576]
def certificate : BinaryLinearConstraintCertificate input (target 1) where
  support j := Finset.univ.filter fun k => (masks j).testBit k.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryElementary16PhiZeroOuterCarriesSquare1

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary16PhiZeroOuterCarriesSquare2
open BinaryElementary16PhiZeroOuterCarries
private def masks : Fin 11 → ℕ := ![18014398509481984,0,18014398509481984,0,15032385536,0,15032385536,10737420288,4294967296,10737420288,4294967296]
def certificate : BinaryLinearConstraintCertificate input (target 2) where
  support j := Finset.univ.filter fun k => (masks j).testBit k.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryElementary16PhiZeroOuterCarriesSquare2

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary16PhiZeroOuterCarriesSquare3
open BinaryElementary16PhiZeroOuterCarries
private def masks : Fin 11 → ℕ := ![36902495346673844224,36902495346673844224,36902495346673844224,36902495346673844224,26388279132160,21990232621056,13194139598848,0,26388279132160,21990232621056,13194139598848]
def certificate : BinaryLinearConstraintCertificate input (target 3) where
  support j := Finset.univ.filter fun k => (masks j).testBit k.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryElementary16PhiZeroOuterCarriesSquare3

end

end
