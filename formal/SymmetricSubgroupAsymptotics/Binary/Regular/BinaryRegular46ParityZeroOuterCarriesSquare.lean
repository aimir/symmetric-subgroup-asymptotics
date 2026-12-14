import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegular46ParityZeroOuterCarriesDefinitions
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare0
open BinaryRegular46ParityZeroOuterCarries
private def masks : Fin 12 → ℕ := ![75557863725914323419136,309485009821345068724781057,309560567685070983048200192,0,0,0,0,0,0,0,0,0]
def certificate : BinaryLinearConstraintCertificate input
    (fun j : Fin 12 => target ⟨0 + j.val, by omega⟩) where
  support j := Finset.univ.filter fun i => (masks j).testBit i.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare0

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
namespace SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare1
open BinaryRegular46ParityZeroOuterCarries
private def masks : Fin 12 → ℕ := ![166153737467162598049824160035635201,166153737157602030365597601917566976,0,309560567685915407978332417,0,0,0,0,0,0,0,0]
def certificate : BinaryLinearConstraintCertificate input
    (fun j : Fin 12 => target ⟨12 + j.val, by omega⟩) where
  support j := Finset.univ.filter fun i => (masks j).testBit i.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare1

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
namespace SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare2
open BinaryRegular46ParityZeroOuterCarries
private def masks : Fin 12 → ℕ := ![166154292064224643496070339270607104,0,166154291754739630215960756725285120,309485015585952591759081472,0,0,0,0,0,0,0,0]
def certificate : BinaryLinearConstraintCertificate input
    (fun j : Fin 12 => target ⟨24 + j.val, by omega⟩) where
  support j := Finset.univ.filter fun i => (masks j).testBit i.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare2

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
namespace SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare3
open BinaryRegular46ParityZeroOuterCarries
private def masks : Fin 12 → ℕ := ![0,1532495540865888858358347027150309183618739122183602176,1532495540865888858358347027150309183618739122183602176,0,4722366482869645213696,4722366482869712322560,4722366482869712322560,4722366482869913649152,4722366482869913649152,4722366482870718955520,4722366482870718955520,4722366482869645213696]
def certificate : BinaryLinearConstraintCertificate input
    (fun j : Fin 12 => target ⟨36 + j.val, by omega⟩) where
  support j := Finset.univ.filter fun i => (masks j).testBit i.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare3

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
namespace SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare4
open BinaryRegular46ParityZeroOuterCarries
private def masks : Fin 12 → ℕ := ![3064991081731777716716694054300618367237478244367204352,0,3064991081731777716716694054300618367237478244367204352,0,38685626227668142180532224,38685626227668133590597632,38685626227668142180532224,38685626227668202310074368,38685626227668271029551104,38685626227668202310074368,38685626227668271029551104,38685626227668133590597632]
def certificate : BinaryLinearConstraintCertificate input
    (fun j : Fin 12 => target ⟨48 + j.val, by omega⟩) where
  support j := Finset.univ.filter fun i => (masks j).testBit i.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare4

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
namespace SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare5
open BinaryRegular46ParityZeroOuterCarries
private def masks : Fin 12 → ℕ := ![12555735966314227416529937193442483141388329628050252627968,12555735966314227416529937193442483141388329628050252627968,12555735966314227416529937193442483141388329628050252627968,12555735966314227416529937193442483141388329628050252627968,5444687593938578848149967570895189836032,5444687593938578848149967573094213091584,5444687593938578848149967577492259602688,5444687593938578848149967568696166580480,5444687593938578848149967570895189836032,5444687593938578848149967573094213091584,5444687593938578848149967577492259602688,5444687593938578848149967568696166580480]
def certificate : BinaryLinearConstraintCertificate input
    (fun j : Fin 12 => target ⟨60 + j.val, by omega⟩) where
  support j := Finset.univ.filter fun i => (masks j).testBit i.val
  target_eq := by decide +kernel
end SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarriesSquare5

end

end
