import SymmetricSubgroupAsymptotics.Binary.BinaryElementary32HyperplaneCertificate
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode1
local instance code1FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![15,16,32,64,128,256,512,1024]
private def coordinateMasks : Fin 11 → ℕ := ![1,0,0,0,2,4,8,16,32,64,128]
private def inputMasks : Fin 4 → ℕ := ![0,6,10,15]
private def combinationMasks : Fin 11 → ℕ := ![0,14,12,10,0,0,0,0,0,0,0]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 1 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (1 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,1} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,1} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (1 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode1

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode2
local instance code2FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![2,4,8,1552,544,576,640,768]
private def coordinateMasks : Fin 11 → ℕ := ![0,1,2,4,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![1,2016,1040,272]
private def combinationMasks : Fin 11 → ℕ := ![1,0,0,0,0,0,0,0,0,6,4]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 2 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (2 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (2 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode2

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode3
local instance code3FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1026,516,1544,1552,544,576,640,768]
private def coordinateMasks : Fin 11 → ℕ := ![0,1,2,4,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![1,2022,1050,287]
private def combinationMasks : Fin 11 → ℕ := ![1,0,0,0,0,0,0,0,0,6,4]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 3 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (3 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (3 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode3

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode4
local instance code4FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1,4,8,16,224,256,512,1024]
private def coordinateMasks : Fin 11 → ℕ := ![1,0,2,4,8,16,0,0,32,64,128]
private def inputMasks : Fin 4 → ℕ := ![2,96,160,544]
private def combinationMasks : Fin 11 → ℕ := ![0,1,0,0,0,0,2,4,0,0,0]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 4 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (4 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (4 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode4

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode5
local instance code5FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1,68,136,16,224,256,512,1024]
private def coordinateMasks : Fin 11 → ℕ := ![1,0,2,4,8,16,0,0,32,64,128]
private def inputMasks : Fin 4 → ℕ := ![2,102,170,559]
private def combinationMasks : Fin 11 → ℕ := ![0,1,0,0,0,0,3,5,0,0,0]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 5 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (5 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (5 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode5

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode6
local instance code6FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![3,4,8,1552,1568,64,1152,768]
private def coordinateMasks : Fin 11 → ℕ := ![1,0,2,4,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![3,1920,1200,816]
private def combinationMasks : Fin 11 → ℕ := ![0,1,0,0,0,0,0,0,0,6,4]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 6 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (6 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,14} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,14} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (6 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode6

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode7
local instance code7FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1027,516,1544,1552,1568,64,1152,768]
private def coordinateMasks : Fin 11 → ℕ := ![1,0,2,4,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![3,1926,1210,831]
private def combinationMasks : Fin 11 → ℕ := ![0,1,0,0,0,0,0,0,0,6,5]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 7 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (7 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,15} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,15} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (7 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode7

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode8
local instance code8FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1,2,8,16,352,128,512,1024]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,0,4,8,16,0,32,0,64,128]
private def inputMasks : Fin 4 → ℕ := ![4,96,320,1088]
private def combinationMasks : Fin 11 → ℕ := ![0,0,1,0,0,0,2,0,6,0,0]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 8 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (8 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (8 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode8

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode9
local instance code9FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1,66,264,16,352,128,512,1024]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,0,4,8,16,0,32,0,64,128]
private def inputMasks : Fin 4 → ℕ := ![4,102,330,1103]
private def combinationMasks : Fin 11 → ℕ := ![0,0,1,0,0,0,3,0,7,0,0]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 9 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (9 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (9 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode9

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode10
local instance code10FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![5,2,8,1552,32,1600,640,1280]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,0,4,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![5,1920,1360,1360]
private def combinationMasks : Fin 11 → ℕ := ![0,0,1,0,0,0,0,0,0,6,4]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 10 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (10 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,12} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,12} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (10 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode10

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode11
local instance code11FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![517,1026,1544,1552,32,1600,640,1280]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,0,4,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![5,1926,1370,1375]
private def combinationMasks : Fin 11 → ℕ := ![0,0,1,0,0,0,0,0,0,7,4]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 11 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (11 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,13} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,13} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (11 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode11

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode12
local instance code12FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1,6,8,16,1312,1344,384,1536]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,0,4,8,16,32,64,0,128,0]
private def inputMasks : Fin 4 → ℕ := ![6,0,480,1632]
private def combinationMasks : Fin 11 → ℕ := ![0,0,1,0,0,0,0,0,4,0,8]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 12 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (12 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,2} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,2} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (12 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode12

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode13
local instance code13FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1025,262,1288,16,1312,1344,384,1536]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,0,4,8,16,32,64,0,128,0]
private def inputMasks : Fin 4 → ℕ := ![6,6,490,1647]
private def combinationMasks : Fin 11 → ℕ := ![0,0,1,0,0,0,0,0,4,0,9]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 13 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (13 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,3} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,3} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (13 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode13

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode14
local instance code14FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![5,6,8,1552,1056,1088,1152,1280]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,0,4,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![7,2016,1520,1904]
private def combinationMasks : Fin 11 → ℕ := ![0,0,1,0,0,0,0,0,0,6,4]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 14 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (14 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (14 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode14

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode15
local instance code15FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![517,1542,1544,1552,1056,1088,1152,1280]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,0,4,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![7,2022,1530,1919]
private def combinationMasks : Fin 11 → ℕ := ![0,0,1,0,0,0,0,0,0,7,4]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 15 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (15 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (15 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode15

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode16
local instance code16FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1,2,4,16,416,64,512,1024]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,4,0,8,16,32,0,0,64,128]
private def inputMasks : Fin 4 → ℕ := ![8,384,160,1904]
private def combinationMasks : Fin 11 → ℕ := ![0,0,0,1,0,0,0,4,6,0,0]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 16 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (16 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (16 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode16

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode17
local instance code17FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1,130,260,16,416,64,512,1024]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,4,0,8,16,32,0,0,64,128]
private def inputMasks : Fin 4 → ℕ := ![8,390,170,1919]
private def combinationMasks : Fin 11 → ℕ := ![0,0,0,1,0,0,0,5,7,0,0]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 17 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (17 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (17 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode17

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode18
local instance code18FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![9,2,4,1552,1056,576,1664,256]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,4,0,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![9,1632,1200,1632]
private def combinationMasks : Fin 11 → ℕ := ![0,0,0,1,0,0,0,0,0,6,4]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 18 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (18 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,10} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,10} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (18 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode18

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode19
local instance code19FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1545,1026,516,1552,1056,576,1664,256]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,4,0,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![9,1638,1210,1647]
private def combinationMasks : Fin 11 → ℕ := ![0,0,0,1,0,0,0,0,0,7,5]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 19 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (19 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,11} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,11} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (19 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode19

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode20
local instance code20FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1,10,4,1040,1312,320,1408,512]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,4,0,8,16,32,64,0,128,0]
private def inputMasks : Fin 4 → ℕ := ![10,480,0,1360]
private def combinationMasks : Fin 11 → ℕ := ![0,0,0,1,0,0,0,0,2,0,10]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 20 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (20 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,4} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,4} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (20 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode20

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode21
local instance code21FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1025,1290,260,1040,1312,320,1408,512]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,4,0,8,16,32,64,0,128,0]
private def inputMasks : Fin 4 → ℕ := ![10,486,10,1375]
private def combinationMasks : Fin 11 → ℕ := ![0,0,0,1,0,0,0,0,2,0,11]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 21 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (21 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0,5} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0,5} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (21 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode21

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode22
local instance code22FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![9,10,4,1552,32,64,128,256]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,4,0,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![11,1536,1040,1088]
private def combinationMasks : Fin 11 → ℕ := ![0,0,0,1,0,0,0,0,0,6,4]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 22 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (22 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (22 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode22

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode23
local instance code23FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open BinaryElementary32FiniteCapacity
private def basisMasks : Fin 8 → ℕ := ![1545,522,516,1552,32,64,128,256]
private def coordinateMasks : Fin 11 → ℕ := ![1,2,4,0,8,16,32,64,128,0,0]
private def inputMasks : Fin 4 → ℕ := ![11,1542,1050,1103]
private def combinationMasks : Fin 11 → ℕ := ![0,0,0,1,0,0,0,0,0,7,5]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 11 8 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 8 11 coordinateMasks).mulVecLin
private theorem basis_left : ∀ i : Fin 8,coordinates (inclusion (Pi.single i 1))=Pi.single i 1 := by decide +kernel
private theorem left_inverse (v : Fin 8 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,basis_left,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 11 8 := ⟨inclusion,coordinates,left_inverse⟩
private def input (i : Fin 4) := binaryVectorOfMask 11 (inputMasks i)
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinationMasks j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 4,∀ j : Fin 11,
    binaryRowFunctional (input i) (Pi.single j 1)=hyperplaneInputFunctional 23 i (Pi.single j 1) := by decide +kernel
private abbrev H := binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical (23 : Fin 32)
private theorem allowed_test : ∀ i : Fin 16,
    (∀ j : Fin 11,BinaryElementary32DerivedHyperplaneOne.rowAction i (K.inclusion (Pi.single j 1))-
      K.inclusion (Pi.single j 1)∈H) → i∈({0} : Finset (Fin 16)) := by
  simp only [H,binaryFiveHyperplane,Submodule.mem_inf,LinearMap.mem_ker,BinaryCoordinateSpace.mem_iff]
  decide +kernel
private theorem allowed_card_le : (allowedWords H).card≤2 := by
  have hsub : allowedWords H⊆({0} : Finset (Fin 16)) := by
    intro i hi
    exact allowed_test i (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans (by decide +kernel)
theorem capacity_le : capacity H≤512 := by
  have hf := hyperplane_fixed_card_le_of_certificate (23 : Fin 32) chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  exact (Nat.mul_le_mul hf allowed_card_le).trans (by norm_num)
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplaneCode23

end

end
