import SymmetricSubgroupAsymptotics.Binary.BinaryCoordinateFixedDisplacementCard
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularFullConstantSevenPlanes
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegular46FullConstantOuterCarriesData
import SymmetricSubgroupAsymptotics.Binary.BinarySplitRegular46FullConstantStabilizerData
import Mathlib.Data.Fintype.Pi
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode2
local instance planeCode2FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev V := Fin 16 → ZMod 2
abbrev K := BinarySplitRegular46FullConstantStabilizer.state
abbrev plane := BinaryRegularFullConstantSevenPlanes.plane (⟨1,by decide⟩ : Fin 7)
def action (i : Fin 6) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (BinaryRegular46FullConstantOuterCarries.generators i)).comp
      BinaryRegular46FullConstantOuterCarries.layerChange)
private def annMasks : Fin 14 → ℕ := ![65,66,132,72,144,160,256,512,1024,2048,4096,8192,16384,32768]
private def genIndex : Fin 8 → Fin 6 := ![0,0,0,1,3,3,3,4]
private def annIndex : Fin 8 → Fin 14 := ![0,1,4,0,0,1,3,0]
private def inputMasks : Fin 8 → ℕ := ![7,11,1,5,2160,1632,480,2720]
private def basisMasks : Fin 4 → ℕ := ![3600,3360,2880,1920]
private def coordinateMasks : Fin 12 → ℕ := ![0,0,0,0,1,2,4,8,0,0,0,0]
private def combinations : Fin 12 → ℕ := ![4,9,12,15,0,0,0,0,64,144,176,16]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 12 4 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 4 12 coordinateMasks).mulVecLin
private theorem chart_basis : ∀ j : Fin 4,coordinates (inclusion (Pi.single j 1))=Pi.single j 1 := by decide +kernel
private theorem chart_left (v : Fin 4 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by ext j;simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,chart_basis,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 12 4 := ⟨inclusion,coordinates,chart_left⟩
private def input (i : Fin 8) := binaryVectorOfMask 12 (inputMasks i)
private def ann (i : Fin 8) := binaryRowFunctional (binaryVectorOfMask 16 (annMasks (annIndex i)))
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinations j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 8,∀ j : Fin 12,
  binaryRowFunctional (input i) (Pi.single j 1)=
    ((ann i).comp ((action (genIndex i)-LinearMap.id).comp K.inclusion)) (Pi.single j 1) := by decide +kernel
private theorem ann_kill_basis : ∀ i : Fin 8,∀ j : Fin 2,
  ann i (plane.inclusion (Pi.single j 1))=0 := by decide +kernel
theorem fixed_card_le : Nat.card (binaryCoordinateFixedDisplacements K action plane.space)≤16 := by
  apply binaryCoordinateFixedDisplacements_card_le_of_certificate K action plane.space ann genIndex chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  intro i v hv
  have hle : plane.space≤(ann i).ker := plane.le_of_basis_mem (ann i).ker (fun j => ann_kill_basis i j)
  exact hle hv
private def candidateImages : Fin 2 → Fin 16 → Fin 16 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]]
private theorem candidate_inv : ∀ i j,candidateImages i (candidateImages i j)=j := by decide +kernel
def candidate (i : Fin 2) : Equiv.Perm (Fin 16) := {toFun:=candidateImages i,invFun:=candidateImages i,left_inv:=candidate_inv i,right_inv:=candidate_inv i}
def candidateAction (i : Fin 2) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (candidate i)).comp BinaryRegular46FullConstantOuterCarries.layerChange)
private theorem allowed_test : ∀ i : Fin 2,
    (∀ j : Fin 12,candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space) → i=0 := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel
theorem allowed_card_le : Nat.card {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space}≤1 := by
  have hs : Subsingleton {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} := ⟨fun a b => Subtype.ext ((allowed_test a.val a.property).trans (allowed_test b.val b.property).symm)⟩
  letI := hs
  have hc := Nat.card_le_card_of_injective
    (fun _ : {i : Fin 2 // ∀ j : Fin 12,
      candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} => (() : Unit))
    (fun a b _ => Subsingleton.elim a b)
  simpa only [Nat.card_unique] using! hc
end SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode2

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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode3
local instance planeCode3FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev V := Fin 16 → ZMod 2
abbrev K := BinarySplitRegular46FullConstantStabilizer.state
abbrev plane := BinaryRegularFullConstantSevenPlanes.plane (⟨2,by decide⟩ : Fin 7)
def action (i : Fin 6) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (BinaryRegular46FullConstantOuterCarries.generators i)).comp
      BinaryRegular46FullConstantOuterCarries.layerChange)
private def annMasks : Fin 14 → ℕ := ![33,34,132,136,48,192,256,512,1024,2048,4096,8192,16384,32768]
private def genIndex : Fin 8 → Fin 6 := ![0,0,0,1,3,3,3,4]
private def annIndex : Fin 8 → Fin 14 := ![0,1,3,3,0,1,3,0]
private def inputMasks : Fin 8 → ℕ := ![7,11,1,14,2160,1632,2448,2880]
private def basisMasks : Fin 4 → ℕ := ![3600,3360,2880,1920]
private def coordinateMasks : Fin 12 → ℕ := ![0,0,0,0,1,2,4,8,0,0,0,0]
private def combinations : Fin 12 → ℕ := ![4,11,14,13,0,0,0,0,80,192,224,16]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 12 4 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 4 12 coordinateMasks).mulVecLin
private theorem chart_basis : ∀ j : Fin 4,coordinates (inclusion (Pi.single j 1))=Pi.single j 1 := by decide +kernel
private theorem chart_left (v : Fin 4 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by ext j;simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,chart_basis,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 12 4 := ⟨inclusion,coordinates,chart_left⟩
private def input (i : Fin 8) := binaryVectorOfMask 12 (inputMasks i)
private def ann (i : Fin 8) := binaryRowFunctional (binaryVectorOfMask 16 (annMasks (annIndex i)))
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinations j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 8,∀ j : Fin 12,
  binaryRowFunctional (input i) (Pi.single j 1)=
    ((ann i).comp ((action (genIndex i)-LinearMap.id).comp K.inclusion)) (Pi.single j 1) := by decide +kernel
private theorem ann_kill_basis : ∀ i : Fin 8,∀ j : Fin 2,
  ann i (plane.inclusion (Pi.single j 1))=0 := by decide +kernel
theorem fixed_card_le : Nat.card (binaryCoordinateFixedDisplacements K action plane.space)≤16 := by
  apply binaryCoordinateFixedDisplacements_card_le_of_certificate K action plane.space ann genIndex chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  intro i v hv
  have hle : plane.space≤(ann i).ker := plane.le_of_basis_mem (ann i).ker (fun j => ann_kill_basis i j)
  exact hle hv
private def candidateImages : Fin 2 → Fin 16 → Fin 16 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]]
private theorem candidate_inv : ∀ i j,candidateImages i (candidateImages i j)=j := by decide +kernel
def candidate (i : Fin 2) : Equiv.Perm (Fin 16) := {toFun:=candidateImages i,invFun:=candidateImages i,left_inv:=candidate_inv i,right_inv:=candidate_inv i}
def candidateAction (i : Fin 2) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (candidate i)).comp BinaryRegular46FullConstantOuterCarries.layerChange)
private theorem allowed_test : ∀ i : Fin 2,
    (∀ j : Fin 12,candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space) → i=0 := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel
theorem allowed_card_le : Nat.card {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space}≤1 := by
  have hs : Subsingleton {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} := ⟨fun a b => Subtype.ext ((allowed_test a.val a.property).trans (allowed_test b.val b.property).symm)⟩
  letI := hs
  have hc := Nat.card_le_card_of_injective
    (fun _ : {i : Fin 2 // ∀ j : Fin 12,
      candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} => (() : Unit))
    (fun a b _ => Subsingleton.elim a b)
  simpa only [Nat.card_unique] using! hc
end SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode3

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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode4
local instance planeCode4FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev V := Fin 16 → ZMod 2
abbrev K := BinarySplitRegular46FullConstantStabilizer.state
abbrev plane := BinaryRegularFullConstantSevenPlanes.plane (⟨3,by decide⟩ : Fin 7)
def action (i : Fin 6) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (BinaryRegular46FullConstantOuterCarries.generators i)).comp
      BinaryRegular46FullConstantOuterCarries.layerChange)
private def annMasks : Fin 14 → ℕ := ![33,130,36,40,144,192,256,512,1024,2048,4096,8192,16384,32768]
private def genIndex : Fin 8 → Fin 6 := ![0,0,0,1,3,3,3,4]
private def annIndex : Fin 8 → Fin 14 := ![0,1,4,3,0,1,3,0]
private def inputMasks : Fin 8 → ℕ := ![7,10,1,14,2160,3600,480,2880]
private def basisMasks : Fin 4 → ℕ := ![3600,3360,2880,1920]
private def coordinateMasks : Fin 12 → ℕ := ![0,0,0,0,1,2,4,8,0,0,0,0]
private def combinations : Fin 12 → ℕ := ![4,15,10,13,0,0,0,0,64,208,224,16]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 12 4 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 4 12 coordinateMasks).mulVecLin
private theorem chart_basis : ∀ j : Fin 4,coordinates (inclusion (Pi.single j 1))=Pi.single j 1 := by decide +kernel
private theorem chart_left (v : Fin 4 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by ext j;simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,chart_basis,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 12 4 := ⟨inclusion,coordinates,chart_left⟩
private def input (i : Fin 8) := binaryVectorOfMask 12 (inputMasks i)
private def ann (i : Fin 8) := binaryRowFunctional (binaryVectorOfMask 16 (annMasks (annIndex i)))
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinations j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 8,∀ j : Fin 12,
  binaryRowFunctional (input i) (Pi.single j 1)=
    ((ann i).comp ((action (genIndex i)-LinearMap.id).comp K.inclusion)) (Pi.single j 1) := by decide +kernel
private theorem ann_kill_basis : ∀ i : Fin 8,∀ j : Fin 2,
  ann i (plane.inclusion (Pi.single j 1))=0 := by decide +kernel
theorem fixed_card_le : Nat.card (binaryCoordinateFixedDisplacements K action plane.space)≤16 := by
  apply binaryCoordinateFixedDisplacements_card_le_of_certificate K action plane.space ann genIndex chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  intro i v hv
  have hle : plane.space≤(ann i).ker := plane.le_of_basis_mem (ann i).ker (fun j => ann_kill_basis i j)
  exact hle hv
private def candidateImages : Fin 2 → Fin 16 → Fin 16 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]]
private theorem candidate_inv : ∀ i j,candidateImages i (candidateImages i j)=j := by decide +kernel
def candidate (i : Fin 2) : Equiv.Perm (Fin 16) := {toFun:=candidateImages i,invFun:=candidateImages i,left_inv:=candidate_inv i,right_inv:=candidate_inv i}
def candidateAction (i : Fin 2) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (candidate i)).comp BinaryRegular46FullConstantOuterCarries.layerChange)
private theorem allowed_test : ∀ i : Fin 2,
    (∀ j : Fin 12,candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space) → i=0 := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel
theorem allowed_card_le : Nat.card {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space}≤1 := by
  have hs : Subsingleton {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} := ⟨fun a b => Subtype.ext ((allowed_test a.val a.property).trans (allowed_test b.val b.property).symm)⟩
  letI := hs
  have hc := Nat.card_le_card_of_injective
    (fun _ : {i : Fin 2 // ∀ j : Fin 12,
      candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} => (() : Unit))
    (fun a b _ => Subsingleton.elim a b)
  simpa only [Nat.card_unique] using! hc
end SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode4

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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode5
local instance planeCode5FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev V := Fin 16 → ZMod 2
abbrev K := BinarySplitRegular46FullConstantStabilizer.state
abbrev plane := BinaryRegularFullConstantSevenPlanes.plane (⟨4,by decide⟩ : Fin 7)
def action (i : Fin 6) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (BinaryRegular46FullConstantOuterCarries.generators i)).comp
      BinaryRegular46FullConstantOuterCarries.layerChange)
private def annMasks : Fin 14 → ℕ := ![65,130,68,136,80,160,256,512,1024,2048,4096,8192,16384,32768]
private def genIndex : Fin 8 → Fin 6 := ![0,0,0,1,3,3,3,4]
private def annIndex : Fin 8 → Fin 14 := ![0,1,3,0,0,1,3,0]
private def inputMasks : Fin 8 → ℕ := ![7,10,1,5,2160,3600,2448,2720]
private def basisMasks : Fin 4 → ℕ := ![3600,3360,2880,1920]
private def coordinateMasks : Fin 12 → ℕ := ![0,0,0,0,1,2,4,8,0,0,0,0]
private def combinations : Fin 12 → ℕ := ![4,9,12,11,0,0,0,0,80,144,160,16]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 12 4 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 4 12 coordinateMasks).mulVecLin
private theorem chart_basis : ∀ j : Fin 4,coordinates (inclusion (Pi.single j 1))=Pi.single j 1 := by decide +kernel
private theorem chart_left (v : Fin 4 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by ext j;simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,chart_basis,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 12 4 := ⟨inclusion,coordinates,chart_left⟩
private def input (i : Fin 8) := binaryVectorOfMask 12 (inputMasks i)
private def ann (i : Fin 8) := binaryRowFunctional (binaryVectorOfMask 16 (annMasks (annIndex i)))
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinations j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 8,∀ j : Fin 12,
  binaryRowFunctional (input i) (Pi.single j 1)=
    ((ann i).comp ((action (genIndex i)-LinearMap.id).comp K.inclusion)) (Pi.single j 1) := by decide +kernel
private theorem ann_kill_basis : ∀ i : Fin 8,∀ j : Fin 2,
  ann i (plane.inclusion (Pi.single j 1))=0 := by decide +kernel
theorem fixed_card_le : Nat.card (binaryCoordinateFixedDisplacements K action plane.space)≤16 := by
  apply binaryCoordinateFixedDisplacements_card_le_of_certificate K action plane.space ann genIndex chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  intro i v hv
  have hle : plane.space≤(ann i).ker := plane.le_of_basis_mem (ann i).ker (fun j => ann_kill_basis i j)
  exact hle hv
private def candidateImages : Fin 2 → Fin 16 → Fin 16 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]]
private theorem candidate_inv : ∀ i j,candidateImages i (candidateImages i j)=j := by decide +kernel
def candidate (i : Fin 2) : Equiv.Perm (Fin 16) := {toFun:=candidateImages i,invFun:=candidateImages i,left_inv:=candidate_inv i,right_inv:=candidate_inv i}
def candidateAction (i : Fin 2) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (candidate i)).comp BinaryRegular46FullConstantOuterCarries.layerChange)
private theorem allowed_test : ∀ i : Fin 2,
    (∀ j : Fin 12,candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space) → i=0 := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel
theorem allowed_card_le : Nat.card {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space}≤1 := by
  have hs : Subsingleton {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} := ⟨fun a b => Subtype.ext ((allowed_test a.val a.property).trans (allowed_test b.val b.property).symm)⟩
  letI := hs
  have hc := Nat.card_le_card_of_injective
    (fun _ : {i : Fin 2 // ∀ j : Fin 12,
      candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} => (() : Unit))
    (fun a b _ => Subsingleton.elim a b)
  simpa only [Nat.card_unique] using! hc
end SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode5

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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode6
local instance planeCode6FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev V := Fin 16 → ZMod 2
abbrev K := BinarySplitRegular46FullConstantStabilizer.state
abbrev plane := BinaryRegularFullConstantSevenPlanes.plane (⟨5,by decide⟩ : Fin 7)
def action (i : Fin 6) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (BinaryRegular46FullConstantOuterCarries.generators i)).comp
      BinaryRegular46FullConstantOuterCarries.layerChange)
private def annMasks : Fin 14 → ℕ := ![129,66,68,136,144,96,256,512,1024,2048,4096,8192,16384,32768]
private def genIndex : Fin 8 → Fin 6 := ![0,0,0,1,3,3,4,4]
private def annIndex : Fin 8 → Fin 14 := ![0,1,3,1,1,3,0,1]
private def inputMasks : Fin 8 → ℕ := ![6,11,1,9,1632,2448,3600,1200]
private def basisMasks : Fin 4 → ℕ := ![3600,3360,2880,1920]
private def coordinateMasks : Fin 12 → ℕ := ![0,0,0,0,1,2,4,8,0,0,0,0]
private def combinations : Fin 12 → ℕ := ![4,10,11,12,0,0,0,0,112,144,128,80]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 12 4 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 4 12 coordinateMasks).mulVecLin
private theorem chart_basis : ∀ j : Fin 4,coordinates (inclusion (Pi.single j 1))=Pi.single j 1 := by decide +kernel
private theorem chart_left (v : Fin 4 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by ext j;simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,chart_basis,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 12 4 := ⟨inclusion,coordinates,chart_left⟩
private def input (i : Fin 8) := binaryVectorOfMask 12 (inputMasks i)
private def ann (i : Fin 8) := binaryRowFunctional (binaryVectorOfMask 16 (annMasks (annIndex i)))
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinations j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 8,∀ j : Fin 12,
  binaryRowFunctional (input i) (Pi.single j 1)=
    ((ann i).comp ((action (genIndex i)-LinearMap.id).comp K.inclusion)) (Pi.single j 1) := by decide +kernel
private theorem ann_kill_basis : ∀ i : Fin 8,∀ j : Fin 2,
  ann i (plane.inclusion (Pi.single j 1))=0 := by decide +kernel
theorem fixed_card_le : Nat.card (binaryCoordinateFixedDisplacements K action plane.space)≤16 := by
  apply binaryCoordinateFixedDisplacements_card_le_of_certificate K action plane.space ann genIndex chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  intro i v hv
  have hle : plane.space≤(ann i).ker := plane.le_of_basis_mem (ann i).ker (fun j => ann_kill_basis i j)
  exact hle hv
private def candidateImages : Fin 2 → Fin 16 → Fin 16 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]]
private theorem candidate_inv : ∀ i j,candidateImages i (candidateImages i j)=j := by decide +kernel
def candidate (i : Fin 2) : Equiv.Perm (Fin 16) := {toFun:=candidateImages i,invFun:=candidateImages i,left_inv:=candidate_inv i,right_inv:=candidate_inv i}
def candidateAction (i : Fin 2) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (candidate i)).comp BinaryRegular46FullConstantOuterCarries.layerChange)
private theorem allowed_test : ∀ i : Fin 2,
    (∀ j : Fin 12,candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space) → i=0 := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel
theorem allowed_card_le : Nat.card {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space}≤1 := by
  have hs : Subsingleton {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} := ⟨fun a b => Subtype.ext ((allowed_test a.val a.property).trans (allowed_test b.val b.property).symm)⟩
  letI := hs
  have hc := Nat.card_le_card_of_injective
    (fun _ : {i : Fin 2 // ∀ j : Fin 12,
      candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} => (() : Unit))
    (fun a b _ => Subsingleton.elim a b)
  simpa only [Nat.card_unique] using! hc
end SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode6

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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode7
local instance planeCode7FactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev V := Fin 16 → ZMod 2
abbrev K := BinarySplitRegular46FullConstantStabilizer.state
abbrev plane := BinaryRegularFullConstantSevenPlanes.plane (⟨6,by decide⟩ : Fin 7)
def action (i : Fin 6) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (BinaryRegular46FullConstantOuterCarries.generators i)).comp
      BinaryRegular46FullConstantOuterCarries.layerChange)
private def annMasks : Fin 14 → ℕ := ![129,18,20,24,160,192,256,512,1024,2048,4096,8192,16384,32768]
private def genIndex : Fin 8 → Fin 6 := ![0,0,0,1,3,3,4,4]
private def annIndex : Fin 8 → Fin 14 := ![0,1,4,3,1,4,0,1]
private def inputMasks : Fin 8 → ℕ := ![6,11,1,14,1920,2160,3600,1200]
private def basisMasks : Fin 4 → ℕ := ![3600,3360,2880,1920]
private def coordinateMasks : Fin 12 → ℕ := ![0,0,0,0,1,2,4,8,0,0,0,0]
private def combinations : Fin 12 → ℕ := ![4,15,14,9,0,0,0,0,112,224,128,32]
private def inclusion := (binaryRectangularMatrixOfColumnMasks 12 4 basisMasks).mulVecLin
private def coordinates := (binaryRectangularMatrixOfColumnMasks 4 12 coordinateMasks).mulVecLin
private theorem chart_basis : ∀ j : Fin 4,coordinates (inclusion (Pi.single j 1))=Pi.single j 1 := by decide +kernel
private theorem chart_left (v : Fin 4 → ZMod 2) : coordinates (inclusion v)=v := by
  have he : coordinates.comp inclusion=LinearMap.id := by
    apply LinearMap.pi_ext
    intro i c
    have hs : Pi.single i c=c • Pi.single i (1 : ZMod 2) := by ext j;simp [Pi.single_apply,mul_ite]
    simp only [LinearMap.comp_apply,hs,map_smul,chart_basis,LinearMap.id_apply]
  exact DFunLike.congr_fun he v
private def chart : BinaryCoordinateSpace 12 4 := ⟨inclusion,coordinates,chart_left⟩
private def input (i : Fin 8) := binaryVectorOfMask 12 (inputMasks i)
private def ann (i : Fin 8) := binaryRowFunctional (binaryVectorOfMask 16 (annMasks (annIndex i)))
private def rowCertificate : BinaryLinearConstraintCertificate input (binaryCoordinateDefectRows chart) where
  support j := Finset.univ.filter fun i => (combinations j).testBit i.val
  target_eq := by decide +kernel
private theorem input_basis : ∀ i : Fin 8,∀ j : Fin 12,
  binaryRowFunctional (input i) (Pi.single j 1)=
    ((ann i).comp ((action (genIndex i)-LinearMap.id).comp K.inclusion)) (Pi.single j 1) := by decide +kernel
private theorem ann_kill_basis : ∀ i : Fin 8,∀ j : Fin 2,
  ann i (plane.inclusion (Pi.single j 1))=0 := by decide +kernel
theorem fixed_card_le : Nat.card (binaryCoordinateFixedDisplacements K action plane.space)≤16 := by
  apply binaryCoordinateFixedDisplacements_card_le_of_certificate K action plane.space ann genIndex chart input rowCertificate
    (fun i => binaryLinearFunctional_ext_basis (input_basis i))
  intro i v hv
  have hle : plane.space≤(ann i).ker := plane.le_of_basis_mem (ann i).ker (fun j => ann_kill_basis i j)
  exact hle hv
private def candidateImages : Fin 2 → Fin 16 → Fin 16 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]]
private theorem candidate_inv : ∀ i j,candidateImages i (candidateImages i j)=j := by decide +kernel
def candidate (i : Fin 2) : Equiv.Perm (Fin 16) := {toFun:=candidateImages i,invFun:=candidateImages i,left_inv:=candidate_inv i,right_inv:=candidate_inv i}
def candidateAction (i : Fin 2) : V →ₗ[ZMod 2] V :=
  BinaryRegular46FullConstantOuterCarries.layerChange.comp
    (((binaryPermutationRepresentation 16) (candidate i)).comp BinaryRegular46FullConstantOuterCarries.layerChange)
private theorem allowed_test : ∀ i : Fin 2,
    (∀ j : Fin 12,candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space) → i=0 := by
  simp only [BinaryCoordinateSpace.mem_iff]
  decide +kernel
theorem allowed_card_le : Nat.card {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space}≤1 := by
  have hs : Subsingleton {i : Fin 2 // ∀ j : Fin 12,
    candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} := ⟨fun a b => Subtype.ext ((allowed_test a.val a.property).trans (allowed_test b.val b.property).symm)⟩
  letI := hs
  have hc := Nat.card_le_card_of_injective
    (fun _ : {i : Fin 2 // ∀ j : Fin 12,
      candidateAction i (K.inclusion (Pi.single j 1))-K.inclusion (Pi.single j 1)∈plane.space} => (() : Unit))
    (fun a b _ => Subsingleton.elim a b)
  simpa only [Nat.card_unique] using! hc
end SymmetricSubgroupAsymptotics.BinaryRegularFullConstantPlaneCode7

end

end
