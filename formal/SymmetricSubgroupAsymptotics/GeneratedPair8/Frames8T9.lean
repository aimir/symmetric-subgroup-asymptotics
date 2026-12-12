module

public import SymmetricSubgroupAsymptotics.BinaryPairFrames
public import SymmetricSubgroupAsymptotics.FiniteCayleyMaps
public import SymmetricSubgroupAsymptotics.BinaryMenuCayley8T9

@[expose] public section

/-! Shared actual physical pair frames for 8T9. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T9
abbrev Source := FiniteGroupRow 16
local instance : Group Source := BinaryMenuCayley8T9.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,1,2,7,3,6,4,5] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,0,1,2,3,3,2,1] : Array (Fin 4))[x.val]!,
    (#[0,1,0,0,0,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top4 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top5 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top6 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top7 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 16) : Equiv.Perm (Fin 4) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top4 else top6) else (if i.val < 3 then top6 else top4)) else (if i.val < 6 then (if i.val < 5 then top7 else top5) else (if i.val < 7 then top2 else top0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top3 else top1) else (if i.val < 11 then top3 else top1)) else (if i.val < 14 then (if i.val < 13 then top2 else top0) else (if i.val < 15 then top5 else top7))))
def images (j : Fin 4) : Equiv.Perm (Fin 4) :=
  (if j.val < 2 then (if j.val < 1 then top4 else top4) else (if j.val < 3 then top0 else top5))
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T9.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T9.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T9.certificate.walk u.index
      (BinaryMenuCayley8T9.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 16, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T9.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T9.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T9.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T9
