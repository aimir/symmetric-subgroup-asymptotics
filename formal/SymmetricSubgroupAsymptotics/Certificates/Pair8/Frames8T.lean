module

public import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairFrames
public import SymmetricSubgroupAsymptotics.GroupTheory.FiniteCayleyMaps
public import SymmetricSubgroupAsymptotics.Binary.BinaryMenuCayleyT
section

@[expose] public section

/-! Shared actual physical pair frames for 8T1. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T1
abbrev Source := FiniteGroupRow 8
local instance : Group Source := BinaryMenuCayley8T1.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 8) : Equiv.Perm (Fin 4) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top1) else (if i.val < 3 then top2 else top3)) else (if i.val < 6 then (if i.val < 5 then top0 else top1) else (if i.val < 7 then top2 else top3)))
def images (j : Fin 1) : Equiv.Perm (Fin 4) :=
  top0
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T1.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T1.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T1.certificate.walk u.index
      (BinaryMenuCayley8T1.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 8, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T1.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T1.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T1.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T1.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T1

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T2. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T2
abbrev Source := FiniteGroupRow 8
local instance : Group Source := BinaryMenuCayley8T2.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,2,1,7,3,5,4,6] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,0,2,3,2,3,1] : Array (Fin 4))[x.val]!,
    (#[0,0,1,0,0,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 8) : Equiv.Perm (Fin 4) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top2 else top3) else (if i.val < 3 then top2 else top0)) else (if i.val < 6 then (if i.val < 5 then top1 else top0) else (if i.val < 7 then top1 else top3)))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top2 else top0)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T2.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T2.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T2.certificate.walk u.index
      (BinaryMenuCayley8T2.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 8, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T2.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T2.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T2.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T2.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T2

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T3. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T3
abbrev Source := FiniteGroupRow 8
local instance : Group Source := BinaryMenuCayley8T3.group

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
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 8) : Equiv.Perm (Fin 4) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top2 else top2) else (if i.val < 3 then top3 else top0)) else (if i.val < 6 then (if i.val < 5 then top1 else top1) else (if i.val < 7 then top0 else top3)))
def images (j : Fin 3) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top2 else (if j.val < 2 then top2 else top0))
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T3.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T3.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T3.certificate.walk u.index
      (BinaryMenuCayley8T3.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 8, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T3.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T3.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T3.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T3.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T3

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T4. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T4
abbrev Source := FiniteGroupRow 8
local instance : Group Source := BinaryMenuCayley8T4.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,3,1,4,2,5,6,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,0,1,2,3,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,1,1,1,0,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  invFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top4 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top5 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top6 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  invFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top7 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 8) : Equiv.Perm (Fin 4) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top1 else top2) else (if i.val < 3 then top4 else top0)) else (if i.val < 6 then (if i.val < 5 then top3 else top5) else (if i.val < 7 then top6 else top7)))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top1 else top6)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T4.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T4.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T4.certificate.walk u.index
      (BinaryMenuCayley8T4.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 8, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T4.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T4.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T4.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T4.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T4

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T5. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T5
abbrev Source := FiniteGroupRow 8
local instance : Group Source := BinaryMenuCayley8T5.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,2,1,7,3,5,4,6] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,0,2,3,2,3,1] : Array (Fin 4))[x.val]!,
    (#[0,0,1,0,0,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 8) : Equiv.Perm (Fin 4) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top2 else top3) else (if i.val < 3 then top2 else top0)) else (if i.val < 6 then (if i.val < 5 then top1 else top0) else (if i.val < 7 then top1 else top3)))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top2 else top0)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T5.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T5.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T5.certificate.walk u.index
      (BinaryMenuCayley8T5.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 8, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T5.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T5.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T5.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T5

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T6. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T6
abbrev Source := FiniteGroupRow 16
local instance : Group Source := BinaryMenuCayley8T6.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  invFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top4 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top5 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top6 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  invFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top7 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 16) : Equiv.Perm (Fin 4) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top1) else (if i.val < 3 then top2 else top3)) else (if i.val < 6 then (if i.val < 5 then top4 else top5) else (if i.val < 7 then top7 else top6))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top1 else top0) else (if i.val < 11 then top2 else top3)) else (if i.val < 14 then (if i.val < 13 then top4 else top5) else (if i.val < 15 then top6 else top7))))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top1 else top5)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T6.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T6.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T6.certificate.walk u.index
      (BinaryMenuCayley8T6.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 16, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T6.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T6.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T6.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T6.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T6

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T7. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T7
abbrev Source := FiniteGroupRow 16
local instance : Group Source := BinaryMenuCayley8T7.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 16) : Equiv.Perm (Fin 4) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top0) else (if i.val < 3 then top1 else top1)) else (if i.val < 6 then (if i.val < 5 then top2 else top2) else (if i.val < 7 then top3 else top3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top0 else top0) else (if i.val < 11 then top1 else top1)) else (if i.val < 14 then (if i.val < 13 then top2 else top2) else (if i.val < 15 then top3 else top3))))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top0 else top3)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T7.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T7.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T7.certificate.walk u.index
      (BinaryMenuCayley8T7.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 16, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T7.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T7.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T7.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T7.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T7

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T8. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T8
abbrev Source := FiniteGroupRow 16
local instance : Group Source := BinaryMenuCayley8T8.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  invFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top4 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top5 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top6 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  invFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top7 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 16) : Equiv.Perm (Fin 4) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top1) else (if i.val < 3 then top2 else top3)) else (if i.val < 6 then (if i.val < 5 then top4 else top5) else (if i.val < 7 then top6 else top7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top0 else top1) else (if i.val < 11 then top3 else top2)) else (if i.val < 14 then (if i.val < 13 then top5 else top4) else (if i.val < 15 then top6 else top7))))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top1 else top6)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T8.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T8.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T8.certificate.walk u.index
      (BinaryMenuCayley8T8.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 16, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T8.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T8.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T8.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T8.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T8

end
end

end

section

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

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T10. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T10
abbrev Source := FiniteGroupRow 16
local instance : Group Source := BinaryMenuCayley8T10.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,2,1,7,3,5,4,6] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,0,2,3,2,3,1] : Array (Fin 4))[x.val]!,
    (#[0,0,1,0,0,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,1,2,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,1,2,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,0,3,1] : Array (Fin 4))[x.val]!
  invFun x := (#[1,3,0,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top4 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,3,0,2] : Array (Fin 4))[x.val]!
  invFun x := (#[2,0,3,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top5 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top6 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,2,1,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,2,1,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top7 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 16) : Equiv.Perm (Fin 4) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top5 else top3) else (if i.val < 3 then top1 else top7)) else (if i.val < 6 then (if i.val < 5 then top3 else top5) else (if i.val < 7 then top0 else top6))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top4 else top2) else (if i.val < 11 then top0 else top6)) else (if i.val < 14 then (if i.val < 13 then top2 else top4) else (if i.val < 15 then top1 else top7))))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top1 else top5)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T10.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T10.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T10.certificate.walk u.index
      (BinaryMenuCayley8T10.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 16, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T10.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T10.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T10.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T10

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T11. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T11
abbrev Source := FiniteGroupRow 16
local instance : Group Source := BinaryMenuCayley8T11.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 16) : Equiv.Perm (Fin 4) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top0) else (if i.val < 3 then top1 else top1)) else (if i.val < 6 then (if i.val < 5 then top2 else top2) else (if i.val < 7 then top3 else top3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top0 else top0) else (if i.val < 11 then top1 else top1)) else (if i.val < 14 then (if i.val < 13 then top2 else top2) else (if i.val < 15 then top3 else top3))))
def images (j : Fin 3) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top3 else (if j.val < 2 then top1 else top0))
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T11.certificate.next i j)=values i*images j := (by decide +kernel)
theorem identity_checked : values BinaryMenuCayley8T11.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T11.certificate.walk u.index
      (BinaryMenuCayley8T11.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 16, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T11.certificate.rows i) (frame p))).1=
      values i p.1 := (by decide +kernel)

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T11.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T11.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T11

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T15. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T15
abbrev Source := FiniteGroupRow 32
local instance : Group Source := BinaryMenuCayley8T15.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  invFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top4 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top5 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top6 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  invFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top7 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 32) : Equiv.Perm (Fin 4) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top1) else (if i.val < 3 then top0 else top1)) else (if i.val < 6 then (if i.val < 5 then top2 else top3) else (if i.val < 7 then top2 else top3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top4 else top5) else (if i.val < 11 then top4 else top5)) else (if i.val < 14 then (if i.val < 13 then top6 else top7) else (if i.val < 15 then top6 else top7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then top0 else top1) else (if i.val < 19 then top0 else top1)) else (if i.val < 22 then (if i.val < 21 then top2 else top3) else (if i.val < 23 then top2 else top3))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then top4 else top5) else (if i.val < 27 then top4 else top5)) else (if i.val < 30 then (if i.val < 29 then top6 else top7) else (if i.val < 31 then top6 else top7)))))
def images (j : Fin 3) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top1 else (if j.val < 2 then top7 else top5))
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T15.certificate.next i j)=values i*images j := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem identity_checked : values BinaryMenuCayley8T15.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T15.certificate.walk u.index
      (BinaryMenuCayley8T15.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 32, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T15.certificate.rows i) (frame p))).1=
      values i p.1 := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T15.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T15.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T15.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T15

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T16. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T16
abbrev Source := FiniteGroupRow 32
local instance : Group Source := BinaryMenuCayley8T16.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 32) : Equiv.Perm (Fin 4) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top0) else (if i.val < 3 then top0 else top0)) else (if i.val < 6 then (if i.val < 5 then top1 else top1) else (if i.val < 7 then top1 else top1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top2 else top2) else (if i.val < 11 then top2 else top2)) else (if i.val < 14 then (if i.val < 13 then top3 else top3) else (if i.val < 15 then top3 else top3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then top0 else top0) else (if i.val < 19 then top0 else top0)) else (if i.val < 22 then (if i.val < 21 then top1 else top1) else (if i.val < 23 then top1 else top1))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then top2 else top2) else (if i.val < 27 then top2 else top2)) else (if i.val < 30 then (if i.val < 29 then top3 else top3) else (if i.val < 31 then top3 else top3)))))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top3 else top0)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T16.certificate.next i j)=values i*images j := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem identity_checked : values BinaryMenuCayley8T16.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T16.certificate.walk u.index
      (BinaryMenuCayley8T16.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 32, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T16.certificate.rows i) (frame p))).1=
      values i p.1 := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T16.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T16.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T16.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T16

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T17. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T17
abbrev Source := FiniteGroupRow 32
local instance : Group Source := BinaryMenuCayley8T17.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,2,1,7,3,5,4,6] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,0,2,3,2,3,1] : Array (Fin 4))[x.val]!,
    (#[0,0,1,0,0,1,1,1] : Array (ZMod 2))[x.val]!)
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

def values (i : Fin 32) : Equiv.Perm (Fin 4) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top4 else top6) else (if i.val < 3 then top4 else top6)) else (if i.val < 6 then (if i.val < 5 then top5 else top7) else (if i.val < 7 then top5 else top7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top4 else top6) else (if i.val < 11 then top4 else top6)) else (if i.val < 14 then (if i.val < 13 then top0 else top2) else (if i.val < 15 then top0 else top2)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then top1 else top3) else (if i.val < 19 then top1 else top3)) else (if i.val < 22 then (if i.val < 21 then top0 else top2) else (if i.val < 23 then top0 else top2))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then top1 else top3) else (if i.val < 27 then top1 else top3)) else (if i.val < 30 then (if i.val < 29 then top5 else top7) else (if i.val < 31 then top5 else top7)))))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top6 else top0)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T17.certificate.next i j)=values i*images j := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem identity_checked : values BinaryMenuCayley8T17.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T17.certificate.walk u.index
      (BinaryMenuCayley8T17.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 32, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T17.certificate.rows i) (frame p))).1=
      values i p.1 := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T17.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T17.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T17.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T17

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T19. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T19
abbrev Source := FiniteGroupRow 32
local instance : Group Source := BinaryMenuCayley8T19.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,2,1,7,3,5,4,6] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,0,2,3,2,3,1] : Array (Fin 4))[x.val]!,
    (#[0,0,1,0,0,1,1,1] : Array (ZMod 2))[x.val]!)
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

def values (i : Fin 32) : Equiv.Perm (Fin 4) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top4 else top6) else (if i.val < 3 then top4 else top6)) else (if i.val < 6 then (if i.val < 5 then top5 else top7) else (if i.val < 7 then top5 else top7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top4 else top6) else (if i.val < 11 then top4 else top6)) else (if i.val < 14 then (if i.val < 13 then top0 else top2) else (if i.val < 15 then top0 else top2)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then top1 else top3) else (if i.val < 19 then top1 else top3)) else (if i.val < 22 then (if i.val < 21 then top0 else top2) else (if i.val < 23 then top0 else top2))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then top1 else top3) else (if i.val < 27 then top1 else top3)) else (if i.val < 30 then (if i.val < 29 then top5 else top7) else (if i.val < 31 then top5 else top7)))))
def images (j : Fin 4) : Equiv.Perm (Fin 4) :=
  (if j.val < 2 then (if j.val < 1 then top4 else top7) else (if j.val < 3 then top0 else top5))
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T19.certificate.next i j)=values i*images j := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem identity_checked : values BinaryMenuCayley8T19.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T19.certificate.walk u.index
      (BinaryMenuCayley8T19.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 32, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T19.certificate.rows i) (frame p))).1=
      values i p.1 := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T19.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T19.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T19.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T19

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T20. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T20
abbrev Source := FiniteGroupRow 32
local instance : Group Source := BinaryMenuCayley8T20.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 32) : Equiv.Perm (Fin 4) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top0) else (if i.val < 3 then top0 else top0)) else (if i.val < 6 then (if i.val < 5 then top1 else top1) else (if i.val < 7 then top1 else top1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top2 else top2) else (if i.val < 11 then top2 else top2)) else (if i.val < 14 then (if i.val < 13 then top3 else top3) else (if i.val < 15 then top3 else top3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then top0 else top0) else (if i.val < 19 then top0 else top0)) else (if i.val < 22 then (if i.val < 21 then top1 else top1) else (if i.val < 23 then top1 else top1))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then top2 else top2) else (if i.val < 27 then top2 else top2)) else (if i.val < 30 then (if i.val < 29 then top3 else top3) else (if i.val < 31 then top3 else top3)))))
def images (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top3 else top0)
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T20.certificate.next i j)=values i*images j := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem identity_checked : values BinaryMenuCayley8T20.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T20.certificate.walk u.index
      (BinaryMenuCayley8T20.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 32, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T20.certificate.rows i) (frame p))).1=
      values i p.1 := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T20.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T20.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T20.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T20

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T21. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T21
abbrev Source := FiniteGroupRow 32
local instance : Group Source := BinaryMenuCayley8T21.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 32) : Equiv.Perm (Fin 4) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top0) else (if i.val < 3 then top0 else top0)) else (if i.val < 6 then (if i.val < 5 then top1 else top1) else (if i.val < 7 then top1 else top1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top2 else top2) else (if i.val < 11 then top2 else top2)) else (if i.val < 14 then (if i.val < 13 then top3 else top3) else (if i.val < 15 then top3 else top3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then top0 else top0) else (if i.val < 19 then top0 else top0)) else (if i.val < 22 then (if i.val < 21 then top1 else top1) else (if i.val < 23 then top1 else top1))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then top2 else top2) else (if i.val < 27 then top2 else top2)) else (if i.val < 30 then (if i.val < 29 then top3 else top3) else (if i.val < 31 then top3 else top3)))))
def images (j : Fin 3) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top3 else (if j.val < 2 then top0 else top1))
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T21.certificate.next i j)=values i*images j := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem identity_checked : values BinaryMenuCayley8T21.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T21.certificate.walk u.index
      (BinaryMenuCayley8T21.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 32, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T21.certificate.rows i) (frame p))).1=
      values i p.1 := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T21.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T21.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T21.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T21

end
end

end

section

@[expose] public section

/-! Shared actual physical pair frames for 8T30. Generated from the
original frame and original source permutations. Kernel checks bind all
point actions; BinaryPairFrame proves the reversible actual flip chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPair8T30
abbrev Source := FiniteGroupRow 64
local instance : Group Source := BinaryMenuCayley8T30.group

namespace Frame0
def frame : Fin 4 × ZMod 2 ≃ Fin 8 where
  toFun p := (#[0,4,1,5,2,6,3,7] : Array (Fin 8))[2*p.1.val+p.2.val]!
  invFun x := ((#[0,1,2,3,0,1,2,3] : Array (Fin 4))[x.val]!,
    (#[0,0,0,0,1,1,1,1] : Array (ZMod 2))[x.val]!)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top1 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top2 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  invFun x := (#[2,3,0,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top3 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  invFun x := (#[0,3,2,1] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top4 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top5 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top6 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  invFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def top7 : Equiv.Perm (Fin 4) where
  toFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  invFun x := (#[0,1,2,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def values (i : Fin 64) : Equiv.Perm (Fin 4) :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then top0 else top0) else (if i.val < 3 then top1 else top1)) else (if i.val < 6 then (if i.val < 5 then top0 else top0) else (if i.val < 7 then top1 else top1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then top2 else top2) else (if i.val < 11 then top3 else top3)) else (if i.val < 14 then (if i.val < 13 then top2 else top2) else (if i.val < 15 then top3 else top3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then top4 else top4) else (if i.val < 19 then top5 else top5)) else (if i.val < 22 then (if i.val < 21 then top4 else top4) else (if i.val < 23 then top5 else top5))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then top6 else top6) else (if i.val < 27 then top7 else top7)) else (if i.val < 30 then (if i.val < 29 then top6 else top6) else (if i.val < 31 then top7 else top7))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then top0 else top0) else (if i.val < 35 then top1 else top1)) else (if i.val < 38 then (if i.val < 37 then top0 else top0) else (if i.val < 39 then top1 else top1))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then top2 else top2) else (if i.val < 43 then top3 else top3)) else (if i.val < 46 then (if i.val < 45 then top2 else top2) else (if i.val < 47 then top3 else top3)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then top4 else top4) else (if i.val < 51 then top5 else top5)) else (if i.val < 54 then (if i.val < 53 then top4 else top4) else (if i.val < 55 then top5 else top5))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then top6 else top6) else (if i.val < 59 then top7 else top7)) else (if i.val < 62 then (if i.val < 61 then top6 else top6) else (if i.val < 63 then top7 else top7))))))
def images (j : Fin 3) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then top7 else (if j.val < 2 then top6 else top1))
private theorem step_checked : ∀ i j,
    values (BinaryMenuCayley8T30.certificate.next i j)=values i*images j := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
theorem identity_checked : values BinaryMenuCayley8T30.certificate.identity=1 := by decide +kernel

def topHom : Source →* Equiv.Perm (Fin 4) where
  toFun u := values u.index
  map_one' := identity_checked
  map_mul' u v := by
    change values (BinaryMenuCayley8T30.certificate.walk u.index
      (BinaryMenuCayley8T30.certificate.words v.index))=values u.index*values v.index
    rw [EncodedCayleyCertificate.values_walk _ values images step_checked,
      ← EncodedCayleyCertificate.values_word _ values images step_checked identity_checked]

private theorem frame_checked : ∀ i : Fin 64, ∀ p : Fin 4 × ZMod 2,
    (frame.symm (finFunctionFinEquiv.symm (BinaryMenuCayley8T30.certificate.rows i) (frame p))).1=
      values i p.1 := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

/-- The exact original source, its exact pair action, and all original points. -/
def physicalFrame : BinaryPairFrame
    (Subgroup.closure (Set.range BinaryMenuCayley8T30.generators)) (Fin 4) :=
  BinaryPairFrame.ofEquiv BinaryMenuCayley8T30.originalEquiv topHom frame (by
    intro u p
    change (frame.symm (BinaryMenuCayley8T30.certificate.toCayley.elements u.index (frame p))).1=
      values u.index p.1
    rw [binaryPair_source_row_apply]
    exact frame_checked u.index p)

/-- The canonical binary chart retains the literal physical kernel. -/
def kernelChart : physicalFrame.top.ker ≃* Multiplicative physicalFrame.kernelSpace :=
  physicalFrame.kernelChart

end Frame0

end SymmetricSubgroupAsymptotics.BinaryPair8T30

end
end

end
