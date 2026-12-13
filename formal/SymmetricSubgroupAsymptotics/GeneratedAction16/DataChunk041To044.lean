module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Basic
section

@[expose] public section

/-! Original degree-16 generator tuples at common-family indices
1312 through 1343. Only literal permutations and
their finite inverse checks are defined here; no registry claim is made. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionData16

def node1600Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,7,6,12,13,2,3,8,9,15,14,5,4,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,6,7,13,12,3,2,8,9,14,15,4,5,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1600Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,13,12,7,6,1,0,10,11,4,5,15,14,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,0,1,10,11,5,4,14,15,8,9,3,2,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1600Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,14,15,13,12,11,10,8,9,6,7,4,5,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,14,15,12,13,10,11,8,9,7,6,5,4,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1600Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1600Generator0 else (if j.val < 2 then node1600Generator1 else node1600Generator2))

def node1601Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,10,11,8,9,14,15,6,7,0,1,2,3,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,12,13,15,14,8,9,4,5,2,3,0,1,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1601Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,5,4,2,3,1,0,9,8,14,15,13,12,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,4,5,3,2,1,0,9,8,14,15,13,12,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1601Generators (j : Fin 2) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1601Generator0 else node1601Generator1)

def node1602Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,12,13,15,14,1,0,2,3,5,4,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,13,12,14,15,1,0,3,2,4,5,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1602Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,13,12,2,3,4,5,15,14,1,0,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,6,7,8,9,14,15,0,1,2,3,5,4,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1602Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,15,14,1,0,8,9,7,6,12,13,11,10,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,14,15,1,0,9,8,6,7,13,12,10,11,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1602Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1602Generator0 else (if j.val < 2 then node1602Generator1 else node1602Generator2))

def node1603Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,11,10,9,8,15,14,3,2,5,4,7,6,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,9,8,11,10,13,12,5,4,3,2,1,0,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1603Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,2,3,4,5,6,7,10,11,12,13,14,15,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,2,3,4,5,6,7,14,15,8,9,10,11,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1603Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,1,0,7,6,5,4,14,15,13,12,10,11,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,0,1,7,6,5,4,14,15,12,13,11,10,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1603Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1603Generator0 else (if j.val < 2 then node1603Generator1 else node1603Generator2))

def node1604Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,14,15,9,8,2,3,13,12,7,6,1,0,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,6,7,0,1,11,10,5,4,15,14,9,8,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1604Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,3,2,12,13,6,7,0,1,10,11,4,5,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,3,2,12,13,6,7,0,1,10,11,4,5,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1604Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,5,4,7,6,8,9,11,10,13,12,15,14,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,1,0,3,2,5,4,6,7,9,8,11,10,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1604Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1604Generator0 else (if j.val < 2 then node1604Generator1 else node1604Generator2))

def node1605Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1605Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1605Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,3,2,0,1,6,7,12,13,10,11,9,8,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,3,2,0,1,6,7,13,12,10,11,8,9,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1605Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,2,3,1,0,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,4,5,3,2,0,1,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1605Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,12,13,14,15,3,2,1,0,6,7,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,15,14,12,13,1,0,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1605Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1605Generator0 else node1605Generator1) else (if j.val < 3 then node1605Generator2 else (if j.val < 4 then node1605Generator3 else node1605Generator4)))

def node1606Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,14,15,0,1,7,6,8,9,11,10,13,12,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,15,14,0,1,7,6,8,9,11,10,13,12,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1606Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,7,6,9,8,15,14,0,1,3,2,5,4,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,11,10,13,12,3,2,5,4,14,15,1,0,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1606Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,14,15,0,1,13,12,6,7,8,9,10,11,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,14,15,0,1,8,9,10,11,12,13,7,6,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1606Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1606Generator0 else (if j.val < 2 then node1606Generator1 else node1606Generator2))

def node1607Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,3,2,1,0,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,5,4,3,2,0,1,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1607Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,14,15,13,12,11,10,6,7,4,5,2,3,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,12,13,10,11,8,9,0,1,7,6,5,4,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1607Generators (j : Fin 2) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1607Generator0 else node1607Generator1)

def node1608Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,13,12,7,6,9,8,11,10,5,4,14,15,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,0,1,11,10,5,4,7,6,9,8,3,2,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1608Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,6,7,1,0,10,11,4,5,15,14,8,9,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,15,14,8,9,2,3,12,13,6,7,0,1,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1608Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,0,1,10,11,4,5,7,6,8,9,2,3,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,12,13,6,7,9,8,10,11,4,5,15,14,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1608Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1608Generator0 else (if j.val < 2 then node1608Generator1 else node1608Generator2))

def node1609Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1609Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,3,2,1,0,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,3,2,0,1,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1609Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1609Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,12,13,14,15,3,2,1,0,6,7,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,15,14,12,13,1,0,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1609Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1609Generator0 else node1609Generator1) else (if j.val < 3 then node1609Generator2 else node1609Generator3))

def node1610Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,8,9,11,10,4,5,7,6,1,0,3,2,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,13,12,6,7,9,8,2,3,5,4,14,15,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1610Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,7,6,9,8,2,3,5,4,15,14,1,0,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,6,7,9,8,3,2,5,4,14,15,0,1,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1610Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,6,7,8,9,2,3,5,4,14,15,1,0,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,6,7,9,8,2,3,4,5,15,14,0,1,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1610Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1610Generator0 else (if j.val < 2 then node1610Generator1 else node1610Generator2))

def node1611Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,11,10,13,12,15,14,7,6,4,5,3,2,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,13,12,10,11,9,8,0,1,3,2,5,4,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1611Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,13,12,14,15,9,8,2,3,5,4,6,7,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,8,9,11,10,12,13,7,6,0,1,3,2,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1611Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,5,4,7,6,0,1,10,11,12,13,14,15,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,1,0,3,2,5,4,15,14,8,9,10,11,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1611Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1611Generator0 else (if j.val < 2 then node1611Generator1 else node1611Generator2))

def node1612Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,7,6,4,5,2,3,10,11,9,8,14,15,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,6,7,4,5,3,2,11,10,8,9,14,15,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1612Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,14,15,12,13,11,10,7,6,0,1,3,2,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,13,12,15,14,9,8,0,1,7,6,4,5,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1612Generators (j : Fin 2) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1612Generator0 else node1612Generator1)

def node1613Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,13,12,15,14,9,8,1,0,7,6,5,4,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,14,15,13,12,11,10,7,6,0,1,3,2,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1613Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,9,8,10,11,12,13,7,6,5,4,2,3,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,12,13,11,10,9,8,3,2,4,5,6,7,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1613Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,12,13,15,14,9,8,2,3,1,0,6,7,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,8,9,14,15,12,13,7,6,1,0,2,3,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1613Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1613Generator0 else (if j.val < 2 then node1613Generator1 else node1613Generator2))

def node1614Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,15,14,11,10,12,13,6,7,8,9,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,1,0,2,3,10,11,12,13,7,6,8,9,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1614Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,6,7,9,8,2,3,4,5,15,14,1,0,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,6,7,8,9,2,3,5,4,15,14,0,1,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1614Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,5,4,8,9,11,10,13,12,6,7,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,5,4,12,13,6,7,9,8,11,10,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1614Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1614Generator0 else (if j.val < 2 then node1614Generator1 else node1614Generator2))

def node1615Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,12,13,10,11,9,8,2,3,5,4,7,6,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,8,9,11,10,13,12,7,6,4,5,2,3,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1615Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,12,13,14,15,7,6,5,4,3,2,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,13,12,11,10,9,8,0,1,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1615Generators (j : Fin 2) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1615Generator0 else node1615Generator1)

def node1616Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1616Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,15,14,8,9,10,11,12,13,6,7,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,1,0,2,3,12,13,6,7,8,9,10,11,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1616Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,3,2,13,12,6,7,0,1,10,11,4,5,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,3,2,12,13,6,7,0,1,10,11,5,4,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1616Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1616Generator0 else (if j.val < 2 then node1616Generator1 else node1616Generator2))

def node1617Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1617Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,0,1,6,7,5,4,11,10,9,8,14,15,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,0,1,7,6,4,5,11,10,9,8,15,14,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1617Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,3,2,0,1,6,7,12,13,10,11,9,8,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,3,2,0,1,6,7,13,12,10,11,8,9,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1617Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,2,3,1,0,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,4,5,3,2,0,1,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1617Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,12,13,14,15,3,2,1,0,6,7,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,15,14,12,13,0,1,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1617Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1617Generator0 else node1617Generator1) else (if j.val < 3 then node1617Generator2 else (if j.val < 4 then node1617Generator3 else node1617Generator4)))

def node1618Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,3,2,0,1,6,7,14,15,13,12,11,10,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,3,2,1,0,6,7,15,14,13,12,11,10,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1618Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,14,15,8,9,10,11,6,7,4,5,2,3,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,12,13,10,11,8,9,4,5,6,7,1,0,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1618Generators (j : Fin 2) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1618Generator0 else node1618Generator1)

def node1619Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,6,7,13,12,2,3,9,8,15,14,5,4,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,6,7,13,12,2,3,9,8,14,15,5,4,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1619Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,14,15,12,13,10,11,8,9,7,6,5,4,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,14,15,13,12,11,10,8,9,6,7,4,5,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1619Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,6,7,8,9,11,10,12,13,15,14,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,1,0,2,3,4,5,6,7,9,8,10,11,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1619Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,12,13,14,15,1,0,2,3,5,4,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,13,12,14,15,1,0,3,2,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1619Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1619Generator0 else node1619Generator1) else (if j.val < 3 then node1619Generator2 else node1619Generator3))

def node1620Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,14,15,4,5,10,11,0,1,7,6,13,12,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,15,14,4,5,11,10,1,0,6,7,13,12,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1620Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,14,15,12,13,10,11,9,8,7,6,5,4,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,15,14,13,12,11,10,9,8,6,7,4,5,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1620Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,0,1,2,3,5,4,7,6,8,9,11,10,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,4,5,7,6,9,8,10,11,13,12,15,14,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1620Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1620Generator0 else (if j.val < 2 then node1620Generator1 else node1620Generator2))

def node1621Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,13,12,14,15,0,1,2,3,4,5,7,6,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,8,9,10,11,13,12,14,15,0,1,3,2,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1621Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,8,9,3,2,5,4,14,15,1,0,10,11,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,5,4,7,6,1,0,2,3,12,13,14,15,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1621Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,7,6,1,0,11,10,5,4,15,14,8,9,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,14,15,9,8,3,2,12,13,7,6,1,0,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1621Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1621Generator0 else (if j.val < 2 then node1621Generator1 else node1621Generator2))

def node1622Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,15,14,12,13,10,11,7,6,4,5,3,2,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,13,12,10,11,9,8,0,1,6,7,4,5,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1622Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,15,14,8,9,10,11,5,4,3,2,1,0,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,11,10,9,8,15,14,4,5,6,7,0,1,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1622Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,11,10,13,12,15,14,5,4,3,2,0,1,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,11,10,9,8,14,15,0,1,3,2,5,4,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1622Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1622Generator0 else (if j.val < 2 then node1622Generator1 else node1622Generator2))

def node1623Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1623Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,3,2,1,0,6,7,12,13,10,11,8,9,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,3,2,0,1,6,7,12,13,10,11,8,9,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1623Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1623Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,2,3,1,0,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,4,5,3,2,0,1,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1623Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,12,13,14,15,3,2,1,0,6,7,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,15,14,12,13,0,1,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1623Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1623Generator0 else node1623Generator1) else (if j.val < 3 then node1623Generator2 else (if j.val < 4 then node1623Generator3 else node1623Generator4)))

def node1624Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,11,10,13,12,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,11,10,13,12,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1624Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,0,1,11,10,8,9,6,7,5,4,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,0,1,11,10,8,9,6,7,5,4,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1624Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,1,0,5,4,6,7,9,8,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,1,0,5,4,6,7,9,8,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1624Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,7,6,2,3,0,1,15,14,13,12,8,9,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,4,5,1,0,3,2,12,13,14,15,11,10,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1624Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,13,12,15,14,3,2,1,0,6,7,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,14,15,12,13,1,0,3,2,5,4,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1624Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1624Generator0 else node1624Generator1) else (if j.val < 3 then node1624Generator2 else (if j.val < 4 then node1624Generator3 else node1624Generator4)))

def node1625Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,7,6,12,13,2,3,8,9,15,14,5,4,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,6,7,13,12,3,2,8,9,14,15,4,5,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1625Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,14,15,13,12,11,10,8,9,7,6,4,5,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,15,14,12,13,11,10,8,9,7,6,5,4,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1625Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,4,5,7,6,8,9,11,10,13,12,14,15,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,0,1,2,3,5,4,6,7,9,8,11,10,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1625Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,12,13,14,15,1,0,2,3,5,4,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,13,12,14,15,1,0,3,2,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1625Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1625Generator0 else node1625Generator1) else (if j.val < 3 then node1625Generator2 else node1625Generator3))

def node1626Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,3,2,5,4,9,8,7,6,13,12,10,11,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,3,2,5,4,9,8,7,6,12,13,11,10,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1626Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,4,5,2,3,6,7,8,9,13,12,10,11,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,4,5,2,3,6,7,8,9,12,13,11,10,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1626Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,15,14,1,0,11,10,13,12,7,6,9,8,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,15,14,1,0,11,10,13,12,7,6,9,8,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1626Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,12,13,15,14,1,0,3,2,5,4,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,11,10,13,12,15,14,1,0,3,2,4,5,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1626Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,4,5,3,2,6,7,9,8,10,11,13,12,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,5,4,2,3,6,7,9,8,10,11,13,12,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1626Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1626Generator0 else node1626Generator1) else (if j.val < 3 then node1626Generator2 else (if j.val < 4 then node1626Generator3 else node1626Generator4)))

def node1627Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,6,7,0,1,3,2,11,10,9,8,15,14,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,7,6,0,1,2,3,11,10,9,8,14,15,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1627Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,12,13,14,15,8,9,1,0,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,12,13,14,15,6,7,1,0,2,3,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1627Generators (j : Fin 2) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1627Generator0 else node1627Generator1)

def node1628Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,8,9,10,11,13,12,0,1,6,7,5,4,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,14,15,13,12,10,11,2,3,4,5,7,6,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1628Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,4,5,2,3,0,1,10,11,9,8,15,14,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,4,5,2,3,1,0,11,10,8,9,15,14,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1628Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,7,6,1,0,2,3,15,14,9,8,10,11,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,6,7,1,0,3,2,11,10,12,13,15,14,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1628Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1628Generator0 else (if j.val < 2 then node1628Generator1 else node1628Generator2))

def node1629Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1629Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,4,5,7,6,1,0,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,0,1,2,3,5,4,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1629Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1629Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,2,3,1,0,12,13,11,10,8,9,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,4,5,3,2,0,1,12,13,11,10,8,9,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1629Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,11,10,12,13,14,15,4,5,7,6,1,0,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,15,14,8,9,11,10,0,1,3,2,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1629Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1629Generator0 else node1629Generator1) else (if j.val < 3 then node1629Generator2 else (if j.val < 4 then node1629Generator3 else node1629Generator4)))

def node1630Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,2,3,4,5,12,13,6,7,9,8,11,10,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,2,3,4,5,8,9,11,10,13,12,6,7,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1630Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,11,10,13,12,14,15,0,1,3,2,4,5,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,11,10,12,13,14,15,0,1,3,2,5,4,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1630Generators (j : Fin 2) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1630Generator0 else node1630Generator1)

def node1631Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,2,3,0,1,6,7,11,10,8,9,14,15,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,2,3,0,1,6,7,10,11,9,8,14,15,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1631Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,8,9,14,15,13,12,1,0,6,7,4,5,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,14,15,12,13,10,11,2,3,1,0,7,6,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1631Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,15,14,8,9,11,10,3,2,5,4,7,6,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,9,8,11,10,13,12,4,5,7,6,0,1,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1631Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1631Generator0 else (if j.val < 2 then node1631Generator1 else node1631Generator2))

end SymmetricSubgroupAsymptotics.BinaryActionData16

end
end

end

section

@[expose] public section

/-! Original degree-16 generator tuples at common-family indices
1344 through 1375. Only literal permutations and
their finite inverse checks are defined here; no registry claim is made. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionData16

def node1632Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,3,2,5,4,14,15,0,1,11,10,12,13,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,3,2,5,4,14,15,1,0,11,10,12,13,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1632Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,3,2,4,5,15,14,0,1,10,11,12,13,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,3,2,4,5,15,14,1,0,10,11,12,13,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1632Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,15,14,0,1,11,10,13,12,6,7,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,1,0,2,3,12,13,15,14,9,8,11,10,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1632Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1632Generator0 else (if j.val < 2 then node1632Generator1 else node1632Generator2))

def node1633Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,13,12,14,15,8,9,0,1,3,2,5,4,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,11,10,13,12,15,14,6,7,0,1,3,2,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1633Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,8,9,14,15,12,13,4,5,2,3,0,1,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,10,11,8,9,14,15,2,3,0,1,6,7,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1633Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,2,3,0,1,6,7,15,14,12,13,10,11,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,2,3,1,0,6,7,14,15,12,13,10,11,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1633Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1633Generator0 else (if j.val < 2 then node1633Generator1 else node1633Generator2))

def node1634Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,14,15,9,8,10,11,3,2,0,1,7,6,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,9,8,14,15,13,12,5,4,6,7,0,1,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1634Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,15,14,12,13,11,10,2,3,4,5,6,7,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,8,9,10,11,12,13,0,1,7,6,4,5,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1634Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,6,7,5,4,2,3,15,14,8,9,11,10,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,6,7,5,4,2,3,10,11,13,12,14,15,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1634Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1634Generator0 else (if j.val < 2 then node1634Generator1 else node1634Generator2))

def node1635Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,7,6,8,9,15,14,1,0,3,2,4,5,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,11,10,12,13,3,2,4,5,15,14,0,1,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1635Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,13,12,4,5,14,15,0,1,2,3,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,12,13,6,7,14,15,1,0,2,3,5,4,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1635Generators (j : Fin 2) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1635Generator0 else node1635Generator1)

def node1636Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,0,1,2,3,13,12,15,14,4,5,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,6,7,12,13,15,14,0,1,2,3,9,8,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1636Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,4,5,0,1,2,3,14,15,12,13,8,9,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,6,7,2,3,1,0,12,13,15,14,10,11,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1636Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,14,15,10,11,9,8,6,7,4,5,2,3,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,12,13,10,11,8,9,7,6,4,5,1,0,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1636Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1636Generator0 else (if j.val < 2 then node1636Generator1 else node1636Generator2))

def node1637Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,6,7,13,12,15,14,0,1,3,2,11,10,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,11,10,0,1,2,3,15,14,13,12,5,4,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1637Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,14,15,8,9,11,10,6,7,4,5,1,0,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,15,14,10,11,8,9,4,5,7,6,1,0,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1637Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,8,9,12,13,15,14,3,2,0,1,7,6,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,9,8,15,14,13,12,2,3,0,1,4,5,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1637Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1637Generator0 else (if j.val < 2 then node1637Generator1 else node1637Generator2))

def node1638Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,10,11,9,8,6,7,4,5,2,3,0,1,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,10,11,8,9,6,7,5,4,2,3,0,1,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1638Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,5,4,6,7,9,8,10,11,13,12,14,15,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,0,1,3,2,4,5,7,6,8,9,11,10,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1638Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1638Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1638Generator0 else (if j.val < 2 then node1638Generator1 else node1638Generator2))

def node1639Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,6,7,9,8,11,10,13,12,14,15,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,1,0,2,3,4,5,7,6,9,8,11,10,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1639Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,10,11,4,5,14,15,8,9,3,2,13,12,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,11,10,4,5,14,15,8,9,2,3,13,12,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1639Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,2,3,9,8,15,14,5,4,10,11,0,1,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,2,3,9,8,14,15,5,4,10,11,0,1,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1639Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1639Generator0 else (if j.val < 2 then node1639Generator1 else node1639Generator2))

def node1640Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,8,9,13,12,14,15,3,2,0,1,4,5,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,9,8,12,13,14,15,2,3,0,1,5,4,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1640Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,3,2,0,1,13,12,14,15,6,7,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,5,4,14,15,12,13,1,0,2,3,9,8,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1640Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,14,15,10,11,8,9,4,5,6,7,0,1,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,14,15,8,9,10,11,6,7,4,5,1,0,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1640Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1640Generator0 else (if j.val < 2 then node1640Generator1 else node1640Generator2))

def node1641Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,3,2,10,11,8,9,6,7,4,5,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,3,2,10,11,8,9,6,7,4,5,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1641Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,11,10,0,1,3,2,14,15,12,13,5,4,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,7,6,13,12,14,15,0,1,3,2,10,11,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1641Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,5,4,0,1,2,3,15,14,13,12,9,8,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,6,7,3,2,1,0,13,12,15,14,11,10,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1641Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1641Generator0 else (if j.val < 2 then node1641Generator1 else node1641Generator2))

def node1642Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,14,15,13,12,0,1,2,3,7,6,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,10,11,14,15,13,12,1,0,3,2,7,6,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1642Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,13,12,5,4,6,7,11,10,8,9,3,2,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,13,12,5,4,6,7,10,11,9,8,3,2,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1642Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,1,0,6,7,5,4,11,10,8,9,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,0,1,7,6,4,5,10,11,9,8,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1642Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1642Generator0 else (if j.val < 2 then node1642Generator1 else node1642Generator2))

def node1643Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,9,8,14,15,4,5,11,10,0,1,6,7,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,0,1,6,7,12,13,3,2,9,8,14,15,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1643Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,6,7,9,8,10,11,13,12,14,15,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,1,0,2,3,4,5,7,6,8,9,11,10,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1643Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,9,8,15,14,5,4,11,10,1,0,6,7,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,1,0,7,6,12,13,3,2,9,8,15,14,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1643Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1643Generator0 else (if j.val < 2 then node1643Generator1 else node1643Generator2))

def node1644Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,1,0,8,9,10,11,6,7,4,5,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,0,1,10,11,8,9,4,5,6,7,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1644Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,12,13,7,6,4,5,10,11,8,9,0,1,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,14,15,6,7,5,4,10,11,8,9,2,3,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1644Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,9,8,13,12,15,14,0,1,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,10,11,12,13,14,15,3,2,1,0,5,4,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1644Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1644Generator0 else (if j.val < 2 then node1644Generator1 else node1644Generator2))

def node1645Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,12,13,10,11,9,8,6,7,4,5,3,2,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,13,12,10,11,8,9,7,6,4,5,2,3,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1645Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,7,6,5,4,3,2,1,0,14,15,12,13,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,7,6,5,4,3,2,0,1,15,14,12,13,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1645Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,11,10,0,1,7,6,12,13,2,3,9,8,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,10,11,0,1,7,6,13,12,3,2,8,9,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1645Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1645Generator0 else (if j.val < 2 then node1645Generator1 else node1645Generator2))

def node1646Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,15,14,8,9,11,10,6,7,4,5,1,0,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,14,15,10,11,8,9,4,5,7,6,1,0,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1646Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,15,14,12,13,1,0,3,2,4,5,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,11,10,12,13,15,14,1,0,3,2,6,7,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1646Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,0,1,9,8,11,10,4,5,6,7,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,0,1,8,9,10,11,5,4,7,6,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1646Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1646Generator0 else (if j.val < 2 then node1646Generator1 else node1646Generator2))

def node1647Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,10,11,8,9,6,7,4,5,14,15,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,10,11,8,9,6,7,4,5,14,15,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1647Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,4,5,1,0,3,2,13,12,15,14,11,10,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,7,6,2,3,0,1,15,14,13,12,9,8,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1647Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,7,6,15,14,13,12,1,0,2,3,11,10,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,0,1,3,2,14,15,13,12,7,6,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1647Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1647Generator0 else (if j.val < 2 then node1647Generator1 else node1647Generator2))

def node1695Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1695Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1695Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,15,14,1,0,11,10,13,12,7,6,9,8,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,15,14,1,0,11,10,13,12,7,6,9,8,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1695Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,2,3,5,4,6,7,0,1,11,10,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,2,3,5,4,6,7,0,1,11,10,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1695Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,4,5,3,2,8,9,7,6,12,13,10,11,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,5,4,2,3,9,8,6,7,12,13,10,11,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1695Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1695Generator0 else node1695Generator1) else (if j.val < 3 then node1695Generator2 else (if j.val < 4 then node1695Generator3 else node1695Generator4)))

def node1696Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1696Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,4,5,2,3,8,9,6,7,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,4,5,2,3,8,9,6,7,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1696Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,5,4,2,3,6,7,8,9,12,13,10,11,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,4,5,3,2,6,7,8,9,12,13,10,11,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1696Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,15,14,0,1,10,11,12,13,6,7,8,9,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,14,15,0,1,10,11,12,13,6,7,8,9,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1696Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,12,13,14,15,0,1,2,3,4,5,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,10,11,12,13,15,14,1,0,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1696Generator5 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,4,5,3,2,8,9,6,7,12,13,10,11,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,5,4,2,3,8,9,6,7,12,13,10,11,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1696Generators (j : Fin 6) : Equiv.Perm (Fin 16) :=
  (if j.val < 3 then (if j.val < 1 then node1696Generator0 else (if j.val < 2 then node1696Generator1 else node1696Generator2)) else (if j.val < 4 then node1696Generator3 else (if j.val < 5 then node1696Generator4 else node1696Generator5)))

def node1697Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,10,11,4,5,6,7,9,8,2,3,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,10,11,4,5,6,7,9,8,2,3,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1697Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1697Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,13,12,6,7,8,9,10,11,4,5,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,12,13,6,7,8,9,10,11,5,4,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1697Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,15,14,1,0,11,10,13,12,7,6,9,8,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,15,14,1,0,11,10,13,12,7,6,9,8,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1697Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,4,5,3,2,8,9,7,6,12,13,10,11,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,5,4,2,3,9,8,6,7,12,13,10,11,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1697Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1697Generator0 else node1697Generator1) else (if j.val < 3 then node1697Generator2 else (if j.val < 4 then node1697Generator3 else node1697Generator4)))

def node1698Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,9,8,15,14,12,13,10,11,1,0,6,7,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,1,0,15,14,12,13,3,2,8,9,6,7,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1698Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,8,9,10,11,12,13,14,15,0,1,2,3,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,12,13,14,15,0,1,2,3,4,5,6,7,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1698Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,2,3,1,0,15,14,4,5,10,11,9,8,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,2,3,8,9,14,15,13,12,10,11,0,1,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1698Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1698Generator0 else (if j.val < 2 then node1698Generator1 else node1698Generator2))

def node1699Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,1,0,3,2,5,4,11,10,8,9,15,14,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,5,4,7,6,1,0,10,11,9,8,14,15,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1699Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,11,10,13,12,15,14,7,6,5,4,3,2,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,13,12,11,10,9,8,0,1,3,2,5,4,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1699Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,9,8,14,15,13,12,6,7,0,1,3,2,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,13,12,15,14,8,9,3,2,0,1,7,6,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1699Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1699Generator0 else (if j.val < 2 then node1699Generator1 else node1699Generator2))

def node1700Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1700Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,3,2,1,0,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,3,2,0,1,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1700Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1700Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,2,3,1,0,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,4,5,3,2,0,1,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1700Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,12,13,14,15,3,2,1,0,6,7,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,15,14,12,13,0,1,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1700Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1700Generator0 else node1700Generator1) else (if j.val < 3 then node1700Generator2 else (if j.val < 4 then node1700Generator3 else node1700Generator4)))

def node1701Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,11,10,13,12,6,7,8,9,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,10,11,12,13,7,6,9,8,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1701Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,2,3,4,5,7,6,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,2,3,4,5,7,6,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1701Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,15,14,4,5,9,8,11,10,13,12,6,7,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,15,14,4,5,12,13,7,6,9,8,11,10,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1701Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,12,13,14,15,1,0,2,3,5,4,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,13,12,14,15,1,0,3,2,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1701Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,5,4,2,3,11,10,13,12,7,6,8,9,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,4,5,3,2,11,10,12,13,7,6,9,8,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1701Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1701Generator0 else node1701Generator1) else (if j.val < 3 then node1701Generator2 else (if j.val < 4 then node1701Generator3 else node1701Generator4)))

def node1702Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,12,13,14,15,6,7,1,0,2,3,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,12,13,14,15,8,9,0,1,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1702Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,6,7,0,1,13,12,10,11,8,9,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,1,0,2,3,4,5,12,13,10,11,9,8,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1702Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,12,13,11,10,8,9,7,6,5,4,2,3,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,12,13,11,10,9,8,6,7,5,4,2,3,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1702Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1702Generator0 else (if j.val < 2 then node1702Generator1 else node1702Generator2))

def node1703Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,15,14,8,9,2,3,13,12,7,6,1,0,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,6,7,1,0,11,10,4,5,15,14,9,8,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1703Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,3,2,9,8,14,15,13,12,10,11,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,5,4,3,2,0,1,7,6,12,13,11,10,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1703Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,1,0,7,6,13,12,11,10,8,9,15,14,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,1,0,14,15,5,4,10,11,9,8,7,6,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1703Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1703Generator0 else (if j.val < 2 then node1703Generator1 else node1703Generator2))

def node1704Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,1,0,14,15,13,12,3,2,9,8,6,7,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,9,8,14,15,12,13,11,10,0,1,7,6,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1704Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,4,5,6,7,1,0,3,2,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,11,10,4,5,6,7,1,0,2,3,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1704Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,8,9,11,10,4,5,6,7,1,0,2,3,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,12,13,6,7,8,9,2,3,5,4,15,14,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1704Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1704Generator0 else (if j.val < 2 then node1704Generator1 else node1704Generator2))

def node1705Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,10,11,12,13,14,15,8,9,3,2,5,4,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,11,10,13,12,15,14,8,9,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1705Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,14,15,8,9,10,11,4,5,6,7,1,0,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,14,15,8,9,10,11,4,5,6,7,1,0,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1705Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,12,13,2,3,9,8,14,15,4,5,10,11,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,4,5,10,11,0,1,7,6,12,13,2,3,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1705Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1705Generator0 else (if j.val < 2 then node1705Generator1 else node1705Generator2))

def node1706Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,13,12,10,11,5,4,3,2,0,1,14,15,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,9,8,7,6,1,0,15,14,4,5,3,2,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1706Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,12,13,7,6,4,5,15,14,1,0,3,2,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,13,12,6,7,5,4,15,14,0,1,2,3,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1706Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,13,12,6,7,3,2,0,1,15,14,5,4,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,7,6,13,12,4,5,15,14,1,0,3,2,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1706Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1706Generator0 else (if j.val < 2 then node1706Generator1 else node1706Generator2))

def node1707Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1707Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,5,4,7,6,8,9,10,11,12,13,14,15,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,0,1,3,2,5,4,6,7,8,9,10,11,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1707Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,3,2,13,12,6,7,0,1,10,11,4,5,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,3,2,12,13,6,7,0,1,10,11,5,4,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1707Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,8,9,7,6,5,4,2,3,0,1,14,15,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,8,9,7,6,5,4,2,3,1,0,15,14,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1707Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1707Generator0 else node1707Generator1) else (if j.val < 3 then node1707Generator2 else node1707Generator3))

def node1708Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1708Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1708Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,3,2,0,1,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,3,2,0,1,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1708Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,2,3,1,0,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,4,5,3,2,0,1,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1708Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,12,13,14,15,3,2,1,0,6,7,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,15,14,12,13,1,0,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1708Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1708Generator0 else node1708Generator1) else (if j.val < 3 then node1708Generator2 else (if j.val < 4 then node1708Generator3 else node1708Generator4)))

def node1709Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,14,15,8,9,10,11,2,3,5,4,7,6,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,8,9,11,10,13,12,4,5,6,7,1,0,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1709Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,14,15,12,13,11,10,2,3,4,5,7,6,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,8,9,10,11,13,12,1,0,7,6,4,5,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1709Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,6,7,0,1,3,2,11,10,8,9,14,15,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,7,6,0,1,2,3,10,11,9,8,14,15,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1709Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1709Generator0 else (if j.val < 2 then node1709Generator1 else node1709Generator2))

def node1710Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,3,2,13,12,14,15,8,9,11,10,4,5,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,3,2,12,13,15,14,8,9,11,10,5,4,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1710Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,6,7,8,9,11,10,12,13,15,14,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,1,0,2,3,4,5,6,7,9,8,10,11,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1710Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,11,10,1,0,6,7,12,13,3,2,9,8,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,11,10,1,0,6,7,13,12,3,2,8,9,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1710Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,2,3,4,5,14,15,1,0,10,11,13,12,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,2,3,4,5,14,15,0,1,10,11,13,12,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1710Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,5,4,6,7,1,0,2,3,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,5,4,6,7,1,0,3,2,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1710Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1710Generator0 else node1710Generator1) else (if j.val < 3 then node1710Generator2 else (if j.val < 4 then node1710Generator3 else node1710Generator4)))

end SymmetricSubgroupAsymptotics.BinaryActionData16

end
end

end

section

@[expose] public section

/-! Original degree-16 generator tuples at common-family indices
1376 through 1407. Only literal permutations and
their finite inverse checks are defined here; no registry claim is made. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionData16

def node1711Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1711Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,0,1,6,7,5,4,11,10,9,8,14,15,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,0,1,7,6,4,5,11,10,9,8,15,14,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1711Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,3,2,0,1,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,3,2,0,1,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1711Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,2,3,1,0,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,4,5,3,2,0,1,8,9,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1711Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,12,13,14,15,3,2,1,0,6,7,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,15,14,12,13,0,1,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1711Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1711Generator0 else node1711Generator1) else (if j.val < 3 then node1711Generator2 else (if j.val < 4 then node1711Generator3 else node1711Generator4)))

def node1712Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,13,12,15,14,3,2,4,5,7,6,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,9,8,10,11,13,12,0,1,2,3,5,4,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1712Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,0,1,6,7,4,5,9,8,14,15,13,12,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,1,0,6,7,4,5,9,8,15,14,13,12,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1712Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,5,4,7,6,1,0,9,8,15,14,13,12,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,1,0,3,2,5,4,9,8,14,15,13,12,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1712Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1712Generator0 else (if j.val < 2 then node1712Generator1 else node1712Generator2))

def node1713Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,3,2,13,12,14,15,8,9,11,10,4,5,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,3,2,12,13,15,14,8,9,11,10,5,4,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1713Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,6,7,8,9,11,10,12,13,15,14,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,1,0,2,3,4,5,6,7,9,8,10,11,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1713Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,11,10,1,0,7,6,12,13,2,3,9,8,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,10,11,0,1,7,6,13,12,3,2,8,9,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1713Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,5,4,6,7,1,0,2,3,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,5,4,6,7,1,0,3,2,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1713Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1713Generator0 else node1713Generator1) else (if j.val < 3 then node1713Generator2 else node1713Generator3))

def node1714Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,11,10,13,12,6,7,8,9,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,10,11,12,13,7,6,9,8,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1714Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,15,14,5,4,8,9,10,11,13,12,7,6,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,15,14,5,4,13,12,6,7,8,9,11,10,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1714Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,2,3,4,5,7,6,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,2,3,4,5,7,6,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1714Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,12,13,14,15,1,0,2,3,5,4,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,13,12,14,15,1,0,3,2,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1714Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,4,5,3,2,11,10,13,12,7,6,9,8,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,5,4,2,3,11,10,13,12,7,6,9,8,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1714Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1714Generator0 else node1714Generator1) else (if j.val < 3 then node1714Generator2 else (if j.val < 4 then node1714Generator3 else node1714Generator4)))

def node1715Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,1,0,3,2,5,4,14,15,9,8,11,10,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,5,4,7,6,1,0,11,10,13,12,14,15,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1715Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,0,1,15,14,13,12,3,2,8,9,6,7,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,9,8,14,15,12,13,10,11,0,1,7,6,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1715Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,10,11,9,8,6,7,4,5,2,3,0,1,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,10,11,8,9,6,7,5,4,2,3,1,0,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1715Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1715Generator0 else (if j.val < 2 then node1715Generator1 else node1715Generator2))

def node1716Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,12,13,10,11,0,1,6,7,5,4,2,3,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,12,13,11,10,8,9,15,14,4,5,2,3,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1716Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,6,7,1,0,3,2,13,12,14,15,8,9,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,7,6,0,1,2,3,12,13,15,14,9,8,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1716Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,13,12,11,10,8,9,7,6,5,4,2,3,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,12,13,11,10,9,8,6,7,5,4,3,2,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1716Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1716Generator0 else (if j.val < 2 then node1716Generator1 else node1716Generator2))

def node1717Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,1,0,2,3,7,6,12,13,11,10,9,8,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,4,5,15,14,7,6,13,12,11,10,8,9,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1717Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,5,4,2,3,13,12,10,11,8,9,6,7,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,4,5,3,2,12,13,10,11,8,9,7,6,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1717Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,6,7,12,13,1,0,2,3,5,4,14,15,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,8,9,11,10,2,3,0,1,15,14,4,5,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1717Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1717Generator0 else (if j.val < 2 then node1717Generator1 else node1717Generator2))

def node1718Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,12,13,2,3,0,1,15,14,4,5,10,11,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,4,5,10,11,0,1,14,15,12,13,2,3,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1718Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,14,15,8,9,11,10,5,4,7,6,1,0,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,15,14,9,8,11,10,4,5,7,6,1,0,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1718Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,4,5,15,14,1,0,11,10,13,12,6,7,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,0,1,2,3,12,13,15,14,9,8,11,10,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1718Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1718Generator0 else (if j.val < 2 then node1718Generator1 else node1718Generator2))

def node1719Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1719Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,3,2,4,5,8,9,6,7,12,13,10,11,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,3,2,4,5,8,9,6,7,12,13,10,11,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1719Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,5,4,10,11,12,13,6,7,8,9,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,5,4,10,11,12,13,6,7,8,9,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1719Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,12,13,14,15,0,1,2,3,4,5,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,10,11,12,13,15,14,1,0,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1719Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,4,5,3,2,8,9,6,7,12,13,10,11,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,5,4,2,3,8,9,6,7,12,13,10,11,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1719Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1719Generator0 else node1719Generator1) else (if j.val < 3 then node1719Generator2 else (if j.val < 4 then node1719Generator3 else node1719Generator4)))

def node1720Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,8,9,10,11,12,13,14,15,1,0,3,2,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,13,12,15,14,1,0,2,3,4,5,6,7,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1720Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,3,2,12,13,15,14,0,1,11,10,5,4,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,3,2,13,12,15,14,1,0,11,10,4,5,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1720Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,0,1,11,10,12,13,15,14,9,8,3,2,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,13,12,14,15,0,1,11,10,5,4,6,7,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1720Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1720Generator0 else (if j.val < 2 then node1720Generator1 else node1720Generator2))

def node1721Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1721Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,4,5,15,14,8,9,10,11,13,12,7,6,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,0,1,2,3,13,12,6,7,8,9,11,10,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1721Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,2,3,5,4,6,7,0,1,11,10,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,2,3,5,4,6,7,0,1,11,10,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1721Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1721Generator0 else (if j.val < 2 then node1721Generator1 else node1721Generator2))

def node1722Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,13,12,5,4,15,14,1,0,2,3,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,12,13,7,6,14,15,0,1,2,3,5,4,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1722Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,12,13,7,6,5,4,14,15,1,0,3,2,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,13,12,7,6,5,4,14,15,0,1,2,3,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1722Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,15,14,1,0,13,12,6,7,8,9,10,11,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,14,15,0,1,8,9,10,11,12,13,7,6,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1722Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1722Generator0 else (if j.val < 2 then node1722Generator1 else node1722Generator2))

def node1723Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,9,8,11,10,4,5,7,6,1,0,2,3,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,12,13,6,7,9,8,3,2,5,4,15,14,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1723Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,5,4,15,14,9,8,2,3,13,12,6,7,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,8,9,3,2,12,13,7,6,1,0,11,10,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1723Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,3,2,13,12,6,7,1,0,11,10,4,5,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,3,2,12,13,6,7,1,0,11,10,5,4,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1723Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1723Generator0 else (if j.val < 2 then node1723Generator1 else node1723Generator2))

def node1724Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,3,2,13,12,14,15,8,9,11,10,4,5,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,3,2,12,13,15,14,8,9,11,10,5,4,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1724Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,4,5,7,6,8,9,11,10,13,12,14,15,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,0,1,2,3,5,4,6,7,9,8,11,10,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1724Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,11,10,1,0,7,6,12,13,2,3,9,8,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,10,11,0,1,7,6,13,12,3,2,8,9,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1724Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,2,3,4,5,14,15,1,0,10,11,13,12,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,2,3,4,5,14,15,0,1,10,11,13,12,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1724Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,11,10,5,4,6,7,1,0,2,3,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,10,11,5,4,6,7,1,0,3,2,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1724Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1724Generator0 else node1724Generator1) else (if j.val < 3 then node1724Generator2 else (if j.val < 4 then node1724Generator3 else node1724Generator4)))

def node1725Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,9,8,15,14,5,4,2,3,0,1,6,7,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,8,9,7,6,12,13,3,2,1,0,15,14,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1725Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,14,15,12,13,3,2,0,1,6,7,4,5,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,7,6,12,13,10,11,1,0,14,15,4,5,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1725Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,12,13,11,10,1,0,6,7,4,5,2,3,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,12,13,10,11,8,9,14,15,5,4,2,3,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1725Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1725Generator0 else (if j.val < 2 then node1725Generator1 else node1725Generator2))

def node1726Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,15,14,0,1,3,2,4,5,6,7,8,9,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,7,6,8,9,10,11,12,13,14,15,0,1,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1726Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,5,4,15,14,9,8,10,11,13,12,7,6,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,1,0,3,2,13,12,7,6,8,9,11,10,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1726Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,0,1,2,3,4,5,15,14,8,9,10,11,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,4,5,6,7,0,1,10,11,12,13,15,14,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1726Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1726Generator0 else (if j.val < 2 then node1726Generator1 else node1726Generator2))

def node1727Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,13,12,10,11,1,0,6,7,4,5,3,2,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,13,12,10,11,8,9,14,15,4,5,3,2,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1727Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,9,8,11,10,5,4,7,6,1,0,3,2,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,13,12,7,6,9,8,3,2,5,4,14,15,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1727Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,14,15,0,1,2,3,4,5,7,6,8,9,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,6,7,8,9,11,10,12,13,14,15,1,0,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1727Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1727Generator0 else (if j.val < 2 then node1727Generator1 else node1727Generator2))

def node1728Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,9,8,10,11,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1728Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,3,2,1,0,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,3,2,0,1,6,7,8,9,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1728Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,6,7,1,0,2,3,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1728Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,2,3,1,0,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,4,5,3,2,0,1,9,8,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1728Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,12,13,14,15,3,2,1,0,6,7,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,15,14,12,13,1,0,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1728Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1728Generator0 else node1728Generator1) else (if j.val < 3 then node1728Generator2 else (if j.val < 4 then node1728Generator3 else node1728Generator4)))

def node1729Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,8,9,3,2,12,13,14,15,0,1,11,10,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,5,4,14,15,1,0,2,3,13,12,6,7,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1729Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,10,11,12,13,6,7,8,9,2,3,5,4,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,10,11,13,12,6,7,8,9,2,3,4,5,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1729Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,13,12,7,6,0,1,2,3,4,5,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,10,11,12,13,7,6,1,0,2,3,5,4,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1729Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1729Generator0 else (if j.val < 2 then node1729Generator1 else node1729Generator2))

def node1730Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,10,11,8,9,7,6,4,5,3,2,0,1,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,11,10,8,9,7,6,4,5,2,3,1,0,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1730Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,6,7,1,0,10,11,5,4,15,14,8,9,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,14,15,9,8,2,3,12,13,6,7,1,0,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1730Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,5,4,7,6,0,1,11,10,12,13,15,14,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,0,1,3,2,5,4,14,15,9,8,10,11,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1730Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1730Generator0 else (if j.val < 2 then node1730Generator1 else node1730Generator2))

def node1731Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,5,4,3,2,7,6,8,9,11,10,13,12,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,5,4,3,2,7,6,8,9,11,10,13,12,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1731Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,6,7,9,8,5,4,3,2,0,1,14,15,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,9,8,7,6,2,3,5,4,14,15,0,1,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1731Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,14,15,5,4,9,8,10,11,12,13,6,7,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,15,14,5,4,12,13,7,6,8,9,10,11,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1731Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1731Generator0 else (if j.val < 2 then node1731Generator1 else node1731Generator2))

def node1732Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,11,10,4,5,7,6,8,9,2,3,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,10,11,4,5,7,6,8,9,3,2,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1732Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,8,9,2,3,4,5,6,7,1,0,11,10,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,4,5,6,7,8,9,2,3,13,12,15,14,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1732Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,0,1,11,10,4,5,15,14,8,9,3,2,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,13,12,6,7,1,0,10,11,5,4,15,14,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1732Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1732Generator0 else (if j.val < 2 then node1732Generator1 else node1732Generator2))

def node1733Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,6,7,4,5,10,11,9,8,14,15,13,12,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,15,14,4,5,2,3,9,8,6,7,13,12,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1733Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,10,11,8,9,6,7,4,5,3,2,1,0,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,11,10,8,9,6,7,4,5,2,3,1,0,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1733Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,9,8,7,6,12,13,11,10,0,1,14,15,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,0,1,14,15,5,4,3,2,9,8,6,7,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1733Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1733Generator0 else (if j.val < 2 then node1733Generator1 else node1733Generator2))

def node1734Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,5,4,2,3,8,9,15,14,12,13,10,11,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,4,5,3,2,1,0,6,7,12,13,10,11,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1734Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,3,2,0,1,14,15,12,13,11,10,8,9,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,3,2,0,1,15,14,12,13,11,10,8,9,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1734Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,13,12,15,14,9,8,10,11,5,4,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,13,12,14,15,9,8,10,11,5,4,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1734Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1734Generator0 else (if j.val < 2 then node1734Generator1 else node1734Generator2))

def node1735Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,6,7,1,0,9,8,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,1,0,2,3,4,5,9,8,10,11,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1735Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,2,3,0,1,7,6,13,12,14,15,8,9,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,2,3,0,1,7,6,12,13,14,15,9,8,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1735Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,14,15,13,12,10,11,2,3,4,5,7,6,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,8,9,10,11,13,12,1,0,6,7,5,4,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1735Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1735Generator0 else (if j.val < 2 then node1735Generator1 else node1735Generator2))

def node1736Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,8,9,10,11,5,4,7,6,1,0,2,3,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,12,13,7,6,9,8,2,3,4,5,14,15,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1736Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,7,6,13,12,11,10,0,1,14,15,4,5,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,14,15,12,13,3,2,1,0,7,6,5,4,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1736Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,0,1,2,3,4,5,6,7,9,8,10,11,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,4,5,6,7,8,9,11,10,12,13,14,15,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1736Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1736Generator0 else (if j.val < 2 then node1736Generator1 else node1736Generator2))

def node1737Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,13,12,14,15,8,9,5,4,6,7,1,0,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,15,14,9,8,10,11,6,7,0,1,3,2,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1737Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,3,2,0,1,6,7,10,11,8,9,14,15,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,3,2,1,0,6,7,10,11,8,9,14,15,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1737Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,1,0,6,7,5,4,13,12,15,14,8,9,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,1,0,7,6,4,5,12,13,14,15,9,8,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1737Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1737Generator0 else (if j.val < 2 then node1737Generator1 else node1737Generator2))

def node1738Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,14,15,8,9,10,11,6,7,4,5,3,2,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,13,12,10,11,8,9,4,5,6,7,0,1,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1738Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,13,12,14,15,9,8,7,6,0,1,2,3,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,12,13,15,14,9,8,7,6,0,1,3,2,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1738Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,9,8,10,11,13,12,2,3,1,0,7,6,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,8,9,15,14,13,12,3,2,4,5,7,6,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1738Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1738Generator0 else (if j.val < 2 then node1738Generator1 else node1738Generator2))

def node1739Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,8,9,11,10,14,15,5,4,2,3,1,0,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,10,11,9,8,0,1,2,3,5,4,15,14,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1739Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,9,8,7,6,3,2,4,5,15,14,1,0,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[13,12,7,6,8,9,5,4,3,2,1,0,15,14,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1739Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,12,13,7,6,5,4,15,14,0,1,3,2,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,13,12,7,6,5,4,15,14,1,0,2,3,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1739Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1739Generator0 else (if j.val < 2 then node1739Generator1 else node1739Generator2))

def node1740Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,7,6,13,12,10,11,0,1,14,15,4,5,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,15,14,12,13,3,2,0,1,6,7,5,4,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1740Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,8,9,7,6,4,5,3,2,1,0,14,15,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,9,8,6,7,5,4,2,3,0,1,15,14,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1740Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,2,3,8,9,14,15,5,4,11,10,0,1,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,2,3,9,8,15,14,4,5,11,10,1,0,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1740Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1740Generator0 else (if j.val < 2 then node1740Generator1 else node1740Generator2))

def node1741Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,12,13,15,14,8,9,3,2,0,1,7,6,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,9,8,14,15,13,12,6,7,0,1,2,3,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1741Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,1,0,6,7,4,5,10,11,13,12,14,15,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,0,1,6,7,4,5,15,14,8,9,11,10,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1741Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,13,12,15,14,3,2,4,5,7,6,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,9,8,10,11,13,12,0,1,2,3,5,4,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1741Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1741Generator0 else (if j.val < 2 then node1741Generator1 else node1741Generator2))

def node1742Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,9,8,15,14,13,12,1,0,6,7,4,5,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,14,15,12,13,10,11,3,2,1,0,7,6,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1742Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1742Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,5,4,6,7,11,10,8,9,15,14,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,5,4,6,7,10,11,9,8,15,14,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1742Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1742Generator0 else (if j.val < 2 then node1742Generator1 else node1742Generator2))

end SymmetricSubgroupAsymptotics.BinaryActionData16

end
end

end

section

@[expose] public section

/-! Original degree-16 generator tuples at common-family indices
1408 through 1426. Only literal permutations and
their finite inverse checks are defined here; no registry claim is made. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionData16

def node1743Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,5,4,7,6,1,0,9,8,15,14,12,13,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,0,1,3,2,5,4,9,8,14,15,12,13,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1743Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,0,1,7,6,4,5,10,11,13,12,15,14,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,1,0,6,7,5,4,15,14,8,9,11,10,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1743Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,12,13,14,15,9,8,7,6,4,5,2,3,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,12,13,10,11,9,8,7,6,1,0,2,3,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1743Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1743Generator0 else (if j.val < 2 then node1743Generator1 else node1743Generator2))

def node1744Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,5,4,3,2,1,0,10,11,12,13,14,15,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,5,4,3,2,0,1,15,14,8,9,10,11,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1744Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,0,1,2,3,4,5,9,8,15,14,13,12,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,4,5,6,7,0,1,9,8,15,14,13,12,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1744Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,15,14,9,8,11,10,1,0,3,2,4,5,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,11,10,12,13,15,14,5,4,7,6,0,1,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1744Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1744Generator0 else (if j.val < 2 then node1744Generator1 else node1744Generator2))

def node1745Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,6,7,12,13,1,0,2,3,4,5,14,15,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,8,9,10,11,2,3,0,1,14,15,4,5,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1745Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,15,14,4,5,9,8,10,11,13,12,7,6,3,2] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,15,14,4,5,13,12,7,6,8,9,11,10,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1745Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,8,9,11,10,1,0,2,3,5,4,14,15,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,8,9,11,10,0,1,2,3,5,4,15,14,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1745Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1745Generator0 else (if j.val < 2 then node1745Generator1 else node1745Generator2))

def node1746Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,13,12,10,11,9,8,7,6,1,0,3,2,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,13,12,14,15,9,8,7,6,4,5,3,2,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1746Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,2,3,1,0,7,6,15,14,9,8,10,11,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,2,3,1,0,7,6,11,10,12,13,15,14,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1746Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,8,9,14,15,13,12,2,3,1,0,7,6,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,8,9,14,15,13,12,2,3,1,0,7,6,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1746Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1746Generator0 else (if j.val < 2 then node1746Generator1 else node1746Generator2))

def node1769Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1769Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,13,12,6,7,8,9,10,11,4,5,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,12,13,6,7,8,9,10,11,5,4,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1769Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,15,14,0,1,10,11,12,13,6,7,8,9,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,14,15,0,1,10,11,12,13,6,7,8,9,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1769Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,4,5,3,2,8,9,6,7,12,13,10,11,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,5,4,2,3,8,9,6,7,12,13,10,11,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1769Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1769Generator0 else node1769Generator1) else (if j.val < 3 then node1769Generator2 else node1769Generator3))

def node1770Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,13,12,14,15,0,1,3,2,4,5,7,6,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,9,8,10,11,13,12,14,15,1,0,3,2,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1770Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,4,5,10,11,1,0,15,14,12,13,2,3,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,12,13,2,3,1,0,15,14,4,5,10,11,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1770Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[12,13,7,6,0,1,3,2,5,4,14,15,9,8,11,10] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,7,6,9,8,3,2,13,12,15,14,0,1,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1770Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1770Generator0 else (if j.val < 2 then node1770Generator1 else node1770Generator2))

def node1771Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,14,15,8,9,10,11,12,13,7,6,0,1,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,14,15,1,0,11,10,4,5,6,7,8,9,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1771Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,12,13,15,14,1,0,10,11,4,5,7,6,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,1,0,10,11,13,12,14,15,8,9,2,3,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1771Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,8,9,11,10,12,13,15,14,0,1,3,2,5,4] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,13,12,15,14,1,0,2,3,5,4,6,7,9,8] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1771Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1771Generator0 else (if j.val < 2 then node1771Generator1 else node1771Generator2))

def node1772Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,10,11,4,5,6,7,9,8,2,3,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,10,11,4,5,6,7,9,8,2,3,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1772Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,13,12,6,7,8,9,10,11,4,5,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,12,13,6,7,8,9,10,11,5,4,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1772Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,4,5,15,14,8,9,10,11,13,12,7,6,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,0,1,2,3,13,12,6,7,8,9,11,10,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1772Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,11,10,1,0,6,7,12,13,3,2,9,8,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,11,10,1,0,6,7,13,12,3,2,8,9,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1772Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,2,3,5,4,6,7,1,0,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,2,3,5,4,6,7,1,0,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1772Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1772Generator0 else node1772Generator1) else (if j.val < 3 then node1772Generator2 else (if j.val < 4 then node1772Generator3 else node1772Generator4)))

def node1773Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[6,7,13,12,10,11,1,0,14,15,4,5,2,3,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,12,13,10,11,0,1,15,14,4,5,3,2,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1773Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[7,6,9,8,3,2,12,13,14,15,1,0,11,10,4,5] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,5,4,14,15,1,0,3,2,13,12,6,7,8,9] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1773Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,8,9,11,10,4,5,7,6,1,0,3,2,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[11,10,13,12,6,7,9,8,2,3,5,4,15,14,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1773Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1773Generator0 else (if j.val < 2 then node1773Generator1 else node1773Generator2))

def node1774Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,15,14,5,4,3,2,8,9,6,7,12,13,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,7,6,5,4,10,11,8,9,14,15,12,13,3,2] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1774Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,7,6,5,4,10,11,8,9,15,14,12,13,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,14,15,5,4,3,2,8,9,6,7,12,13,11,10] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1774Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,5,4,3,2,0,1,6,7,12,13,10,11,8,9] : Array (Fin 16))[x.val]!
  invFun x := (#[6,7,5,4,3,2,8,9,14,15,12,13,10,11,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1774Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1774Generator0 else (if j.val < 2 then node1774Generator1 else node1774Generator2))

def node1775Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1775Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,5,4,7,6,8,9,10,11,12,13,14,15,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,0,1,3,2,5,4,6,7,8,9,10,11,12,13] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1775Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,2,3,4,5,15,14,0,1,10,11,12,13,6,7] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,2,3,4,5,14,15,1,0,10,11,12,13,7,6] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1775Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[13,12,3,2,8,9,14,15,4,5,10,11,0,1,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[12,13,3,2,8,9,15,14,4,5,10,11,1,0,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1775Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1775Generator0 else node1775Generator1) else (if j.val < 3 then node1775Generator2 else node1775Generator3))

def node1776Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,10,11,5,4,7,6,0,1,2,3,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,10,11,5,4,7,6,0,1,2,3,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1776Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[10,11,9,8,14,15,4,5,2,3,0,1,7,6,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,8,9,6,7,13,12,3,2,0,1,15,14,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1776Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,13,12,15,14,8,9,10,11,4,5,6,7,0,1] : Array (Fin 16))[x.val]!
  invFun x := (#[14,15,0,1,10,11,12,13,6,7,8,9,3,2,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1776Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1776Generator0 else (if j.val < 2 then node1776Generator1 else node1776Generator2))

def node1777Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[15,14,12,13,3,2,1,0,7,6,5,4,11,10,9,8] : Array (Fin 16))[x.val]!
  invFun x := (#[7,6,5,4,11,10,9,8,15,14,13,12,2,3,1,0] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1777Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,7,6,5,4,2,3,9,8,14,15,13,12,10,11] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,6,7,5,4,3,2,9,8,14,15,13,12,10,11] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1777Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,12,13,14,15,9,8,11,10,5,4,7,6,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,0,1,11,10,13,12,7,6,9,8,2,3,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1777Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1777Generator0 else (if j.val < 2 then node1777Generator1 else node1777Generator2))

def node1778Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1778Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,2,3,0,1,8,9,10,11,12,13,6,7,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[4,5,2,3,0,1,12,13,6,7,8,9,10,11,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1778Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,2,3,1,0,6,7,12,13,10,11,8,9,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,2,3,0,1,6,7,12,13,10,11,8,9,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1778Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,10,11,12,13,14,15,0,1,2,3,4,5,7,6] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,10,11,12,13,15,14,1,0,2,3,4,5,6,7] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1778Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,4,5,3,2,8,9,6,7,12,13,10,11,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,5,4,2,3,8,9,6,7,12,13,10,11,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1778Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1778Generator0 else node1778Generator1) else (if j.val < 3 then node1778Generator2 else (if j.val < 4 then node1778Generator3 else node1778Generator4)))

def node1779Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,10,11,4,5,6,7,9,8,2,3,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,10,11,4,5,6,7,9,8,2,3,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1779Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,13,12,6,7,8,9,10,11,4,5,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,12,13,6,7,8,9,10,11,5,4,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1779Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,5,4,14,15,9,8,11,10,13,12,6,7,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,0,1,3,2,12,13,7,6,9,8,11,10,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1779Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,11,10,1,0,7,6,12,13,2,3,9,8,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,10,11,0,1,7,6,13,12,3,2,8,9,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1779Generator4 : Equiv.Perm (Fin 16) where
  toFun x := (#[9,8,2,3,5,4,6,7,1,0,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[9,8,2,3,5,4,6,7,1,0,11,10,12,13,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1779Generators (j : Fin 5) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1779Generator0 else node1779Generator1) else (if j.val < 3 then node1779Generator2 else (if j.val < 4 then node1779Generator3 else node1779Generator4)))

def node1780Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1780Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,5,4,14,15,9,8,11,10,13,12,6,7,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,0,1,3,2,12,13,7,6,9,8,11,10,4,5] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1780Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[5,4,11,10,1,0,6,7,12,13,3,2,9,8,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,11,10,1,0,6,7,13,12,3,2,8,9,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1780Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,2,3,5,4,6,7,0,1,11,10,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,2,3,5,4,6,7,0,1,11,10,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1780Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1780Generator0 else node1780Generator1) else (if j.val < 3 then node1780Generator2 else node1780Generator3))

def node1781Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,14,15,4,5,11,10,8,9,6,7,13,12,2,3] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,14,15,4,5,10,11,8,9,7,6,13,12,2,3] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1781Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,11,10,4,5,6,7,8,9,2,3,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,10,11,4,5,6,7,8,9,3,2,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1781Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,4,5,15,14,8,9,10,11,13,12,7,6,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,0,1,2,3,13,12,6,7,8,9,11,10,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1781Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[8,9,2,3,5,4,6,7,0,1,11,10,13,12,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[8,9,2,3,5,4,6,7,0,1,11,10,13,12,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1781Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1781Generator0 else node1781Generator1) else (if j.val < 3 then node1781Generator2 else node1781Generator3))

def node1782Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[2,3,1,0,15,14,5,4,10,11,9,8,6,7,13,12] : Array (Fin 16))[x.val]!
  invFun x := (#[3,2,0,1,7,6,12,13,11,10,8,9,15,14,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1782Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[11,10,8,9,7,6,4,5,2,3,0,1,15,14,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[10,11,8,9,6,7,5,4,2,3,1,0,14,15,13,12] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1782Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[14,15,0,1,10,11,5,4,7,6,9,8,3,2,12,13] : Array (Fin 16))[x.val]!
  invFun x := (#[2,3,13,12,7,6,9,8,11,10,4,5,14,15,0,1] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1782Generators (j : Fin 3) : Equiv.Perm (Fin 16) :=
  (if j.val < 1 then node1782Generator0 else (if j.val < 2 then node1782Generator1 else node1782Generator2))

def node1823Generator0 : Equiv.Perm (Fin 16) where
  toFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1823Generator1 : Equiv.Perm (Fin 16) where
  toFun x := (#[1,0,3,2,13,12,6,7,8,9,10,11,4,5,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[1,0,3,2,12,13,6,7,8,9,10,11,5,4,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1823Generator2 : Equiv.Perm (Fin 16) where
  toFun x := (#[3,2,4,5,15,14,8,9,10,11,12,13,6,7,1,0] : Array (Fin 16))[x.val]!
  invFun x := (#[15,14,1,0,2,3,12,13,6,7,8,9,10,11,5,4] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1823Generator3 : Equiv.Perm (Fin 16) where
  toFun x := (#[4,5,2,3,1,0,6,7,12,13,10,11,8,9,14,15] : Array (Fin 16))[x.val]!
  invFun x := (#[5,4,2,3,0,1,6,7,12,13,10,11,8,9,14,15] : Array (Fin 16))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def node1823Generators (j : Fin 4) : Equiv.Perm (Fin 16) :=
  (if j.val < 2 then (if j.val < 1 then node1823Generator0 else node1823Generator1) else (if j.val < 3 then node1823Generator2 else node1823Generator3))

end SymmetricSubgroupAsymptotics.BinaryActionData16

end
end

end
