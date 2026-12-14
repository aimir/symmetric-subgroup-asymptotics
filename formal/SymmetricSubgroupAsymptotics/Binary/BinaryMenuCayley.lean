module

public import SymmetricSubgroupAsymptotics.GroupTheory.FiniteCayleyGroup
public import SymmetricSubgroupAsymptotics.GroupTheory.FinitePermutationEncoding
public import Mathlib.Order.Fin.Basic
section

@[expose] public section

/-!
# Compact literal action certificate 2T1

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley2T1

def generator0 : Equiv.Perm (Fin 2) where
  toFun x := (#[1,0] : Array (Fin 2))[x.val]!
  invFun x := (#[1,0] : Array (Fin 2))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 1) : Equiv.Perm (Fin 2) :=
  generator0

def codes (i : Fin 2) : Fin (2^2) :=
  (if i.val < 1 then 1 else 2)
def ranks (i : Fin 2) : ℕ :=
  (if i.val < 1 then 1 else 0)
def parents (i : Fin 2) : Fin 2 :=
  (if i.val < 1 then 1 else 1)
def letters (i : Fin 2) : Fin 1 :=
  (if i.val < 1 then 0 else 0)
def nextRow (i : Fin 2) (j : Fin 1) : Fin 2 :=
  ((if i.val < 1 then #[1] else #[0]) : Array (Fin 2))[j.val]!
def prevRow (i : Fin 2) (j : Fin 1) : Fin 2 :=
  ((if i.val < 1 then #[1] else #[0]) : Array (Fin 2))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 2,
    i ≠ 1 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 2,
    i ≠ 1 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 2 where
  rows := codes
  identity := 1
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 2 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 2) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 2 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley2T1

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 4T1

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley4T1

def generator0 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 1) : Equiv.Perm (Fin 4) :=
  generator0

def codes (i : Fin 4) : Fin (4^4) :=
  (if i.val < 2 then (if i.val < 1 then 57 else 78) else (if i.val < 3 then 147 else 228))
def ranks (i : Fin 4) : ℕ :=
  (if i.val < 2 then (if i.val < 1 then 1 else 2) else (if i.val < 3 then 3 else 0))
def parents (i : Fin 4) : Fin 4 :=
  (if i.val < 2 then (if i.val < 1 then 3 else 0) else (if i.val < 3 then 1 else 3))
def letters (i : Fin 4) : Fin 1 :=
  (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 0))
def nextRow (i : Fin 4) (j : Fin 1) : Fin 4 :=
  ((if i.val < 2 then (if i.val < 1 then #[1] else #[2]) else (if i.val < 3 then #[3] else #[0])) : Array (Fin 4))[j.val]!
def prevRow (i : Fin 4) (j : Fin 1) : Fin 4 :=
  ((if i.val < 2 then (if i.val < 1 then #[3] else #[0]) else (if i.val < 3 then #[1] else #[2])) : Array (Fin 4))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 4,
    i ≠ 3 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 4,
    i ≠ 3 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 4 where
  rows := codes
  identity := 3
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 4 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 4) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 4 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley4T1

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 4T2

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley4T2

def generator0 : Equiv.Perm (Fin 4) where
  toFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,2,1,0] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  invFun x := (#[1,0,3,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 4) : Fin (4^4) :=
  (if i.val < 2 then (if i.val < 1 then 27 else 78) else (if i.val < 3 then 177 else 228))
def ranks (i : Fin 4) : ℕ :=
  (if i.val < 2 then (if i.val < 1 then 1 else 3) else (if i.val < 3 then 2 else 0))
def parents (i : Fin 4) : Fin 4 :=
  (if i.val < 2 then (if i.val < 1 then 3 else 0) else (if i.val < 3 then 3 else 3))
def letters (i : Fin 4) : Fin 2 :=
  (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 1 else 0))
def nextRow (i : Fin 4) (j : Fin 2) : Fin 4 :=
  ((if i.val < 2 then (if i.val < 1 then #[3,1] else #[2,0]) else (if i.val < 3 then #[1,3] else #[0,2])) : Array (Fin 4))[j.val]!
def prevRow (i : Fin 4) (j : Fin 2) : Fin 4 :=
  ((if i.val < 2 then (if i.val < 1 then #[3,1] else #[2,0]) else (if i.val < 3 then #[1,3] else #[0,2])) : Array (Fin 4))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 4,
    i ≠ 3 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 4,
    i ≠ 3 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 4 where
  rows := codes
  identity := 3
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 4 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 4) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 4 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley4T2

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 4T3

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley4T3

def generator0 : Equiv.Perm (Fin 4) where
  toFun x := (#[1,2,3,0] : Array (Fin 4))[x.val]!
  invFun x := (#[3,0,1,2] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 4) where
  toFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  invFun x := (#[2,1,0,3] : Array (Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 4) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 8) : Fin (4^4) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 27 else 57) else (if i.val < 3 then 78 else 108)) else (if i.val < 6 then (if i.val < 5 then 147 else 177) else (if i.val < 7 then 198 else 228)))
def ranks (i : Fin 8) : ℕ :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 1) else (if i.val < 3 then 3 else 7)) else (if i.val < 6 then (if i.val < 5 then 6 else 5) else (if i.val < 7 then 2 else 0)))
def parents (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 7) else (if i.val < 3 then 1 else 2)) else (if i.val < 6 then (if i.val < 5 then 2 else 6) else (if i.val < 7 then 7 else 7)))
def letters (i : Fin 8) : Fin 2 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 1 else 0)))
def nextRow (i : Fin 8) (j : Fin 2) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[6,1] else #[2,0]) else (if i.val < 3 then #[4,3] else #[0,2])) else (if i.val < 6 then (if i.val < 5 then #[7,5] else #[3,4]) else (if i.val < 7 then #[5,7] else #[1,6]))) : Array (Fin 8))[j.val]!
def prevRow (i : Fin 8) (j : Fin 2) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[3,1] else #[7,0]) else (if i.val < 3 then #[1,3] else #[5,2])) else (if i.val < 6 then (if i.val < 5 then #[2,5] else #[6,4]) else (if i.val < 7 then #[0,7] else #[4,6]))) : Array (Fin 8))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 8,
    i ≠ 7 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 8,
    i ≠ 7 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 8 where
  rows := codes
  identity := 7
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 8 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 8) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 8 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley4T3

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T1

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T1

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,3,4,5,6,7,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,2,3,4,5,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 1) : Equiv.Perm (Fin 8) :=
  generator0

def codes (i : Fin 8) : Fin (8^8) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2054353 else 2353946) else (if i.val < 3 then 4488547 else 6852524)) else (if i.val < 6 then (if i.val < 5 then 9245173 else 11641406) else (if i.val < 7 then 14038087 else 16434824)))
def ranks (i : Fin 8) : ℕ :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 2) else (if i.val < 3 then 3 else 4)) else (if i.val < 6 then (if i.val < 5 then 5 else 6) else (if i.val < 7 then 7 else 0)))
def parents (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 7 else 0) else (if i.val < 3 then 1 else 2)) else (if i.val < 6 then (if i.val < 5 then 3 else 4) else (if i.val < 7 then 5 else 7)))
def letters (i : Fin 8) : Fin 1 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 0 else 0)))
def nextRow (i : Fin 8) (j : Fin 1) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1] else #[2]) else (if i.val < 3 then #[3] else #[4])) else (if i.val < 6 then (if i.val < 5 then #[5] else #[6]) else (if i.val < 7 then #[7] else #[0]))) : Array (Fin 8))[j.val]!
def prevRow (i : Fin 8) (j : Fin 1) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[7] else #[0]) else (if i.val < 3 then #[1] else #[2])) else (if i.val < 6 then (if i.val < 5 then #[3] else #[4]) else (if i.val < 7 then #[5] else #[6]))) : Array (Fin 8))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 8,
    i ≠ 7 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 8,
    i ≠ 7 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 8 where
  rows := codes
  identity := 7
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 8 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 8) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 8 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T1

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T2

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T2

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,7,4,5,6,3,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,6,3,4,5,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 8) : Fin (8^8) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1006033 else 3271226) else (if i.val < 3 then 5651527 else 6852524)) else (if i.val < 6 then (if i.val < 5 then 10293493 else 10724126) else (if i.val < 7 then 12875107 else 16434824)))
def ranks (i : Fin 8) : ℕ :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 3) else (if i.val < 3 then 5 else 2)) else (if i.val < 6 then (if i.val < 5 then 4 else 6) else (if i.val < 7 then 7 else 0)))
def parents (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 7 else 0) else (if i.val < 3 then 1 else 7)) else (if i.val < 6 then (if i.val < 5 then 0 else 1) else (if i.val < 7 then 2 else 7)))
def letters (i : Fin 8) : Fin 2 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 1 else 1) else (if i.val < 7 then 1 else 0)))
def nextRow (i : Fin 8) (j : Fin 2) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,4] else #[2,5]) else (if i.val < 3 then #[7,6] else #[4,7])) else (if i.val < 6 then (if i.val < 5 then #[5,0] else #[6,1]) else (if i.val < 7 then #[3,2] else #[0,3]))) : Array (Fin 8))[j.val]!
def prevRow (i : Fin 8) (j : Fin 2) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[7,4] else #[0,5]) else (if i.val < 3 then #[1,6] else #[6,7])) else (if i.val < 6 then (if i.val < 5 then #[3,0] else #[4,1]) else (if i.val < 7 then #[5,2] else #[2,3]))) : Array (Fin 8))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 8,
    i ≠ 7 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 8,
    i ≠ 7 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 8 where
  rows := codes
  identity := 7
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 8 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 8) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 8 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T2

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T3

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T3

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  invFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else (if j.val < 2 then generator1 else generator2))

def codes (i : Fin 8) : Fin (8^8) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1521751 else 3271226) else (if i.val < 3 then 5135809 else 6852524)) else (if i.val < 6 then (if i.val < 5 then 8745331 else 10724126) else (if i.val < 7 then 14423269 else 16434824)))
def ranks (i : Fin 8) : ℕ :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 2) else (if i.val < 3 then 4 else 3)) else (if i.val < 6 then (if i.val < 5 then 5 else 6) else (if i.val < 7 then 7 else 0)))
def parents (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 7 else 7) else (if i.val < 3 then 0 else 7)) else (if i.val < 6 then (if i.val < 5 then 0 else 1) else (if i.val < 7 then 2 else 7)))
def letters (i : Fin 8) : Fin 3 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 1 else 2)) else (if i.val < 6 then (if i.val < 5 then 2 else 2) else (if i.val < 7 then 2 else 0)))
def nextRow (i : Fin 8) (j : Fin 3) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[7,2,4] else #[2,7,5]) else (if i.val < 3 then #[1,0,6] else #[4,5,7])) else (if i.val < 6 then (if i.val < 5 then #[3,6,0] else #[6,3,1]) else (if i.val < 7 then #[5,4,2] else #[0,1,3]))) : Array (Fin 8))[j.val]!
def prevRow (i : Fin 8) (j : Fin 3) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[7,2,4] else #[2,7,5]) else (if i.val < 3 then #[1,0,6] else #[4,5,7])) else (if i.val < 6 then (if i.val < 5 then #[3,6,0] else #[6,3,1]) else (if i.val < 7 then #[5,4,2] else #[0,1,3]))) : Array (Fin 8))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 8,
    i ≠ 7 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 8,
    i ≠ 7 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 8 where
  rows := codes
  identity := 7
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 8 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 8) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 8 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T3

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T4

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T4

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,7,4,5,6,3,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,6,3,4,5,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[5,4,3,2,1,0,7,6] : Array (Fin 8))[x.val]!
  invFun x := (#[5,4,3,2,1,0,7,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 8) : Fin (8^8) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1006033 else 3271226) else (if i.val < 3 then 5651527 else 6336302)) else (if i.val < 6 then (if i.val < 5 then 8745331 else 11240348) else (if i.val < 7 then 14423269 else 16434824)))
def ranks (i : Fin 8) : ℕ :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 3) else (if i.val < 3 then 6 else 4)) else (if i.val < 6 then (if i.val < 5 then 7 else 5) else (if i.val < 7 then 2 else 0)))
def parents (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 7 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 1 else 6) else (if i.val < 7 then 7 else 7)))
def letters (i : Fin 8) : Fin 2 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 1 else 0) else (if i.val < 7 then 1 else 0)))
def nextRow (i : Fin 8) (j : Fin 2) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,3] else #[2,4]) else (if i.val < 3 then #[7,5] else #[6,0])) else (if i.val < 6 then (if i.val < 5 then #[3,1] else #[4,2]) else (if i.val < 7 then #[5,7] else #[0,6]))) : Array (Fin 8))[j.val]!
def prevRow (i : Fin 8) (j : Fin 2) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[7,3] else #[0,4]) else (if i.val < 3 then #[1,5] else #[4,0])) else (if i.val < 6 then (if i.val < 5 then #[5,1] else #[6,2]) else (if i.val < 7 then #[3,7] else #[2,6]))) : Array (Fin 8))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 8,
    i ≠ 7 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 8,
    i ≠ 7 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 8 where
  rows := codes
  identity := 7
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 8 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 8) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 8 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T4

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T5

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T5

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,7,4,5,6,3,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,6,3,4,5,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[6,5,4,1,0,7,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,3,6,7,2,1,0,5] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 8) : Fin (8^8) :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1006033 else 3271226) else (if i.val < 3 then 5651527 else 7045934)) else (if i.val < 6 then (if i.val < 5 then 10229107 else 10530716) else (if i.val < 7 then 12939493 else 16434824)))
def ranks (i : Fin 8) : ℕ :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 3) else (if i.val < 3 then 6 else 2)) else (if i.val < 6 then (if i.val < 5 then 4 else 7) else (if i.val < 7 then 5 else 0)))
def parents (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 7 else 0) else (if i.val < 3 then 1 else 7)) else (if i.val < 6 then (if i.val < 5 then 0 else 1) else (if i.val < 7 then 3 else 7)))
def letters (i : Fin 8) : Fin 2 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 1 else 1) else (if i.val < 7 then 0 else 0)))
def nextRow (i : Fin 8) (j : Fin 2) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,4] else #[2,5]) else (if i.val < 3 then #[7,6] else #[6,1])) else (if i.val < 6 then (if i.val < 5 then #[3,2] else #[4,7]) else (if i.val < 7 then #[5,0] else #[0,3]))) : Array (Fin 8))[j.val]!
def prevRow (i : Fin 8) (j : Fin 2) : Fin 8 :=
  ((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[7,6] else #[0,3]) else (if i.val < 3 then #[1,4] else #[4,7])) else (if i.val < 6 then (if i.val < 5 then #[5,0] else #[6,1]) else (if i.val < 7 then #[3,2] else #[2,5]))) : Array (Fin 8))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 8,
    i ≠ 7 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 8,
    i ≠ 7 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 8 where
  rows := codes
  identity := 7
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 8 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 8) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 8 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T5

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T6

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T6

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,3,4,5,6,7,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,2,3,4,5,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[5,4,3,2,1,0,7,6] : Array (Fin 8))[x.val]!
  invFun x := (#[5,4,3,2,1,0,7,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 16) : Fin (8^8) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 342391 else 2054353) else (if i.val < 3 then 2353946 else 2739128)) else (if i.val < 6 then (if i.val < 5 then 4488547 else 5135809) else (if i.val < 7 then 6852524 else 7532042))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 9245173 else 9924691) else (if i.val < 11 then 11641406 else 12288668)) else (if i.val < 14 then (if i.val < 13 then 14038087 else 14423269) else (if i.val < 15 then 14722862 else 16434824))))
def ranks (i : Fin 16) : ℕ :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 7 else 1) else (if i.val < 3 then 3 else 11)) else (if i.val < 6 then (if i.val < 5 then 6 else 15) else (if i.val < 7 then 10 else 12))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 14 else 8) else (if i.val < 11 then 13 else 5)) else (if i.val < 14 then (if i.val < 13 then 9 else 2) else (if i.val < 15 then 4 else 0))))
def parents (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 15) else (if i.val < 3 then 1 else 4)) else (if i.val < 6 then (if i.val < 5 then 2 else 6) else (if i.val < 7 then 4 else 9))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 6 else 11) else (if i.val < 11 then 9 else 13)) else (if i.val < 14 then (if i.val < 13 then 11 else 15) else (if i.val < 15 then 1 else 15))))
def letters (i : Fin 16) : Fin 2 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 1) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 1 else 0)) else (if i.val < 14 then (if i.val < 13 then 1 else 1) else (if i.val < 15 then 1 else 0))))
def nextRow (i : Fin 16) (j : Fin 2) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[14,2] else #[2,14]) else (if i.val < 3 then #[4,0] else #[0,4])) else (if i.val < 6 then (if i.val < 5 then #[6,3] else #[3,6]) else (if i.val < 7 then #[8,5] else #[5,8]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[10,7] else #[7,10]) else (if i.val < 11 then #[12,9] else #[9,12])) else (if i.val < 14 then (if i.val < 13 then #[15,11] else #[11,15]) else (if i.val < 15 then #[13,1] else #[1,13])))) : Array (Fin 16))[j.val]!
def prevRow (i : Fin 16) (j : Fin 2) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[3,2] else #[15,14]) else (if i.val < 3 then #[1,0] else #[5,4])) else (if i.val < 6 then (if i.val < 5 then #[2,3] else #[7,6]) else (if i.val < 7 then #[4,5] else #[9,8]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[6,7] else #[11,10]) else (if i.val < 11 then #[8,9] else #[13,12])) else (if i.val < 14 then (if i.val < 13 then #[10,11] else #[14,15]) else (if i.val < 15 then #[0,1] else #[12,13])))) : Array (Fin 16))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 16,
    i ≠ 15 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 16,
    i ≠ 15 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 16 where
  rows := codes
  identity := 15
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 16 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 16) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 16 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T6

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T7

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T7

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,3,4,5,6,7,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,2,3,4,5,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 16) : Fin (8^8) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 989653 else 2054353) else (if i.val < 3 then 2353946 else 3385886)) else (if i.val < 6 then (if i.val < 5 then 4488547 else 5520487) else (if i.val < 7 then 6852524 else 7917224))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 9245173 else 10309873) else (if i.val < 11 then 10609466 else 11641406)) else (if i.val < 14 then (if i.val < 13 then 13006147 else 14038087) else (if i.val < 15 then 15370124 else 16434824))))
def ranks (i : Fin 16) : ℕ :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 1) else (if i.val < 3 then 3 else 7)) else (if i.val < 6 then (if i.val < 5 then 6 else 11) else (if i.val < 7 then 10 else 14))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 9 else 5) else (if i.val < 11 then 8 else 13)) else (if i.val < 14 then (if i.val < 13 then 12 else 15) else (if i.val < 15 then 2 else 0))))
def parents (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 15) else (if i.val < 3 then 1 else 2)) else (if i.val < 6 then (if i.val < 5 then 2 else 4) else (if i.val < 7 then 4 else 6))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 9 else 14) else (if i.val < 11 then 0 else 10)) else (if i.val < 14 then (if i.val < 13 then 3 else 12) else (if i.val < 15 then 15 else 15))))
def letters (i : Fin 16) : Fin 2 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 1) else (if i.val < 7 then 0 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 0) else (if i.val < 11 then 0 else 1)) else (if i.val < 14 then (if i.val < 13 then 0 else 1) else (if i.val < 15 then 1 else 0))))
def nextRow (i : Fin 16) (j : Fin 2) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[10,1] else #[2,0]) else (if i.val < 3 then #[4,3] else #[12,2])) else (if i.val < 6 then (if i.val < 5 then #[6,5] else #[14,4]) else (if i.val < 7 then #[8,7] else #[0,6]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[11,9] else #[3,8]) else (if i.val < 11 then #[5,11] else #[13,10])) else (if i.val < 14 then (if i.val < 13 then #[7,13] else #[15,12]) else (if i.val < 15 then #[9,15] else #[1,14])))) : Array (Fin 16))[j.val]!
def prevRow (i : Fin 16) (j : Fin 2) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[7,1] else #[15,0]) else (if i.val < 3 then #[1,3] else #[9,2])) else (if i.val < 6 then (if i.val < 5 then #[2,5] else #[10,4]) else (if i.val < 7 then #[4,7] else #[12,6]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[6,9] else #[14,8]) else (if i.val < 11 then #[0,11] else #[8,10])) else (if i.val < 14 then (if i.val < 13 then #[3,13] else #[11,12]) else (if i.val < 15 then #[5,15] else #[13,14])))) : Array (Fin 16))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 16,
    i ≠ 15 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 16,
    i ≠ 15 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 16 where
  rows := codes
  identity := 15
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 16 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 16) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 16 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T7

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T8

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T8

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,3,4,5,6,7,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,2,3,4,5,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,5,0,3,6,1,4,7] : Array (Fin 8))[x.val]!
  invFun x := (#[2,5,0,3,6,1,4,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 16) : Fin (8^8) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1407091 else 2054353) else (if i.val < 3 then 2353946 else 3771068)) else (if i.val < 6 then (if i.val < 5 then 4488547 else 6167749) else (if i.val < 7 then 6467342 else 6852524))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8859991 else 9245173) else (if i.val < 11 then 11256728 else 11641406)) else (if i.val < 14 then (if i.val < 13 then 13391329 else 14038087) else (if i.val < 15 then 15787562 else 16434824))))
def ranks (i : Fin 16) : ℕ :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 1) else (if i.val < 3 then 3 else 7)) else (if i.val < 6 then (if i.val < 5 then 6 else 5) else (if i.val < 7 then 8 else 10))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 11 else 14) else (if i.val < 11 then 9 else 13)) else (if i.val < 14 then (if i.val < 13 then 12 else 15) else (if i.val < 15 then 2 else 0))))
def parents (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 15) else (if i.val < 3 then 1 else 2)) else (if i.val < 6 then (if i.val < 5 then 2 else 14) else (if i.val < 7 then 0 else 4))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 3 else 7) else (if i.val < 11 then 5 else 10)) else (if i.val < 14 then (if i.val < 13 then 6 else 12) else (if i.val < 15 then 15 else 15))))
def letters (i : Fin 16) : Fin 2 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 0 else 1)) else (if i.val < 14 then (if i.val < 13 then 0 else 1) else (if i.val < 15 then 1 else 0))))
def nextRow (i : Fin 16) (j : Fin 2) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[6,1] else #[2,0]) else (if i.val < 3 then #[4,3] else #[8,2])) else (if i.val < 6 then (if i.val < 5 then #[7,5] else #[10,4]) else (if i.val < 7 then #[12,7] else #[9,6]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[14,9] else #[11,8]) else (if i.val < 11 then #[0,11] else #[13,10])) else (if i.val < 14 then (if i.val < 13 then #[3,13] else #[15,12]) else (if i.val < 15 then #[5,15] else #[1,14])))) : Array (Fin 16))[j.val]!
def prevRow (i : Fin 16) (j : Fin 2) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[10,1] else #[15,0]) else (if i.val < 3 then #[1,3] else #[12,2])) else (if i.val < 6 then (if i.val < 5 then #[2,5] else #[14,4]) else (if i.val < 7 then #[0,7] else #[4,6]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[3,9] else #[7,8]) else (if i.val < 11 then #[5,11] else #[9,10])) else (if i.val < 14 then (if i.val < 13 then #[6,13] else #[11,12]) else (if i.val < 15 then #[8,15] else #[13,14])))) : Array (Fin 16))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 16,
    i ≠ 15 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 16,
    i ≠ 15 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 16 where
  rows := codes
  identity := 15
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 16 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 16) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 16 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T8

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T9

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T9

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  invFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,4,3,6,5,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,4,3,6,5,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 4) : Equiv.Perm (Fin 8) :=
  (if j.val < 2 then (if j.val < 1 then generator0 else generator1) else (if j.val < 3 then generator2 else generator3))

def codes (i : Fin 16) : Fin (8^8) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1521751 else 1754711) else (if i.val < 3 then 3038266 else 3271226)) else (if i.val < 6 then (if i.val < 5 then 5135809 else 5368769) else (if i.val < 7 then 6648236 else 6852524))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8745331 else 8949619) else (if i.val < 11 then 10724126 else 12326174)) else (if i.val < 14 then (if i.val < 13 then 12821221 else 14423269) else (if i.val < 15 then 16201864 else 16434824))))
def ranks (i : Fin 16) : ℕ :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 7) else (if i.val < 3 then 9 else 2)) else (if i.val < 6 then (if i.val < 5 then 5 else 13) else (if i.val < 7 then 10 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 6 else 11) else (if i.val < 11 then 8 else 14)) else (if i.val < 14 then (if i.val < 13 then 15 else 12) else (if i.val < 15 then 4 else 0))))
def parents (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 15 else 0) else (if i.val < 3 then 3 else 15)) else (if i.val < 6 then (if i.val < 5 then 0 else 4) else (if i.val < 7 then 7 else 15))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 14) else (if i.val < 11 then 3 else 10)) else (if i.val < 14 then (if i.val < 13 then 2 else 4) else (if i.val < 15 then 15 else 15))))
def letters (i : Fin 16) : Fin 4 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 3) else (if i.val < 3 then 3 else 1)) else (if i.val < 6 then (if i.val < 5 then 1 else 3) else (if i.val < 7 then 3 else 2))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2 else 2) else (if i.val < 11 then 2 else 3)) else (if i.val < 14 then (if i.val < 13 then 2 else 2) else (if i.val < 15 then 3 else 0))))
def nextRow (i : Fin 16) (j : Fin 4) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[15,4,8,1] else #[14,5,6,0]) else (if i.val < 3 then #[5,14,12,3] else #[4,15,10,2])) else (if i.val < 6 then (if i.val < 5 then #[3,0,13,5] else #[2,1,11,4]) else (if i.val < 7 then #[9,11,1,7] else #[8,10,15,6]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[7,13,0,9] else #[6,12,14,8]) else (if i.val < 11 then #[13,7,3,11] else #[12,6,5,10])) else (if i.val < 14 then (if i.val < 13 then #[11,9,2,13] else #[10,8,4,12]) else (if i.val < 15 then #[1,2,9,15] else #[0,3,7,14])))) : Array (Fin 16))[j.val]!
def prevRow (i : Fin 16) (j : Fin 4) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[15,4,8,1] else #[14,5,6,0]) else (if i.val < 3 then #[5,14,12,3] else #[4,15,10,2])) else (if i.val < 6 then (if i.val < 5 then #[3,0,13,5] else #[2,1,11,4]) else (if i.val < 7 then #[9,11,1,7] else #[8,10,15,6]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[7,13,0,9] else #[6,12,14,8]) else (if i.val < 11 then #[13,7,3,11] else #[12,6,5,10])) else (if i.val < 14 then (if i.val < 13 then #[11,9,2,13] else #[10,8,4,12]) else (if i.val < 15 then #[1,2,9,15] else #[0,3,7,14])))) : Array (Fin 16))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 16,
    i ≠ 15 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 16,
    i ≠ 15 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 16 where
  rows := codes
  identity := 15
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 16 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 16) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 16 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T9

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T10

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T10

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,7,4,5,6,3,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,6,3,4,5,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 16) : Fin (8^8) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1006033 else 2037973) else (if i.val < 3 then 2206526 else 3271226)) else (if i.val < 6 then (if i.val < 5 then 4619587 else 5651527) else (if i.val < 7 then 6852524 else 7917224))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 9261553 else 10293493) else (if i.val < 11 then 10724126 else 11788826)) else (if i.val < 14 then (if i.val < 13 then 12875107 else 13907047) else (if i.val < 15 then 15370124 else 16434824))))
def ranks (i : Fin 16) : ℕ :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 4) else (if i.val < 3 then 7 else 5)) else (if i.val < 6 then (if i.val < 5 then 12 else 9) else (if i.val < 7 then 15 else 14))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 3 else 6) else (if i.val < 11 then 10 else 8)) else (if i.val < 14 then (if i.val < 13 then 13 else 11) else (if i.val < 15 then 1 else 0))))
def parents (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 15 else 0) else (if i.val < 3 then 8 else 0)) else (if i.val < 6 then (if i.val < 5 then 11 else 3) else (if i.val < 7 then 12 else 4))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 14 else 8) else (if i.val < 11 then 9 else 1)) else (if i.val < 14 then (if i.val < 13 then 10 else 2) else (if i.val < 15 then 15 else 15))))
def letters (i : Fin 16) : Fin 2 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 1 else 1)) else (if i.val < 6 then (if i.val < 5 then 1 else 1) else (if i.val < 7 then 1 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 0) else (if i.val < 11 then 1 else 1)) else (if i.val < 14 then (if i.val < 13 then 1 else 1) else (if i.val < 15 then 0 else 0))))
def nextRow (i : Fin 16) (j : Fin 2) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,3] else #[0,11]) else (if i.val < 3 then #[3,13] else #[2,5])) else (if i.val < 6 then (if i.val < 5 then #[5,7] else #[4,15]) else (if i.val < 7 then #[7,9] else #[6,1]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[9,2] else #[8,10]) else (if i.val < 11 then #[11,12] else #[10,4])) else (if i.val < 14 then (if i.val < 13 then #[13,6] else #[12,14]) else (if i.val < 15 then #[15,8] else #[14,0])))) : Array (Fin 16))[j.val]!
def prevRow (i : Fin 16) (j : Fin 2) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,15] else #[0,7]) else (if i.val < 3 then #[3,8] else #[2,0])) else (if i.val < 6 then (if i.val < 5 then #[5,11] else #[4,3]) else (if i.val < 7 then #[7,12] else #[6,4]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[9,14] else #[8,6]) else (if i.val < 11 then #[11,9] else #[10,1])) else (if i.val < 14 then (if i.val < 13 then #[13,10] else #[12,2]) else (if i.val < 15 then #[15,13] else #[14,5])))) : Array (Fin 16))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 16,
    i ≠ 15 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 16,
    i ≠ 15 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 16 where
  rows := codes
  identity := 15
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 16 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 16) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 16 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T10

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T11

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T11

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,3,4,5,6,7,0,1] : Array (Fin 8))[x.val]!
  invFun x := (#[6,7,0,1,2,3,4,5] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[3,2,5,4,7,6,1,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,6,1,0,3,2,5,4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else (if j.val < 2 then generator1 else generator2))

def codes (i : Fin 16) : Fin (8^8) :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 489811 else 1521751) else (if i.val < 3 then 2353946 else 3385886)) else (if i.val < 6 then (if i.val < 5 then 4988389 else 6053089) else (if i.val < 7 then 6852524 else 7917224))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8745331 else 9777271) else (if i.val < 11 then 10609466 else 11641406)) else (if i.val < 14 then (if i.val < 13 then 13505989 else 14570689) else (if i.val < 15 then 15370124 else 16434824))))
def ranks (i : Fin 16) : ℕ :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 3 else 8) else (if i.val < 3 then 2 else 4)) else (if i.val < 6 then (if i.val < 5 then 7 else 13) else (if i.val < 7 then 6 else 9))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 5 else 11) else (if i.val < 11 then 14 else 12)) else (if i.val < 14 then (if i.val < 13 then 10 else 15) else (if i.val < 15 then 1 else 0))))
def parents (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 15 else 0) else (if i.val < 3 then 15 else 14)) else (if i.val < 6 then (if i.val < 5 then 2 else 4) else (if i.val < 7 then 2 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 14 else 8) else (if i.val < 11 then 7 else 6)) else (if i.val < 14 then (if i.val < 13 then 3 else 12) else (if i.val < 15 then 15 else 15))))
def letters (i : Fin 16) : Fin 3 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 0) else (if i.val < 3 then 1 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 1 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2 else 0) else (if i.val < 11 then 1 else 1)) else (if i.val < 14 then (if i.val < 13 then 2 else 0) else (if i.val < 15 then 0 else 0))))
def nextRow (i : Fin 16) (j : Fin 3) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,4,6] else #[0,5,14]) else (if i.val < 3 then #[3,6,4] else #[2,7,12])) else (if i.val < 6 then (if i.val < 5 then #[5,9,11] else #[4,8,3]) else (if i.val < 7 then #[7,11,9] else #[6,10,1]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[9,12,7] else #[8,13,15]) else (if i.val < 11 then #[11,14,5] else #[10,15,13])) else (if i.val < 14 then (if i.val < 13 then #[13,1,10] else #[12,0,2]) else (if i.val < 15 then #[15,3,8] else #[14,2,0])))) : Array (Fin 16))[j.val]!
def prevRow (i : Fin 16) (j : Fin 3) : Fin 16 :=
  ((if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,13,15] else #[0,12,7]) else (if i.val < 3 then #[3,15,13] else #[2,14,5])) else (if i.val < 6 then (if i.val < 5 then #[5,0,2] else #[4,1,10]) else (if i.val < 7 then #[7,2,0] else #[6,3,8]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[9,5,14] else #[8,4,6]) else (if i.val < 11 then #[11,7,12] else #[10,6,4])) else (if i.val < 14 then (if i.val < 13 then #[13,8,3] else #[12,9,11]) else (if i.val < 15 then #[15,10,1] else #[14,11,9])))) : Array (Fin 16))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 16,
    i ≠ 15 → ranks (parents i) < ranks i := (by decide +kernel)
theorem parent_next_checked : ∀ i : Fin 16,
    i ≠ 15 → nextRow (parents i) (letters i) = i := (by decide +kernel)

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 16 where
  rows := codes
  identity := 15
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (by decide +kernel)
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 16 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (by decide +kernel)

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 16) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 16 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T11

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T15

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T15

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,3,4,5,6,7,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,2,3,4,5,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[5,4,3,2,1,0,7,6] : Array (Fin 8))[x.val]!
  invFun x := (#[5,4,3,2,1,0,7,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else (if j.val < 2 then generator1 else generator2))

def codes (i : Fin 32) : Fin (8^8) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 342391 else 989653) else (if i.val < 3 then 1407091 else 2054353)) else (if i.val < 6 then (if i.val < 5 then 2353946 else 2739128) else (if i.val < 7 then 3385886 else 3771068))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4488547 else 5135809) else (if i.val < 11 then 5520487 else 6167749)) else (if i.val < 14 then (if i.val < 13 then 6467342 else 6852524) else (if i.val < 15 then 7532042 else 7917224)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8859991 else 9245173) else (if i.val < 19 then 9924691 else 10309873)) else (if i.val < 22 then (if i.val < 21 then 10609466 else 11256728) else (if i.val < 23 then 11641406 else 12288668))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 13006147 else 13391329) else (if i.val < 27 then 14038087 else 14423269)) else (if i.val < 30 then (if i.val < 29 then 14722862 else 15370124) else (if i.val < 31 then 15787562 else 16434824)))))
def ranks (i : Fin 32) : ℕ :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 13 else 5) else (if i.val < 3 then 29 else 1)) else (if i.val < 6 then (if i.val < 5 then 4 else 26) else (if i.val < 7 then 12 else 22))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 11 else 19) else (if i.val < 11 then 25 else 8)) else (if i.val < 14 then (if i.val < 13 then 15 else 24) else (if i.val < 15 then 31 else 23)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 28 else 17) else (if i.val < 19 then 20 else 7)) else (if i.val < 22 then (if i.val < 21 then 14 else 18) else (if i.val < 23 then 30 else 9))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 27 else 10) else (if i.val < 27 then 21 else 3)) else (if i.val < 30 then (if i.val < 29 then 6 else 2) else (if i.val < 31 then 16 else 0)))))
def parents (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 3) else (if i.val < 3 then 0 else 31)) else (if i.val < 6 then (if i.val < 5 then 3 else 8) else (if i.val < 7 then 4 else 25))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 11) else (if i.val < 11 then 8 else 29)) else (if i.val < 14 then (if i.val < 13 then 1 else 8) else (if i.val < 15 then 12 else 25)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 6 else 19) else (if i.val < 19 then 23 else 29)) else (if i.val < 22 then (if i.val < 21 then 1 else 11) else (if i.val < 23 then 20 else 27))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 6 else 27) else (if i.val < 27 then 23 else 31)) else (if i.val < 30 then (if i.val < 29 then 3 else 31) else (if i.val < 31 then 28 else 31)))))
def letters (i : Fin 32) : Fin 3 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 1) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 1 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 1) else (if i.val < 11 then 1 else 2)) else (if i.val < 14 then (if i.val < 13 then 2 else 0) else (if i.val < 15 then 1 else 2)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 2 else 1) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 1 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 1) else (if i.val < 27 then 2 else 2)) else (if i.val < 30 then (if i.val < 29 then 2 else 1) else (if i.val < 31 then 1 else 0)))))
def nextRow (i : Fin 32) (j : Fin 3) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[28,2,4] else #[20,3,12]) else (if i.val < 3 then #[12,0,20] else #[4,1,28])) else (if i.val < 6 then (if i.val < 5 then #[8,6,0] else #[0,7,8]) else (if i.val < 7 then #[24,4,16] else #[16,5,24]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[13,10,5] else #[5,11,13]) else (if i.val < 11 then #[29,8,21] else #[21,9,29])) else (if i.val < 14 then (if i.val < 13 then #[25,14,1] else #[17,15,9]) else (if i.val < 15 then #[9,12,17] else #[1,13,25])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[30,18,6] else #[22,19,14]) else (if i.val < 19 then #[14,16,22] else #[6,17,30])) else (if i.val < 22 then (if i.val < 21 then #[10,22,2] else #[2,23,10]) else (if i.val < 23 then #[26,20,18] else #[18,21,26]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[15,26,7] else #[7,27,15]) else (if i.val < 27 then #[31,24,23] else #[23,25,31])) else (if i.val < 30 then (if i.val < 29 then #[27,30,3] else #[19,31,11]) else (if i.val < 31 then #[11,28,19] else #[3,29,27]))))) : Array (Fin 32))[j.val]!
def prevRow (i : Fin 32) (j : Fin 3) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[5,2,4] else #[15,3,12]) else (if i.val < 3 then #[21,0,20] else #[31,1,28])) else (if i.val < 6 then (if i.val < 5 then #[3,6,0] else #[9,7,8]) else (if i.val < 7 then #[19,4,16] else #[25,5,24]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[4,10,5] else #[14,11,13]) else (if i.val < 11 then #[20,8,21] else #[30,9,29])) else (if i.val < 14 then (if i.val < 13 then #[2,14,1] else #[8,15,9]) else (if i.val < 15 then #[18,12,17] else #[24,13,25])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[7,18,6] else #[13,19,14]) else (if i.val < 19 then #[23,16,22] else #[29,17,30])) else (if i.val < 22 then (if i.val < 21 then #[1,22,2] else #[11,23,10]) else (if i.val < 23 then #[17,20,18] else #[27,21,26]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[6,26,7] else #[12,27,15]) else (if i.val < 27 then #[22,24,23] else #[28,25,31])) else (if i.val < 30 then (if i.val < 29 then #[0,30,3] else #[10,31,11]) else (if i.val < 31 then #[16,28,19] else #[26,29,27]))))) : Array (Fin 32))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 32,
    i ≠ 31 → ranks (parents i) < ranks i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem parent_next_checked : ∀ i : Fin 32,
    i ≠ 31 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 32 where
  rows := codes
  identity := 31
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 32 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 32) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 32 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T15

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T16

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T16

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,3,4,5,6,7,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,2,3,4,5,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 32) : Fin (8^8) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 874993 else 989653) else (if i.val < 3 then 1906933 else 2054353)) else (if i.val < 6 then (if i.val < 5 then 2206526 else 2353946) else (if i.val < 7 then 3271226 else 3385886))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4488547 else 4603207) else (if i.val < 11 then 5520487 else 5667907)) else (if i.val < 14 then (if i.val < 13 then 6852524 else 6999944) else (if i.val < 15 then 7917224 else 8031884)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 9245173 else 9392593) else (if i.val < 19 then 10309873 else 10424533)) else (if i.val < 22 then (if i.val < 21 then 10609466 else 10724126) else (if i.val < 23 then 11641406 else 11788826))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12858727 else 13006147) else (if i.val < 27 then 13923427 else 14038087)) else (if i.val < 30 then (if i.val < 29 then 15255464 else 15370124) else (if i.val < 31 then 16287404 else 16434824)))))
def ranks (i : Fin 32) : ℕ :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 6) else (if i.val < 3 then 3 else 2)) else (if i.val < 6 then (if i.val < 5 then 8 else 5) else (if i.val < 7 then 9 else 14))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 10 else 16) else (if i.val < 11 then 20 else 17)) else (if i.val < 14 then (if i.val < 13 then 18 else 25) else (if i.val < 15 then 28 else 23)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 26 else 29) else (if i.val < 19 then 31 else 30)) else (if i.val < 22 then (if i.val < 21 then 11 else 7) else (if i.val < 23 then 12 else 19))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 15 else 22) else (if i.val < 27 then 13 else 21)) else (if i.val < 30 then (if i.val < 29 then 1 else 27) else (if i.val < 31 then 24 else 0)))))
def parents (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 3 else 2) else (if i.val < 3 then 28 else 31)) else (if i.val < 6 then (if i.val < 5 then 0 else 3) else (if i.val < 7 then 5 else 4))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 5 else 6) else (if i.val < 11 then 20 else 8)) else (if i.val < 14 then (if i.val < 13 then 8 else 11) else (if i.val < 15 then 25 else 26)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 12 else 15) else (if i.val < 19 then 29 else 30)) else (if i.val < 22 then (if i.val < 21 then 1 else 2) else (if i.val < 23 then 21 else 20))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 4 else 26) else (if i.val < 27 then 21 else 22)) else (if i.val < 30 then (if i.val < 29 then 31 else 10) else (if i.val < 31 then 24 else 31)))))
def letters (i : Fin 32) : Fin 2 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 1)) else (if i.val < 6 then (if i.val < 5 then 1 else 1) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 1) else (if i.val < 11 then 1 else 0)) else (if i.val < 14 then (if i.val < 13 then 1 else 1) else (if i.val < 15 then 1 else 1)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 1 else 1) else (if i.val < 19 then 1 else 1)) else (if i.val < 22 then (if i.val < 21 then 1 else 1) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 0) else (if i.val < 27 then 1 else 1)) else (if i.val < 30 then (if i.val < 29 then 0 else 1) else (if i.val < 31 then 1 else 0)))))
def nextRow (i : Fin 32) (j : Fin 2) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[3,4] else #[2,20]) else (if i.val < 3 then #[1,21] else #[0,5])) else (if i.val < 6 then (if i.val < 5 then #[7,24] else #[6,8]) else (if i.val < 7 then #[5,9] else #[4,25]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[11,12] else #[10,28]) else (if i.val < 11 then #[9,29] else #[8,13])) else (if i.val < 14 then (if i.val < 13 then #[15,16] else #[14,0]) else (if i.val < 15 then #[13,1] else #[12,17])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[19,22] else #[18,6]) else (if i.val < 19 then #[17,7] else #[16,23])) else (if i.val < 22 then (if i.val < 21 then #[23,10] else #[22,26]) else (if i.val < 23 then #[21,27] else #[20,11]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[27,30] else #[26,14]) else (if i.val < 27 then #[25,15] else #[24,31])) else (if i.val < 30 then (if i.val < 29 then #[31,2] else #[30,18]) else (if i.val < 31 then #[29,19] else #[28,3]))))) : Array (Fin 32))[j.val]!
def prevRow (i : Fin 32) (j : Fin 2) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[3,13] else #[2,14]) else (if i.val < 3 then #[1,28] else #[0,31])) else (if i.val < 6 then (if i.val < 5 then #[7,0] else #[6,3]) else (if i.val < 7 then #[5,17] else #[4,18]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[11,5] else #[10,6]) else (if i.val < 11 then #[9,20] else #[8,23])) else (if i.val < 14 then (if i.val < 13 then #[15,8] else #[14,11]) else (if i.val < 15 then #[13,25] else #[12,26])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[19,12] else #[18,15]) else (if i.val < 19 then #[17,29] else #[16,30])) else (if i.val < 22 then (if i.val < 21 then #[23,1] else #[22,2]) else (if i.val < 23 then #[21,16] else #[20,19]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[27,4] else #[26,7]) else (if i.val < 27 then #[25,21] else #[24,22])) else (if i.val < 30 then (if i.val < 29 then #[31,9] else #[30,10]) else (if i.val < 31 then #[29,24] else #[28,27]))))) : Array (Fin 32))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 32,
    i ≠ 31 → ranks (parents i) < ranks i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem parent_next_checked : ∀ i : Fin 32,
    i ≠ 31 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 32 where
  rows := codes
  identity := 31
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 32 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 32) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 32 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T16

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T17

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T17

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,7,3,4,5,6,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,3,4,5,6,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 32) : Fin (8^8) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1006033 else 1174481) else (if i.val < 3 then 1457617 else 1755089)) else (if i.val < 6 then (if i.val < 5 then 3102778 else 3271226) else (if i.val < 7 then 3554362 else 3851834))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 5199943 else 5368391) else (if i.val < 11 then 5651527 else 5948999)) else (if i.val < 14 then (if i.val < 13 then 6529964 else 6583724) else (if i.val < 15 then 6852524 else 8196524)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8626933 else 8680693) else (if i.val < 19 then 8949493 else 10293493)) else (if i.val < 22 then (if i.val < 21 then 10724126 else 10777886) else (if i.val < 23 then 11046686 else 12390686))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12821347 else 12875107) else (if i.val < 27 then 13143907 else 14487907)) else (if i.val < 30 then (if i.val < 29 then 15685768 else 15854216) else (if i.val < 31 then 16137352 else 16434824)))))
def ranks (i : Fin 32) : ℕ :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 14 else 21) else (if i.val < 3 then 27 else 1)) else (if i.val < 6 then (if i.val < 5 then 19 else 26) else (if i.val < 7 then 30 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 24 else 29) else (if i.val < 11 then 31 else 6)) else (if i.val < 14 then (if i.val < 13 then 7 else 11) else (if i.val < 15 then 2 else 4)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 12 else 17) else (if i.val < 19 then 5 else 8)) else (if i.val < 22 then (if i.val < 21 then 18 else 23) else (if i.val < 23 then 9 else 13))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 25 else 28) else (if i.val < 27 then 15 else 20)) else (if i.val < 30 then (if i.val < 29 then 10 else 16) else (if i.val < 31 then 22 else 0)))))
def parents (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 19 else 23) else (if i.val < 3 then 27 else 31)) else (if i.val < 6 then (if i.val < 5 then 16 else 20) else (if i.val < 7 then 24 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 17 else 21) else (if i.val < 11 then 25 else 7)) else (if i.val < 14 then (if i.val < 13 then 7 else 11) else (if i.val < 15 then 31 else 3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 12 else 13) else (if i.val < 19 then 14 else 15)) else (if i.val < 22 then (if i.val < 21 then 16 else 17) else (if i.val < 23 then 18 else 19))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 20 else 21) else (if i.val < 27 then 22 else 23)) else (if i.val < 30 then (if i.val < 29 then 18 else 22) else (if i.val < 31 then 26 else 31)))))
def letters (i : Fin 32) : Fin 2 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 1) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 1 else 1) else (if i.val < 7 then 1 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 1) else (if i.val < 11 then 1 else 0)) else (if i.val < 14 then (if i.val < 13 then 1 else 1) else (if i.val < 15 then 1 else 1)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 0 else 0)) else (if i.val < 30 then (if i.val < 29 then 1 else 1) else (if i.val < 31 then 1 else 0)))))
def nextRow (i : Fin 32) (j : Fin 2) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[4,19] else #[5,23]) else (if i.val < 3 then #[6,27] else #[7,15])) else (if i.val < 6 then (if i.val < 5 then #[8,16] else #[9,20]) else (if i.val < 7 then #[10,24] else #[11,12]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[28,17] else #[29,21]) else (if i.val < 11 then #[30,25] else #[31,13])) else (if i.val < 14 then (if i.val < 13 then #[16,7] else #[17,11]) else (if i.val < 15 then #[18,31] else #[19,3])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[20,4] else #[21,8]) else (if i.val < 19 then #[22,28] else #[23,0])) else (if i.val < 22 then (if i.val < 21 then #[24,5] else #[25,9]) else (if i.val < 23 then #[26,29] else #[27,1]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[12,6] else #[13,10]) else (if i.val < 27 then #[14,30] else #[15,2])) else (if i.val < 30 then (if i.val < 29 then #[0,18] else #[1,22]) else (if i.val < 31 then #[2,26] else #[3,14]))))) : Array (Fin 32))[j.val]!
def prevRow (i : Fin 32) (j : Fin 2) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[28,19] else #[29,23]) else (if i.val < 3 then #[30,27] else #[31,15])) else (if i.val < 6 then (if i.val < 5 then #[0,16] else #[1,20]) else (if i.val < 7 then #[2,24] else #[3,12]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[4,17] else #[5,21]) else (if i.val < 11 then #[6,25] else #[7,13])) else (if i.val < 14 then (if i.val < 13 then #[24,7] else #[25,11]) else (if i.val < 15 then #[26,31] else #[27,3])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[12,4] else #[13,8]) else (if i.val < 19 then #[14,28] else #[15,0])) else (if i.val < 22 then (if i.val < 21 then #[16,5] else #[17,9]) else (if i.val < 23 then #[18,29] else #[19,1]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[20,6] else #[21,10]) else (if i.val < 27 then #[22,30] else #[23,2])) else (if i.val < 30 then (if i.val < 29 then #[8,18] else #[9,22]) else (if i.val < 31 then #[10,26] else #[11,14]))))) : Array (Fin 32))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 32,
    i ≠ 31 → ranks (parents i) < ranks i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem parent_next_checked : ∀ i : Fin 32,
    i ≠ 31 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 32 where
  rows := codes
  identity := 31
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 32 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 32) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 32 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T17

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T18

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T18

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  invFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,4,3,6,5,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,4,3,6,5,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,5,6,3,4,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,5,6,3,4,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 5) : Equiv.Perm (Fin 8) :=
  (if j.val < 2 then (if j.val < 1 then generator0 else generator1) else (if j.val < 3 then generator2 else (if j.val < 4 then generator3 else generator4)))

def codes (i : Fin 32) : Fin (8^8) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 941143 else 1174103) else (if i.val < 3 then 1521751 else 1754711)) else (if i.val < 6 then (if i.val < 5 then 3038266 else 3271226) else (if i.val < 7 then 3618874 else 3851834))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 5135809 else 5368769) else (if i.val < 11 then 5716417 else 5949377)) else (if i.val < 14 then (if i.val < 13 then 6529964 else 6648236) else (if i.val < 15 then 6852524 else 8132012)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8627059 else 8745331) else (if i.val < 19 then 8949619 else 10229107)) else (if i.val < 22 then (if i.val < 21 then 10724126 else 10842398) else (if i.val < 23 then 11046686 else 12326174))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12821221 else 12939493) else (if i.val < 27 then 13143781 else 14423269)) else (if i.val < 30 then (if i.val < 29 then 15621256 else 15854216) else (if i.val < 31 then 16201864 else 16434824)))))
def ranks (i : Fin 32) : ℕ :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 9 else 22) else (if i.val < 3 then 1 else 8)) else (if i.val < 6 then (if i.val < 5 then 11 else 2) else (if i.val < 7 then 26 else 12))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 6 else 19) else (if i.val < 11 then 20 else 31)) else (if i.val < 14 then (if i.val < 13 then 14 else 13) else (if i.val < 15 then 3 else 27)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 28 else 7) else (if i.val < 19 then 15 else 21)) else (if i.val < 22 then (if i.val < 21 then 10 else 30) else (if i.val < 23 then 17 else 24))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 25 else 23) else (if i.val < 27 then 29 else 18)) else (if i.val < 30 then (if i.val < 29 then 16 else 5) else (if i.val < 31 then 4 else 0)))))
def parents (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 3) else (if i.val < 3 then 31 else 2)) else (if i.val < 6 then (if i.val < 5 then 5 else 31) else (if i.val < 7 then 4 else 5))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2 else 8) else (if i.val < 11 then 8 else 9)) else (if i.val < 14 then (if i.val < 13 then 14 else 14) else (if i.val < 15 then 31 else 13)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 18 else 2) else (if i.val < 19 then 30 else 17)) else (if i.val < 22 then (if i.val < 21 then 5 else 22) else (if i.val < 23 then 29 else 20))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 4 else 0) else (if i.val < 27 then 28 else 8)) else (if i.val < 30 then (if i.val < 29 then 30 else 31) else (if i.val < 31 then 31 else 31)))))
def letters (i : Fin 32) : Fin 5 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 4) else (if i.val < 3 then 0 else 3)) else (if i.val < 6 then (if i.val < 5 then 3 else 1) else (if i.val < 7 then 4 else 4))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 3) else (if i.val < 11 then 4 else 4)) else (if i.val < 14 then (if i.val < 13 then 4 else 3) else (if i.val < 15 then 2 else 4)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 4 else 2) else (if i.val < 19 then 2 else 4)) else (if i.val < 22 then (if i.val < 21 then 2 else 3) else (if i.val < 23 then 2 else 3))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 2 else 2) else (if i.val < 27 then 2 else 2)) else (if i.val < 30 then (if i.val < 29 then 4 else 4) else (if i.val < 31 then 3 else 0)))))
def nextRow (i : Fin 32) (j : Fin 5) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[29,10,25,1,2] else #[28,11,21,0,3]) else (if i.val < 3 then #[31,8,17,3,0] else #[30,9,13,2,1])) else (if i.val < 6 then (if i.val < 5 then #[9,30,24,5,6] else #[8,31,20,4,7]) else (if i.val < 7 then #[11,28,16,7,4] else #[10,29,12,6,5]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[5,2,27,9,10] else #[4,3,23,8,11]) else (if i.val < 11 then #[7,0,19,11,8] else #[6,1,15,10,9])) else (if i.val < 14 then (if i.val < 13 then #[19,22,7,15,14] else #[18,23,3,14,15]) else (if i.val < 15 then #[17,20,31,13,12] else #[16,21,11,12,13])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[15,26,6,19,18] else #[14,27,2,18,19]) else (if i.val < 19 then #[13,24,30,17,16] else #[12,25,10,16,17])) else (if i.val < 22 then (if i.val < 21 then #[27,14,5,23,22] else #[26,15,1,22,23]) else (if i.val < 23 then #[25,12,29,21,20] else #[24,13,9,20,21]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[23,18,4,27,26] else #[22,19,0,26,27]) else (if i.val < 27 then #[21,16,28,25,24] else #[20,17,8,24,25])) else (if i.val < 30 then (if i.val < 29 then #[1,6,26,29,30] else #[0,7,22,28,31]) else (if i.val < 31 then #[3,4,18,31,28] else #[2,5,14,30,29]))))) : Array (Fin 32))[j.val]!
def prevRow (i : Fin 32) (j : Fin 5) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[29,10,25,1,2] else #[28,11,21,0,3]) else (if i.val < 3 then #[31,8,17,3,0] else #[30,9,13,2,1])) else (if i.val < 6 then (if i.val < 5 then #[9,30,24,5,6] else #[8,31,20,4,7]) else (if i.val < 7 then #[11,28,16,7,4] else #[10,29,12,6,5]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[5,2,27,9,10] else #[4,3,23,8,11]) else (if i.val < 11 then #[7,0,19,11,8] else #[6,1,15,10,9])) else (if i.val < 14 then (if i.val < 13 then #[19,22,7,15,14] else #[18,23,3,14,15]) else (if i.val < 15 then #[17,20,31,13,12] else #[16,21,11,12,13])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[15,26,6,19,18] else #[14,27,2,18,19]) else (if i.val < 19 then #[13,24,30,17,16] else #[12,25,10,16,17])) else (if i.val < 22 then (if i.val < 21 then #[27,14,5,23,22] else #[26,15,1,22,23]) else (if i.val < 23 then #[25,12,29,21,20] else #[24,13,9,20,21]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[23,18,4,27,26] else #[22,19,0,26,27]) else (if i.val < 27 then #[21,16,28,25,24] else #[20,17,8,24,25])) else (if i.val < 30 then (if i.val < 29 then #[1,6,26,29,30] else #[0,7,22,28,31]) else (if i.val < 31 then #[3,4,18,31,28] else #[2,5,14,30,29]))))) : Array (Fin 32))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 32,
    i ≠ 31 → ranks (parents i) < ranks i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem parent_next_checked : ∀ i : Fin 32,
    i ≠ 31 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 32 where
  rows := codes
  identity := 31
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 32 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 32) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 32 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T18

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T19

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T19

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  invFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,1,0,4,5,6,3,7] : Array (Fin 8))[x.val]!
  invFun x := (#[2,1,0,6,3,4,5,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 4) : Equiv.Perm (Fin 8) :=
  (if j.val < 2 then (if j.val < 1 then generator0 else generator1) else (if j.val < 3 then generator2 else generator3))

def codes (i : Fin 32) : Fin (8^8) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 941143 else 1238993) else (if i.val < 3 then 1521751 else 1690577)) else (if i.val < 6 then (if i.val < 5 then 3102904 else 3271226) else (if i.val < 7 then 3554488 else 3851834))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 5135809 else 5432903) else (if i.val < 11 then 5716417 else 5884487)) else (if i.val < 14 then (if i.val < 13 then 6529964 else 6583598) else (if i.val < 15 then 6852524 else 8196398)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8433397 else 8745331) else (if i.val < 19 then 9143029 else 10229107)) else (if i.val < 22 then (if i.val < 21 then 10724126 else 10778012) else (if i.val < 23 then 11046686 else 12390812))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12627811 else 12939493) else (if i.val < 27 then 13337443 else 14423269)) else (if i.val < 30 then (if i.val < 29 then 15685642 else 15854216) else (if i.val < 31 then 16137226 else 16434824)))))
def ranks (i : Fin 32) : ℕ :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 15 else 7) else (if i.val < 3 then 1 else 25)) else (if i.val < 6 then (if i.val < 5 then 26 else 2) else (if i.val < 7 then 9 else 18))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 5 else 28) else (if i.val < 11 then 20 else 11)) else (if i.val < 14 then (if i.val < 13 then 19 else 27) else (if i.val < 15 then 3 else 10)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 12 else 6) else (if i.val < 19 then 29 else 21)) else (if i.val < 22 then (if i.val < 21 then 8 else 16) else (if i.val < 23 then 22 else 30))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 31 else 24) else (if i.val < 27 then 17 else 14)) else (if i.val < 30 then (if i.val < 29 then 4 else 13) else (if i.val < 31 then 23 else 0)))))
def parents (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 2) else (if i.val < 3 then 31 else 0)) else (if i.val < 6 then (if i.val < 5 then 7 else 31) else (if i.val < 7 then 5 else 6))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2 else 10) else (if i.val < 11 then 11 else 28)) else (if i.val < 14 then (if i.val < 13 then 15 else 12) else (if i.val < 15 then 31 else 14)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 28 else 2) else (if i.val < 19 then 19 else 16)) else (if i.val < 22 then (if i.val < 21 then 5 else 20) else (if i.val < 23 then 29 else 22))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 30 else 0) else (if i.val < 27 then 6 else 8)) else (if i.val < 30 then (if i.val < 29 then 31 else 28) else (if i.val < 31 then 29 else 31)))))
def letters (i : Fin 32) : Fin 4 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 3 else 3) else (if i.val < 3 then 0 else 3)) else (if i.val < 6 then (if i.val < 5 then 3 else 1) else (if i.val < 7 then 3 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 3) else (if i.val < 11 then 3 else 0)) else (if i.val < 14 then (if i.val < 13 then 3 else 3) else (if i.val < 15 then 2 else 3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 2 else 2) else (if i.val < 19 then 3 else 3)) else (if i.val < 22 then (if i.val < 21 then 2 else 3) else (if i.val < 23 then 2 else 3))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 2 else 2) else (if i.val < 27 then 2 else 2)) else (if i.val < 30 then (if i.val < 29 then 3 else 3) else (if i.val < 31 then 3 else 0)))))
def nextRow (i : Fin 32) (j : Fin 4) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[29,10,25,3] else #[6,11,15,0]) else (if i.val < 3 then #[31,8,17,1] else #[4,9,23,2])) else (if i.val < 6 then (if i.val < 5 then #[3,30,18,5] else #[8,31,20,6]) else (if i.val < 7 then #[1,28,26,7] else #[10,29,12,4]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[5,2,27,11] else #[30,3,13,8]) else (if i.val < 11 then #[7,0,19,9] else #[28,1,21,10])) else (if i.val < 14 then (if i.val < 13 then #[19,22,7,13] else #[24,23,9,14]) else (if i.val < 15 then #[17,20,31,15] else #[26,21,1,12])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[21,26,28,19] else #[14,27,2,16]) else (if i.val < 19 then #[23,24,4,17] else #[12,25,10,18])) else (if i.val < 22 then (if i.val < 21 then #[27,14,5,21] else #[16,15,11,22]) else (if i.val < 23 then #[25,12,29,23] else #[18,13,3,20]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[13,18,30,27] else #[22,19,0,24]) else (if i.val < 27 then #[15,16,6,25] else #[20,17,8,26])) else (if i.val < 30 then (if i.val < 29 then #[11,6,16,29] else #[0,7,22,30]) else (if i.val < 31 then #[9,4,24,31] else #[2,5,14,28]))))) : Array (Fin 32))[j.val]!
def prevRow (i : Fin 32) (j : Fin 4) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[29,10,25,1] else #[6,11,15,2]) else (if i.val < 3 then #[31,8,17,3] else #[4,9,23,0])) else (if i.val < 6 then (if i.val < 5 then #[3,30,18,7] else #[8,31,20,4]) else (if i.val < 7 then #[1,28,26,5] else #[10,29,12,6]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[5,2,27,9] else #[30,3,13,10]) else (if i.val < 11 then #[7,0,19,11] else #[28,1,21,8])) else (if i.val < 14 then (if i.val < 13 then #[19,22,7,15] else #[24,23,9,12]) else (if i.val < 15 then #[17,20,31,13] else #[26,21,1,14])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[21,26,28,17] else #[14,27,2,18]) else (if i.val < 19 then #[23,24,4,19] else #[12,25,10,16])) else (if i.val < 22 then (if i.val < 21 then #[27,14,5,23] else #[16,15,11,20]) else (if i.val < 23 then #[25,12,29,21] else #[18,13,3,22]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[13,18,30,25] else #[22,19,0,26]) else (if i.val < 27 then #[15,16,6,27] else #[20,17,8,24])) else (if i.val < 30 then (if i.val < 29 then #[11,6,16,31] else #[0,7,22,28]) else (if i.val < 31 then #[9,4,24,29] else #[2,5,14,30]))))) : Array (Fin 32))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 32,
    i ≠ 31 → ranks (parents i) < ranks i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem parent_next_checked : ∀ i : Fin 32,
    i ≠ 31 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 32 where
  rows := codes
  identity := 31
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 32 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 32) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 32 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T19

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T20

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T20

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,7,4,5,6,3,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,6,3,4,5,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 32) : Fin (8^8) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 858613 else 1006033) else (if i.val < 3 then 1923313 else 2037973)) else (if i.val < 6 then (if i.val < 5 then 2206526 else 2353946) else (if i.val < 7 then 3271226 else 3385886))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4472167 else 4619587) else (if i.val < 11 then 5536867 else 5651527)) else (if i.val < 14 then (if i.val < 13 then 6852524 else 6999944) else (if i.val < 15 then 7917224 else 8031884)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 9261553 else 9376213) else (if i.val < 19 then 10293493 else 10440913)) else (if i.val < 22 then (if i.val < 21 then 10609466 else 10724126) else (if i.val < 23 then 11641406 else 11788826))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12875107 else 12989767) else (if i.val < 27 then 13907047 else 14054467)) else (if i.val < 30 then (if i.val < 29 then 15255464 else 15370124) else (if i.val < 31 then 16287404 else 16434824)))))
def ranks (i : Fin 32) : ℕ :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 3 else 2) else (if i.val < 3 then 4 else 6)) else (if i.val < 6 then (if i.val < 5 then 14 else 9) else (if i.val < 7 then 5 else 8))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 17 else 19) else (if i.val < 11 then 16 else 10)) else (if i.val < 14 then (if i.val < 13 then 26 else 22) else (if i.val < 15 then 25 else 23)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 31 else 29) else (if i.val < 19 then 30 else 28)) else (if i.val < 22 then (if i.val < 21 then 18 else 12) else (if i.val < 23 then 7 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 20 else 13) else (if i.val < 27 then 21 else 15)) else (if i.val < 30 then (if i.val < 29 then 1 else 27) else (if i.val < 31 then 24 else 0)))))
def parents (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 28 else 31) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 7 else 6) else (if i.val < 7 then 1 else 2))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 11 else 23) else (if i.val < 11 then 5 else 6)) else (if i.val < 14 then (if i.val < 13 then 24 else 27) else (if i.val < 15 then 9 else 10)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 29 else 30) else (if i.val < 19 then 12 else 15)) else (if i.val < 22 then (if i.val < 21 then 23 else 22) else (if i.val < 23 then 0 else 3))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 21 else 22) else (if i.val < 27 then 25 else 7)) else (if i.val < 30 then (if i.val < 29 then 31 else 26) else (if i.val < 31 then 8 else 31)))))
def letters (i : Fin 32) : Fin 2 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 1) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 1 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 1) else (if i.val < 11 then 1 else 1)) else (if i.val < 14 then (if i.val < 13 then 1 else 1) else (if i.val < 15 then 1 else 1)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 1 else 1) else (if i.val < 19 then 1 else 1)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 1 else 1))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 1) else (if i.val < 27 then 0 else 1)) else (if i.val < 30 then (if i.val < 29 then 0 else 1) else (if i.val < 31 then 1 else 0)))))
def nextRow (i : Fin 32) (j : Fin 2) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[3,22] else #[2,6]) else (if i.val < 3 then #[1,7] else #[0,23])) else (if i.val < 6 then (if i.val < 5 then #[7,26] else #[6,10]) else (if i.val < 7 then #[5,11] else #[4,27]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[11,30] else #[10,14]) else (if i.val < 11 then #[9,15] else #[8,31])) else (if i.val < 14 then (if i.val < 13 then #[15,18] else #[14,2]) else (if i.val < 15 then #[13,3] else #[12,19])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[19,4] else #[18,20]) else (if i.val < 19 then #[17,21] else #[16,5])) else (if i.val < 22 then (if i.val < 21 then #[23,8] else #[22,24]) else (if i.val < 23 then #[21,25] else #[20,9]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[27,12] else #[26,28]) else (if i.val < 27 then #[25,29] else #[24,13])) else (if i.val < 30 then (if i.val < 29 then #[31,0] else #[30,16]) else (if i.val < 31 then #[29,17] else #[28,1]))))) : Array (Fin 32))[j.val]!
def prevRow (i : Fin 32) (j : Fin 2) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[3,28] else #[2,31]) else (if i.val < 3 then #[1,13] else #[0,14])) else (if i.val < 6 then (if i.val < 5 then #[7,16] else #[6,19]) else (if i.val < 7 then #[5,1] else #[4,2]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[11,20] else #[10,23]) else (if i.val < 11 then #[9,5] else #[8,6])) else (if i.val < 14 then (if i.val < 13 then #[15,24] else #[14,27]) else (if i.val < 15 then #[13,9] else #[12,10])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[19,29] else #[18,30]) else (if i.val < 19 then #[17,12] else #[16,15])) else (if i.val < 22 then (if i.val < 21 then #[23,17] else #[22,18]) else (if i.val < 23 then #[21,0] else #[20,3]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[27,21] else #[26,22]) else (if i.val < 27 then #[25,4] else #[24,7])) else (if i.val < 30 then (if i.val < 29 then #[31,25] else #[30,26]) else (if i.val < 31 then #[29,8] else #[28,11]))))) : Array (Fin 32))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 32,
    i ≠ 31 → ranks (parents i) < ranks i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem parent_next_checked : ∀ i : Fin 32,
    i ≠ 31 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 32 where
  rows := codes
  identity := 31
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 32 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 32) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 32 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T20

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T21

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T21

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[4,1,6,3,0,5,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[3,2,1,4,7,6,5,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,2,1,0,3,6,5,4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  invFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else (if j.val < 2 then generator1 else generator2))

def codes (i : Fin 32) : Fin (8^8) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 358771 else 473431) else (if i.val < 3 then 1390711 else 1538131)) else (if i.val < 6 then (if i.val < 5 then 2206526 else 2353946) else (if i.val < 7 then 3271226 else 3385886))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 5004769 else 5119429) else (if i.val < 11 then 6036709 else 6184129)) else (if i.val < 14 then (if i.val < 13 then 6852524 else 6999944) else (if i.val < 15 then 7917224 else 8031884)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8728951 else 8876371) else (if i.val < 19 then 9793651 else 9908311)) else (if i.val < 22 then (if i.val < 21 then 10609466 else 10724126) else (if i.val < 23 then 11641406 else 11788826))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 13374949 else 13522369) else (if i.val < 27 then 14439649 else 14554309)) else (if i.val < 30 then (if i.val < 29 then 15255464 else 15370124) else (if i.val < 31 then 16287404 else 16434824)))))
def ranks (i : Fin 32) : ℕ :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 27 else 6) else (if i.val < 3 then 20 else 2)) else (if i.val < 6 then (if i.val < 5 then 5 else 16) else (if i.val < 7 then 3 else 17))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 23 else 9) else (if i.val < 11 then 24 else 8)) else (if i.val < 14 then (if i.val < 13 then 31 else 11) else (if i.val < 15 then 28 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 10 else 22) else (if i.val < 19 then 4 else 15)) else (if i.val < 22 then (if i.val < 21 then 21 else 29) else (if i.val < 23 then 18 else 30))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 13 else 26) else (if i.val < 27 then 12 else 25)) else (if i.val < 30 then (if i.val < 29 then 19 else 1) else (if i.val < 31 then 14 else 0)))))
def parents (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 28 else 3) else (if i.val < 3 then 13 else 31)) else (if i.val < 6 then (if i.val < 5 then 29 else 15) else (if i.val < 7 then 31 else 11))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 19 else 6) else (if i.val < 11 then 5 else 3)) else (if i.val < 14 then (if i.val < 13 then 0 else 18) else (if i.val < 15 then 17 else 3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 18 else 30) else (if i.val < 19 then 29 else 15)) else (if i.val < 22 then (if i.val < 21 then 24 else 10) else (if i.val < 23 then 9 else 27))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 4 else 22) else (if i.val < 27 then 18 else 7)) else (if i.val < 30 then (if i.val < 29 then 16 else 31) else (if i.val < 31 then 1 else 31)))))
def letters (i : Fin 32) : Fin 3 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 1 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 2) else (if i.val < 7 then 2 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2 else 1) else (if i.val < 11 then 1 else 2)) else (if i.val < 14 then (if i.val < 13 then 1 else 1) else (if i.val < 15 then 1 else 1)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 1) else (if i.val < 19 then 1 else 1)) else (if i.val < 22 then (if i.val < 21 then 1 else 1) else (if i.val < 23 then 1 else 1))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 1) else (if i.val < 27 then 2 else 1)) else (if i.val < 30 then (if i.val < 29 then 1 else 0) else (if i.val < 31 then 1 else 0)))))
def nextRow (i : Fin 32) (j : Fin 3) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[2,12,27] else #[3,30,9]) else (if i.val < 3 then #[0,29,25] else #[1,15,11])) else (if i.val < 6 then (if i.val < 5 then #[6,24,29] else #[7,10,15]) else (if i.val < 7 then #[4,9,31] else #[5,27,13]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[10,4,19] else #[11,22,1]) else (if i.val < 11 then #[8,21,17] else #[9,7,3])) else (if i.val < 14 then (if i.val < 13 then #[14,16,21] else #[15,2,7]) else (if i.val < 15 then #[12,1,23] else #[13,19,5])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[18,28,24] else #[19,14,10]) else (if i.val < 19 then #[16,13,26] else #[17,31,8])) else (if i.val < 22 then (if i.val < 21 then #[22,8,30] else #[23,26,12]) else (if i.val < 23 then #[20,25,28] else #[21,11,14]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[26,20,16] else #[27,6,2]) else (if i.val < 27 then #[24,5,18] else #[25,23,0])) else (if i.val < 30 then (if i.val < 29 then #[30,0,22] else #[31,18,4]) else (if i.val < 31 then #[28,17,20] else #[29,3,6]))))) : Array (Fin 32))[j.val]!
def prevRow (i : Fin 32) (j : Fin 3) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[2,28,27] else #[3,14,9]) else (if i.val < 3 then #[0,13,25] else #[1,31,11])) else (if i.val < 6 then (if i.val < 5 then #[6,8,29] else #[7,26,15]) else (if i.val < 7 then #[4,25,31] else #[5,11,13]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[10,20,19] else #[11,6,1]) else (if i.val < 11 then #[8,5,17] else #[9,23,3])) else (if i.val < 14 then (if i.val < 13 then #[14,0,21] else #[15,18,7]) else (if i.val < 15 then #[12,17,23] else #[13,3,5])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[18,12,24] else #[19,30,10]) else (if i.val < 19 then #[16,29,26] else #[17,15,8])) else (if i.val < 22 then (if i.val < 21 then #[22,24,30] else #[23,10,12]) else (if i.val < 23 then #[20,9,28] else #[21,27,14]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[26,4,16] else #[27,22,2]) else (if i.val < 27 then #[24,21,18] else #[25,7,0])) else (if i.val < 30 then (if i.val < 29 then #[30,16,22] else #[31,2,4]) else (if i.val < 31 then #[28,1,20] else #[29,19,6]))))) : Array (Fin 32))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 32,
    i ≠ 31 → ranks (parents i) < ranks i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem parent_next_checked : ∀ i : Fin 32,
    i ≠ 31 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 32 where
  rows := codes
  identity := 31
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 32 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 32) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 32 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T21

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T22

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T22

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  invFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,1,4,3,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,2,1,4,3,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,1,3,4,6,5,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,2,1,3,4,6,5,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 5) : Equiv.Perm (Fin 8) :=
  (if j.val < 2 then (if j.val < 1 then generator0 else generator1) else (if j.val < 3 then generator2 else (if j.val < 4 then generator3 else generator4)))

def codes (i : Fin 32) : Fin (8^8) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1521751 else 1525391) else (if i.val < 3 then 1751183 else 1754711)) else (if i.val < 6 then (if i.val < 5 then 3038266 else 3042242) else (if i.val < 7 then 3268034 else 3271226))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 5135809 else 5139001) else (if i.val < 11 then 5364793 else 5368769)) else (if i.val < 14 then (if i.val < 13 then 6623092 else 6648236) else (if i.val < 15 then 6852524 else 6877556)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8720299 else 8745331) else (if i.val < 19 then 8949619 else 8974763)) else (if i.val < 22 then (if i.val < 21 then 10720486 else 10724126) else (if i.val < 23 then 12326174 else 12329702))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12817693 else 12821221) else (if i.val < 27 then 14423269 else 14426909)) else (if i.val < 30 then (if i.val < 29 then 16201864 else 16205392) else (if i.val < 31 then 16431184 else 16434824)))))
def ranks (i : Fin 32) : ℕ :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 8) else (if i.val < 3 then 9 else 21)) else (if i.val < 6 then (if i.val < 5 then 25 else 12) else (if i.val < 7 then 11 else 2))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 6 else 15) else (if i.val < 11 then 18 else 28)) else (if i.val < 14 then (if i.val < 13 then 14 else 26) else (if i.val < 15 then 3 else 13)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 7) else (if i.val < 19 then 29 else 20)) else (if i.val < 22 then (if i.val < 21 then 22 else 10) else (if i.val < 23 then 30 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 27 else 31) else (if i.val < 27 then 19 else 24)) else (if i.val < 30 then (if i.val < 29 then 17 else 5) else (if i.val < 31 then 4 else 0)))))
def parents (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 31 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 6 else 7) else (if i.val < 7 then 7 else 31))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 30) else (if i.val < 11 then 29 else 9)) else (if i.val < 14 then (if i.val < 13 then 14 else 15) else (if i.val < 15 then 31 else 14)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 30 else 0) else (if i.val < 19 then 16 else 17)) else (if i.val < 22 then (if i.val < 21 then 21 else 7) else (if i.val < 23 then 20 else 21))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 27) else (if i.val < 27 then 8 else 6)) else (if i.val < 30 then (if i.val < 29 then 30 else 31) else (if i.val < 31 then 31 else 31)))))
def letters (i : Fin 32) : Fin 5 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 3) else (if i.val < 3 then 4 else 4)) else (if i.val < 6 then (if i.val < 5 then 4 else 4) else (if i.val < 7 then 3 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 1) else (if i.val < 11 then 1 else 4)) else (if i.val < 14 then (if i.val < 13 then 4 else 4) else (if i.val < 15 then 2 else 3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 2 else 2) else (if i.val < 19 then 4 else 4)) else (if i.val < 22 then (if i.val < 21 then 3 else 2) else (if i.val < 23 then 4 else 4))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 4) else (if i.val < 27 then 2 else 2)) else (if i.val < 30 then (if i.val < 29 then 4 else 4) else (if i.val < 31 then 3 else 0)))))
def nextRow (i : Fin 32) (j : Fin 5) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[31,8,17,1,2] else #[30,6,15,0,3]) else (if i.val < 3 then #[29,5,19,3,0] else #[28,11,13,2,1])) else (if i.val < 6 then (if i.val < 5 then #[11,28,25,5,6] else #[10,2,23,4,7]) else (if i.val < 7 then #[9,1,27,7,4] else #[8,31,21,6,5]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[7,0,26,9,10] else #[6,30,20,8,11]) else (if i.val < 11 then #[5,29,24,11,8] else #[4,3,22,10,9])) else (if i.val < 14 then (if i.val < 13 then #[19,24,29,13,14] else #[18,22,3,12,15]) else (if i.val < 15 then #[17,21,31,15,12] else #[16,27,1,14,13])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[15,20,30,17,18] else #[14,26,0,16,19]) else (if i.val < 19 then #[13,25,28,19,16] else #[12,23,2,18,17])) else (if i.val < 22 then (if i.val < 21 then #[27,16,9,21,22] else #[26,14,7,20,23]) else (if i.val < 23 then #[25,13,11,23,20] else #[24,19,5,22,21]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[23,12,10,25,26] else #[22,18,4,24,27]) else (if i.val < 27 then #[21,17,8,27,24] else #[20,15,6,26,25])) else (if i.val < 30 then (if i.val < 29 then #[3,4,18,29,30] else #[2,10,12,28,31]) else (if i.val < 31 then #[1,9,16,31,28] else #[0,7,14,30,29]))))) : Array (Fin 32))[j.val]!
def prevRow (i : Fin 32) (j : Fin 5) : Fin 32 :=
  ((if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[31,8,17,1,2] else #[30,6,15,0,3]) else (if i.val < 3 then #[29,5,19,3,0] else #[28,11,13,2,1])) else (if i.val < 6 then (if i.val < 5 then #[11,28,25,5,6] else #[10,2,23,4,7]) else (if i.val < 7 then #[9,1,27,7,4] else #[8,31,21,6,5]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[7,0,26,9,10] else #[6,30,20,8,11]) else (if i.val < 11 then #[5,29,24,11,8] else #[4,3,22,10,9])) else (if i.val < 14 then (if i.val < 13 then #[19,24,29,13,14] else #[18,22,3,12,15]) else (if i.val < 15 then #[17,21,31,15,12] else #[16,27,1,14,13])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[15,20,30,17,18] else #[14,26,0,16,19]) else (if i.val < 19 then #[13,25,28,19,16] else #[12,23,2,18,17])) else (if i.val < 22 then (if i.val < 21 then #[27,16,9,21,22] else #[26,14,7,20,23]) else (if i.val < 23 then #[25,13,11,23,20] else #[24,19,5,22,21]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[23,12,10,25,26] else #[22,18,4,24,27]) else (if i.val < 27 then #[21,17,8,27,24] else #[20,15,6,26,25])) else (if i.val < 30 then (if i.val < 29 then #[3,4,18,29,30] else #[2,10,12,28,31]) else (if i.val < 31 then #[1,9,16,31,28] else #[0,7,14,30,29]))))) : Array (Fin 32))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 32,
    i ≠ 31 → ranks (parents i) < ranks i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
theorem parent_next_checked : ∀ i : Fin 32,
    i ≠ 31 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 32 where
  rows := codes
  identity := 31
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 32 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 32) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 32 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T22

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T26

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T26

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,3,4,5,6,7,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,2,3,4,5,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,1,2,7,0,5,6,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,1,2,7,0,5,6,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[6,1,4,7,2,5,0,3] : Array (Fin 8))[x.val]!
  invFun x := (#[6,1,4,7,2,5,0,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else (if j.val < 2 then generator1 else generator2))

def codes (i : Fin 64) : Fin (8^8) :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 342391 else 489811) else (if i.val < 3 then 874993 else 989653)) else (if i.val < 6 then (if i.val < 5 then 1407091 else 1521751) else (if i.val < 7 then 1906933 else 2054353))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2206526 else 2353946) else (if i.val < 11 then 2739128 else 2853788)) else (if i.val < 14 then (if i.val < 13 then 3271226 else 3385886) else (if i.val < 15 then 3771068 else 3918488)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 4488547 else 4603207) else (if i.val < 19 then 4988389 else 5135809)) else (if i.val < 22 then (if i.val < 21 then 5520487 else 5667907) else (if i.val < 23 then 6053089 else 6167749))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 6352682 else 6467342) else (if i.val < 27 then 6852524 else 6999944)) else (if i.val < 30 then (if i.val < 29 then 7384622 else 7532042) else (if i.val < 31 then 7917224 else 8031884))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 8745331 else 8859991) else (if i.val < 35 then 9245173 else 9392593)) else (if i.val < 38 then (if i.val < 37 then 9777271 else 9924691) else (if i.val < 39 then 10309873 else 10424533))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 10609466 else 10724126) else (if i.val < 43 then 11109308 else 11256728)) else (if i.val < 46 then (if i.val < 45 then 11641406 else 11788826) else (if i.val < 47 then 12174008 else 12288668)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 12858727 else 13006147) else (if i.val < 51 then 13391329 else 13505989)) else (if i.val < 54 then (if i.val < 53 then 13923427 else 14038087) else (if i.val < 55 then 14423269 else 14570689))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 14722862 else 14870282) else (if i.val < 59 then 15255464 else 15370124)) else (if i.val < 62 then (if i.val < 61 then 15787562 else 15902222) else (if i.val < 63 then 16287404 else 16434824))))))
def ranks (i : Fin 64) : ℕ :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 63 else 17) else (if i.val < 3 then 46 else 19)) else (if i.val < 6 then (if i.val < 5 then 30 else 15) else (if i.val < 7 then 61 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 59 else 4) else (if i.val < 11 then 58 else 31)) else (if i.val < 14 then (if i.val < 13 then 18 else 33) else (if i.val < 15 then 22 else 29)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 11 else 38) else (if i.val < 19 then 23 else 42)) else (if i.val < 22 then (if i.val < 21 then 50 else 32) else (if i.val < 23 then 24 else 35))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 37 else 3) else (if i.val < 27 then 26 else 25)) else (if i.val < 30 then (if i.val < 29 then 36 else 21) else (if i.val < 31 then 62 else 2))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 53 else 6) else (if i.val < 35 then 47 else 7)) else (if i.val < 38 then (if i.val < 37 then 52 else 34) else (if i.val < 39 then 60 else 5))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 41 else 12) else (if i.val < 43 then 40 else 13)) else (if i.val < 46 then (if i.val < 45 then 39 else 14) else (if i.val < 47 then 44 else 51)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 27 else 56) else (if i.val < 51 then 9 else 55)) else (if i.val < 54 then (if i.val < 53 then 28 else 54) else (if i.val < 55 then 45 else 20))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 57 else 10) else (if i.val < 59 then 48 else 43)) else (if i.val < 62 then (if i.val < 61 then 16 else 8) else (if i.val < 63 then 49 else 0))))))
def parents (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 32 else 33) else (if i.val < 3 then 27 else 35)) else (if i.val < 6 then (if i.val < 5 then 43 else 39) else (if i.val < 7 then 58 else 63))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 40 else 7) else (if i.val < 11 then 42 else 43)) else (if i.val < 14 then (if i.val < 13 then 35 else 45) else (if i.val < 15 then 50 else 41)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 9 else 12) else (if i.val < 19 then 50 else 29)) else (if i.val < 22 then (if i.val < 21 then 52 else 45) else (if i.val < 23 then 57 else 60))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 63) else (if i.val < 27 then 16 else 57)) else (if i.val < 30 then (if i.val < 29 then 60 else 61) else (if i.val < 31 then 62 else 63))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 11 else 7) else (if i.val < 35 then 26 else 31)) else (if i.val < 38 then (if i.val < 37 then 4 else 5) else (if i.val < 39 then 59 else 7))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 3 else 9) else (if i.val < 43 then 12 else 9)) else (if i.val < 46 then (if i.val < 45 then 12 else 39) else (if i.val < 47 then 14 else 15)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 16 else 13) else (if i.val < 51 then 25 else 21)) else (if i.val < 54 then (if i.val < 53 then 41 else 21) else (if i.val < 55 then 22 else 61))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 24 else 25) else (if i.val < 59 then 26 else 29)) else (if i.val < 62 then (if i.val < 61 then 33 else 31) else (if i.val < 63 then 48 else 63))))))
def letters (i : Fin 64) : Fin 3 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 1) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 0) else (if i.val < 11 then 1 else 1)) else (if i.val < 14 then (if i.val < 13 then 0 else 1) else (if i.val < 15 then 0 else 2)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 1 else 0)) else (if i.val < 22 then (if i.val < 21 then 1 else 0) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 2) else (if i.val < 27 then 0 else 2)) else (if i.val < 30 then (if i.val < 29 then 1 else 1) else (if i.val < 31 then 1 else 1))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 2) else (if i.val < 35 then 0 else 0)) else (if i.val < 38 then (if i.val < 37 then 1 else 1) else (if i.val < 39 then 0 else 1))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 1) else (if i.val < 43 then 2 else 2)) else (if i.val < 46 then (if i.val < 45 then 1 else 0) else (if i.val < 47 then 1 else 1)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 1 else 0) else (if i.val < 51 then 0 else 2)) else (if i.val < 54 then (if i.val < 53 then 0 else 1) else (if i.val < 55 then 1 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 1 else 1) else (if i.val < 59 then 1 else 2)) else (if i.val < 62 then (if i.val < 61 then 0 else 2) else (if i.val < 63 then 0 else 0))))))
def nextRow (i : Fin 64) (j : Fin 3) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[56,32,38] else #[24,33,35]) else (if i.val < 3 then #[8,34,32] else #[40,35,37])) else (if i.val < 6 then (if i.val < 5 then #[25,36,34] else #[57,37,39]) else (if i.val < 7 then #[41,38,36] else #[9,39,33]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[48,40,46] else #[16,41,43]) else (if i.val < 11 then #[0,42,40] else #[32,43,45])) else (if i.val < 14 then (if i.val < 13 then #[17,44,42] else #[49,45,47]) else (if i.val < 15 then #[33,46,44] else #[1,47,41])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[26,48,50] else #[58,49,55]) else (if i.val < 19 then #[42,50,52] else #[10,51,49])) else (if i.val < 22 then (if i.val < 21 then #[59,52,54] else #[27,53,51]) else (if i.val < 23 then #[11,54,48] else #[43,55,53]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[18,56,58] else #[50,57,63]) else (if i.val < 27 then #[34,58,60] else #[2,59,57])) else (if i.val < 30 then (if i.val < 29 then #[51,60,62] else #[19,61,59]) else (if i.val < 31 then #[3,62,56] else #[35,63,61]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[28,0,2] else #[60,1,7]) else (if i.val < 35 then #[44,2,4] else #[12,3,1])) else (if i.val < 38 then (if i.val < 37 then #[61,4,6] else #[29,5,3]) else (if i.val < 39 then #[13,6,0] else #[45,7,5]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[20,8,10] else #[52,9,15]) else (if i.val < 43 then #[36,10,12] else #[4,11,9])) else (if i.val < 46 then (if i.val < 45 then #[53,12,14] else #[21,13,11]) else (if i.val < 47 then #[5,14,8] else #[37,15,13])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[62,16,22] else #[30,17,19]) else (if i.val < 51 then #[14,18,16] else #[46,19,21])) else (if i.val < 54 then (if i.val < 53 then #[31,20,18] else #[63,21,23]) else (if i.val < 55 then #[47,22,20] else #[15,23,17]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[54,24,30] else #[22,25,27]) else (if i.val < 59 then #[6,26,24] else #[38,27,29])) else (if i.val < 62 then (if i.val < 61 then #[23,28,26] else #[55,29,31]) else (if i.val < 63 then #[39,30,28] else #[7,31,25])))))) : Array (Fin 64))[j.val]!
def prevRow (i : Fin 64) (j : Fin 3) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[10,32,38] else #[15,33,35]) else (if i.val < 3 then #[27,34,32] else #[30,35,37])) else (if i.val < 6 then (if i.val < 5 then #[43,36,34] else #[46,37,39]) else (if i.val < 7 then #[58,38,36] else #[63,39,33]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[2,40,46] else #[7,41,43]) else (if i.val < 11 then #[19,42,40] else #[22,43,45])) else (if i.val < 14 then (if i.val < 13 then #[35,44,42] else #[38,45,47]) else (if i.val < 15 then #[50,46,44] else #[55,47,41])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[9,48,50] else #[12,49,55]) else (if i.val < 19 then #[24,50,52] else #[29,51,49])) else (if i.val < 22 then (if i.val < 21 then #[40,52,54] else #[45,53,51]) else (if i.val < 23 then #[57,54,48] else #[60,55,53]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[1,56,58] else #[4,57,63]) else (if i.val < 27 then #[16,58,60] else #[21,59,57])) else (if i.val < 30 then (if i.val < 29 then #[32,60,62] else #[37,61,59]) else (if i.val < 31 then #[49,62,56] else #[52,63,61]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[11,0,2] else #[14,1,7]) else (if i.val < 35 then #[26,2,4] else #[31,3,1])) else (if i.val < 38 then (if i.val < 37 then #[42,4,6] else #[47,5,3]) else (if i.val < 39 then #[59,6,0] else #[62,7,5]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[3,8,10] else #[6,9,15]) else (if i.val < 43 then #[18,10,12] else #[23,11,9])) else (if i.val < 46 then (if i.val < 45 then #[34,12,14] else #[39,13,11]) else (if i.val < 47 then #[51,14,8] else #[54,15,13])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[8,16,22] else #[13,17,19]) else (if i.val < 51 then #[25,18,16] else #[28,19,21])) else (if i.val < 54 then (if i.val < 53 then #[41,20,18] else #[44,21,23]) else (if i.val < 55 then #[56,22,20] else #[61,23,17]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[0,24,30] else #[5,25,27]) else (if i.val < 59 then #[17,26,24] else #[20,27,29])) else (if i.val < 62 then (if i.val < 61 then #[33,28,26] else #[36,29,31]) else (if i.val < 63 then #[48,30,28] else #[53,31,25])))))) : Array (Fin 64))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 64,
    i ≠ 63 → ranks (parents i) < ranks i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
theorem parent_next_checked : ∀ i : Fin 64,
    i ≠ 63 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 64 where
  rows := codes
  identity := 63
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 31) (n := 32) (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 64 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 64) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 64 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T26

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T27

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T27

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,7,4,5,6,3] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,7,4,5,6,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,7,4,5,6,3,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,6,3,4,5,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else generator1)

def codes (i : Fin 64) : Fin (8^8) :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 858613 else 874993) else (if i.val < 3 then 989653 else 1006033)) else (if i.val < 6 then (if i.val < 5 then 1906933 else 1923313) else (if i.val < 7 then 2037973 else 2054353))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2206526 else 2222906) else (if i.val < 11 then 2337566 else 2353946)) else (if i.val < 14 then (if i.val < 13 then 3254846 else 3271226) else (if i.val < 15 then 3385886 else 3402266)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 4472167 else 4488547) else (if i.val < 19 then 4603207 else 4619587)) else (if i.val < 22 then (if i.val < 21 then 5520487 else 5536867) else (if i.val < 23 then 5651527 else 5667907))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 6852524 else 6868904) else (if i.val < 27 then 6983564 else 6999944)) else (if i.val < 30 then (if i.val < 29 then 7900844 else 7917224) else (if i.val < 31 then 8031884 else 8048264))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 9245173 else 9261553) else (if i.val < 35 then 9376213 else 9392593)) else (if i.val < 38 then (if i.val < 37 then 10293493 else 10309873) else (if i.val < 39 then 10424533 else 10440913))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 10593086 else 10609466) else (if i.val < 43 then 10724126 else 10740506)) else (if i.val < 46 then (if i.val < 45 then 11641406 else 11657786) else (if i.val < 47 then 11772446 else 11788826)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 12858727 else 12875107) else (if i.val < 51 then 12989767 else 13006147)) else (if i.val < 54 then (if i.val < 53 then 13907047 else 13923427) else (if i.val < 55 then 14038087 else 14054467))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 15239084 else 15255464) else (if i.val < 59 then 15370124 else 15386504)) else (if i.val < 62 then (if i.val < 61 then 16287404 else 16303784) else (if i.val < 63 then 16418444 else 16434824))))))
def ranks (i : Fin 64) : ℕ :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 49 else 39) else (if i.val < 3 then 38 else 2)) else (if i.val < 6 then (if i.val < 5 then 54 else 45) else (if i.val < 7 then 44 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 57 else 8) else (if i.val < 11 then 60 else 11)) else (if i.val < 14 then (if i.val < 13 then 50 else 5) else (if i.val < 15 then 55 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 22 else 28) else (if i.val < 19 then 16 else 20)) else (if i.val < 22 then (if i.val < 21 then 15 else 19) else (if i.val < 23 then 10 else 13))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 51 else 43) else (if i.val < 27 then 42 else 33)) else (if i.val < 30 then (if i.val < 29 then 41 else 32) else (if i.val < 31 then 30 else 1))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 56 else 48) else (if i.val < 35 then 47 else 4)) else (if i.val < 38 then (if i.val < 37 then 59 else 53) else (if i.val < 39 then 52 else 6))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 62 else 14) else (if i.val < 43 then 63 else 18)) else (if i.val < 46 then (if i.val < 45 then 58 else 9) else (if i.val < 47 then 61 else 12)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 34 else 40) else (if i.val < 51 then 25 else 31)) else (if i.val < 54 then (if i.val < 53 then 23 else 29) else (if i.val < 55 then 17 else 21))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 46 else 37) else (if i.val < 59 then 36 else 27)) else (if i.val < 62 then (if i.val < 61 then 35 else 26) else (if i.val < 63 then 24 else 0))))))
def parents (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 57 else 59) else (if i.val < 3 then 61 else 63)) else (if i.val < 6 then (if i.val < 5 then 25 else 27) else (if i.val < 7 then 29 else 31))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 33 else 35) else (if i.val < 11 then 37 else 39)) else (if i.val < 14 then (if i.val < 13 then 1 else 3) else (if i.val < 15 then 5 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 41 else 43) else (if i.val < 19 then 45 else 47)) else (if i.val < 22 then (if i.val < 21 then 9 else 11) else (if i.val < 23 then 13 else 15))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 49 else 51) else (if i.val < 27 then 53 else 55)) else (if i.val < 30 then (if i.val < 29 then 17 else 19) else (if i.val < 31 then 21 else 63))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 56 else 58) else (if i.val < 35 then 60 else 3)) else (if i.val < 38 then (if i.val < 37 then 24 else 26) else (if i.val < 39 then 28 else 7))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 32 else 9) else (if i.val < 43 then 36 else 11)) else (if i.val < 46 then (if i.val < 45 then 0 else 13) else (if i.val < 47 then 4 else 15)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 16 else 17) else (if i.val < 51 then 18 else 19)) else (if i.val < 54 then (if i.val < 53 then 20 else 21) else (if i.val < 55 then 22 else 23))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 48 else 50) else (if i.val < 59 then 52 else 54)) else (if i.val < 62 then (if i.val < 61 then 16 else 18) else (if i.val < 63 then 20 else 63))))))
def letters (i : Fin 64) : Fin 2 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 1) else (if i.val < 3 then 1 else 1)) else (if i.val < 6 then (if i.val < 5 then 1 else 1) else (if i.val < 7 then 1 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 1) else (if i.val < 11 then 1 else 1)) else (if i.val < 14 then (if i.val < 13 then 1 else 1) else (if i.val < 15 then 1 else 1)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 1 else 1) else (if i.val < 19 then 1 else 1)) else (if i.val < 22 then (if i.val < 21 then 1 else 1) else (if i.val < 23 then 1 else 1))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 1) else (if i.val < 27 then 1 else 1)) else (if i.val < 30 then (if i.val < 29 then 1 else 1) else (if i.val < 31 then 1 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 1 else 1) else (if i.val < 35 then 1 else 0)) else (if i.val < 38 then (if i.val < 37 then 1 else 1) else (if i.val < 39 then 1 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 1 else 0) else (if i.val < 43 then 1 else 0)) else (if i.val < 46 then (if i.val < 45 then 1 else 0) else (if i.val < 47 then 1 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 0) else (if i.val < 51 then 0 else 0)) else (if i.val < 54 then (if i.val < 53 then 0 else 0) else (if i.val < 55 then 0 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 1 else 1) else (if i.val < 59 then 1 else 1)) else (if i.val < 62 then (if i.val < 61 then 1 else 1) else (if i.val < 63 then 1 else 0))))))
def nextRow (i : Fin 64) (j : Fin 2) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[32,44] else #[33,12]) else (if i.val < 3 then #[34,45] else #[35,13])) else (if i.val < 6 then (if i.val < 5 then #[36,46] else #[37,14]) else (if i.val < 7 then #[38,47] else #[39,15]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[40,52] else #[41,20]) else (if i.val < 11 then #[42,53] else #[43,21])) else (if i.val < 14 then (if i.val < 13 then #[44,54] else #[45,22]) else (if i.val < 15 then #[46,55] else #[47,23])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[48,60] else #[49,28]) else (if i.val < 19 then #[50,61] else #[51,29])) else (if i.val < 22 then (if i.val < 21 then #[52,62] else #[53,30]) else (if i.val < 23 then #[54,63] else #[55,31]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[56,36] else #[57,4]) else (if i.val < 27 then #[58,37] else #[59,5])) else (if i.val < 30 then (if i.val < 29 then #[60,38] else #[61,6]) else (if i.val < 31 then #[62,39] else #[63,7]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[0,40] else #[1,8]) else (if i.val < 35 then #[2,41] else #[3,9])) else (if i.val < 38 then (if i.val < 37 then #[4,42] else #[5,10]) else (if i.val < 39 then #[6,43] else #[7,11]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[8,48] else #[9,16]) else (if i.val < 43 then #[10,49] else #[11,17])) else (if i.val < 46 then (if i.val < 45 then #[12,50] else #[13,18]) else (if i.val < 47 then #[14,51] else #[15,19])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[16,56] else #[17,24]) else (if i.val < 51 then #[18,57] else #[19,25])) else (if i.val < 54 then (if i.val < 53 then #[20,58] else #[21,26]) else (if i.val < 55 then #[22,59] else #[23,27]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[24,32] else #[25,0]) else (if i.val < 59 then #[26,33] else #[27,1])) else (if i.val < 62 then (if i.val < 61 then #[28,34] else #[29,2]) else (if i.val < 63 then #[30,35] else #[31,3])))))) : Array (Fin 64))[j.val]!
def prevRow (i : Fin 64) (j : Fin 2) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[32,57] else #[33,59]) else (if i.val < 3 then #[34,61] else #[35,63])) else (if i.val < 6 then (if i.val < 5 then #[36,25] else #[37,27]) else (if i.val < 7 then #[38,29] else #[39,31]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[40,33] else #[41,35]) else (if i.val < 11 then #[42,37] else #[43,39])) else (if i.val < 14 then (if i.val < 13 then #[44,1] else #[45,3]) else (if i.val < 15 then #[46,5] else #[47,7])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[48,41] else #[49,43]) else (if i.val < 19 then #[50,45] else #[51,47])) else (if i.val < 22 then (if i.val < 21 then #[52,9] else #[53,11]) else (if i.val < 23 then #[54,13] else #[55,15]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[56,49] else #[57,51]) else (if i.val < 27 then #[58,53] else #[59,55])) else (if i.val < 30 then (if i.val < 29 then #[60,17] else #[61,19]) else (if i.val < 31 then #[62,21] else #[63,23]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[0,56] else #[1,58]) else (if i.val < 35 then #[2,60] else #[3,62])) else (if i.val < 38 then (if i.val < 37 then #[4,24] else #[5,26]) else (if i.val < 39 then #[6,28] else #[7,30]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[8,32] else #[9,34]) else (if i.val < 43 then #[10,36] else #[11,38])) else (if i.val < 46 then (if i.val < 45 then #[12,0] else #[13,2]) else (if i.val < 47 then #[14,4] else #[15,6])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[16,40] else #[17,42]) else (if i.val < 51 then #[18,44] else #[19,46])) else (if i.val < 54 then (if i.val < 53 then #[20,8] else #[21,10]) else (if i.val < 55 then #[22,12] else #[23,14]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[24,48] else #[25,50]) else (if i.val < 59 then #[26,52] else #[27,54])) else (if i.val < 62 then (if i.val < 61 then #[28,16] else #[29,18]) else (if i.val < 63 then #[30,20] else #[31,22])))))) : Array (Fin 64))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 64,
    i ≠ 63 → ranks (parents i) < ranks i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
theorem parent_next_checked : ∀ i : Fin 64,
    i ≠ 63 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 64 where
  rows := codes
  identity := 63
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 31) (n := 32) (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 64 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 64) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 64 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T27

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T28

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T28

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,1,0,3,6,5,4,7] : Array (Fin 8))[x.val]!
  invFun x := (#[2,1,0,3,6,5,4,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,3,4,5,6,7,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,2,3,4,5,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else (if j.val < 2 then generator1 else generator2))

def codes (i : Fin 64) : Fin (8^8) :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 358771 else 473431) else (if i.val < 3 then 874993 else 989653)) else (if i.val < 6 then (if i.val < 5 then 1390711 else 1538131) else (if i.val < 7 then 1906933 else 2054353))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2206526 else 2353946) else (if i.val < 11 then 2722748 else 2870168)) else (if i.val < 14 then (if i.val < 13 then 3271226 else 3385886) else (if i.val < 15 then 3787448 else 3902108)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 4488547 else 4603207) else (if i.val < 19 then 5004769 else 5119429)) else (if i.val < 22 then (if i.val < 21 then 5520487 else 5667907) else (if i.val < 23 then 6036709 else 6184129))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 6336302 else 6483722) else (if i.val < 27 then 6852524 else 6999944)) else (if i.val < 30 then (if i.val < 29 then 7401002 else 7515662) else (if i.val < 31 then 7917224 else 8031884))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 8728951 else 8876371) else (if i.val < 35 then 9245173 else 9392593)) else (if i.val < 38 then (if i.val < 37 then 9793651 else 9908311) else (if i.val < 39 then 10309873 else 10424533))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 10609466 else 10724126) else (if i.val < 43 then 11125688 else 11240348)) else (if i.val < 46 then (if i.val < 45 then 11641406 else 11788826) else (if i.val < 47 then 12157628 else 12305048)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 12858727 else 13006147) else (if i.val < 51 then 13374949 else 13522369)) else (if i.val < 54 then (if i.val < 53 then 13923427 else 14038087) else (if i.val < 55 then 14439649 else 14554309))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 14739242 else 14853902) else (if i.val < 59 then 15255464 else 15370124)) else (if i.val < 62 then (if i.val < 61 then 15771182 else 15918602) else (if i.val < 63 then 16287404 else 16434824))))))
def ranks (i : Fin 64) : ℕ :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 14 else 32) else (if i.val < 3 then 8 else 13)) else (if i.val < 6 then (if i.val < 5 then 21 else 9) else (if i.val < 7 then 5 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 22 else 10) else (if i.val < 11 then 41 else 20)) else (if i.val < 14 then (if i.val < 13 then 24 else 44) else (if i.val < 15 then 43 else 25)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 26 else 48) else (if i.val < 19 then 18 else 39)) else (if i.val < 22 then (if i.val < 21 then 40 else 19) else (if i.val < 23 then 17 else 7))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 34 else 23) else (if i.val < 27 then 50 else 42)) else (if i.val < 30 then (if i.val < 29 then 46 else 57) else (if i.val < 31 then 54 else 47))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 61 else 49) else (if i.val < 35 then 60 else 62)) else (if i.val < 38 then (if i.val < 37 then 59 else 63) else (if i.val < 39 then 51 else 38))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 33 else 15) else (if i.val < 43 then 55 else 36)) else (if i.val < 46 then (if i.val < 45 then 35 else 56) else (if i.val < 47 then 53 else 31)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 45 else 30) else (if i.val < 51 then 29 else 52)) else (if i.val < 54 then (if i.val < 53 then 37 else 58) else (if i.val < 55 then 28 else 12))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 6 else 11) else (if i.val < 59 then 1 else 27)) else (if i.val < 62 then (if i.val < 61 then 4 else 2) else (if i.val < 63 then 16 else 0))))))
def parents (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 6 else 3) else (if i.val < 3 then 7 else 6)) else (if i.val < 6 then (if i.val < 5 then 2 else 7) else (if i.val < 7 then 58 else 63))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2 else 7) else (if i.val < 11 then 18 else 23)) else (if i.val < 14 then (if i.val < 13 then 9 else 11) else (if i.val < 15 then 11 else 9)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 9 else 12) else (if i.val < 19 then 23 else 22)) else (if i.val < 22 then (if i.val < 21 then 18 else 23) else (if i.val < 23 then 56 else 61))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 5) else (if i.val < 27 then 16 else 21)) else (if i.val < 30 then (if i.val < 29 then 25 else 24) else (if i.val < 31 then 49 else 25))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 10 else 15) else (if i.val < 35 then 39 else 31)) else (if i.val < 38 then (if i.val < 37 then 43 else 46) else (if i.val < 39 then 59 else 62))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 3 else 6) else (if i.val < 43 then 47 else 41)) else (if i.val < 46 then (if i.val < 45 then 41 else 47) else (if i.val < 47 then 50 else 55)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 8 else 55) else (if i.val < 51 then 55 else 54)) else (if i.val < 54 then (if i.val < 53 then 41 else 44) else (if i.val < 55 then 57 else 60))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 61 else 60) else (if i.val < 59 then 63 else 57)) else (if i.val < 62 then (if i.val < 61 then 58 else 63) else (if i.val < 63 then 56 else 63))))))
def letters (i : Fin 64) : Fin 3 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 1) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 1 else 1) else (if i.val < 7 then 2 else 2))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2 else 2) else (if i.val < 11 then 2 else 2)) else (if i.val < 14 then (if i.val < 13 then 0 else 1) else (if i.val < 15 then 0 else 1)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 2 else 2) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 1 else 1) else (if i.val < 23 then 2 else 2))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 2 else 2) else (if i.val < 27 then 2 else 2)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 2 else 1))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 2 else 2) else (if i.val < 35 then 0 else 2)) else (if i.val < 38 then (if i.val < 37 then 2 else 2) else (if i.val < 39 then 2 else 2))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 2 else 2) else (if i.val < 43 then 0 else 1)) else (if i.val < 46 then (if i.val < 45 then 0 else 1) else (if i.val < 47 then 2 else 2)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 2 else 1) else (if i.val < 51 then 0 else 0)) else (if i.val < 54 then (if i.val < 53 then 2 else 2) else (if i.val < 55 then 2 else 2))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 0 else 1)) else (if i.val < 62 then (if i.val < 61 then 1 else 1) else (if i.val < 63 then 1 else 0))))))
def nextRow (i : Fin 64) (j : Fin 3) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[5,6,24] else #[4,3,56]) else (if i.val < 3 then #[7,4,8] else #[6,1,40])) else (if i.val < 6 then (if i.val < 5 then #[1,2,57] else #[0,7,25]) else (if i.val < 7 then #[3,0,41] else #[2,5,9]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[13,10,48] else #[12,15,16]) else (if i.val < 11 then #[15,8,32] else #[14,13,0])) else (if i.val < 14 then (if i.val < 13 then #[9,14,17] else #[8,11,49]) else (if i.val < 15 then #[11,12,1] else #[10,9,33])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[21,22,26] else #[20,19,58]) else (if i.val < 19 then #[23,20,10] else #[22,17,42])) else (if i.val < 22 then (if i.val < 21 then #[17,18,59] else #[16,23,27]) else (if i.val < 23 then #[19,16,43] else #[18,21,11]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[29,26,50] else #[28,31,18]) else (if i.val < 27 then #[31,24,34] else #[30,29,2])) else (if i.val < 30 then (if i.val < 29 then #[25,30,19] else #[24,27,51]) else (if i.val < 31 then #[27,28,3] else #[26,25,35]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[37,34,60] else #[36,39,28]) else (if i.val < 35 then #[39,32,44] else #[38,37,12])) else (if i.val < 38 then (if i.val < 37 then #[33,38,29] else #[32,35,61]) else (if i.val < 39 then #[35,36,13] else #[34,33,45]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[45,46,20] else #[44,43,52]) else (if i.val < 43 then #[47,44,4] else #[46,41,36])) else (if i.val < 46 then (if i.val < 45 then #[41,42,53] else #[40,47,21]) else (if i.val < 47 then #[43,40,37] else #[42,45,5])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[53,50,62] else #[52,55,30]) else (if i.val < 51 then #[55,48,46] else #[54,53,14])) else (if i.val < 54 then (if i.val < 53 then #[49,54,31] else #[48,51,63]) else (if i.val < 55 then #[51,52,15] else #[50,49,47]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[61,62,22] else #[60,59,54]) else (if i.val < 59 then #[63,60,6] else #[62,57,38])) else (if i.val < 62 then (if i.val < 61 then #[57,58,55] else #[56,63,23]) else (if i.val < 63 then #[59,56,39] else #[58,61,7])))))) : Array (Fin 64))[j.val]!
def prevRow (i : Fin 64) (j : Fin 3) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[5,6,11] else #[4,3,14]) else (if i.val < 3 then #[7,4,27] else #[6,1,30])) else (if i.val < 6 then (if i.val < 5 then #[1,2,42] else #[0,7,47]) else (if i.val < 7 then #[3,0,58] else #[2,5,63]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[13,10,2] else #[12,15,7]) else (if i.val < 11 then #[15,8,18] else #[14,13,23])) else (if i.val < 14 then (if i.val < 13 then #[9,14,35] else #[8,11,38]) else (if i.val < 15 then #[11,12,51] else #[10,9,54])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[21,22,9] else #[20,19,12]) else (if i.val < 19 then #[23,20,25] else #[22,17,28])) else (if i.val < 22 then (if i.val < 21 then #[17,18,40] else #[16,23,45]) else (if i.val < 23 then #[19,16,56] else #[18,21,61]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[29,26,0] else #[28,31,5]) else (if i.val < 27 then #[31,24,16] else #[30,29,21])) else (if i.val < 30 then (if i.val < 29 then #[25,30,33] else #[24,27,36]) else (if i.val < 31 then #[27,28,49] else #[26,25,52]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[37,34,10] else #[36,39,15]) else (if i.val < 35 then #[39,32,26] else #[38,37,31])) else (if i.val < 38 then (if i.val < 37 then #[33,38,43] else #[32,35,46]) else (if i.val < 39 then #[35,36,59] else #[34,33,62]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[45,46,3] else #[44,43,6]) else (if i.val < 43 then #[47,44,19] else #[46,41,22])) else (if i.val < 46 then (if i.val < 45 then #[41,42,34] else #[40,47,39]) else (if i.val < 47 then #[43,40,50] else #[42,45,55])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[53,50,8] else #[52,55,13]) else (if i.val < 51 then #[55,48,24] else #[54,53,29])) else (if i.val < 54 then (if i.val < 53 then #[49,54,41] else #[48,51,44]) else (if i.val < 55 then #[51,52,57] else #[50,49,60]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[61,62,1] else #[60,59,4]) else (if i.val < 59 then #[63,60,17] else #[62,57,20])) else (if i.val < 62 then (if i.val < 61 then #[57,58,32] else #[56,63,37]) else (if i.val < 63 then #[59,56,48] else #[58,61,53])))))) : Array (Fin 64))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 64,
    i ≠ 63 → ranks (parents i) < ranks i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
theorem parent_next_checked : ∀ i : Fin 64,
    i ≠ 63 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 64 where
  rows := codes
  identity := 63
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 31) (n := 32) (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 64 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 64) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 64 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T28

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T29

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T29

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  invFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,1,0,4,5,6,3,7] : Array (Fin 8))[x.val]!
  invFun x := (#[2,1,0,6,3,4,5,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,1,0,3,6,5,4,7] : Array (Fin 8))[x.val]!
  invFun x := (#[2,1,0,3,6,5,4,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 5) : Equiv.Perm (Fin 8) :=
  (if j.val < 2 then (if j.val < 1 then generator0 else generator1) else (if j.val < 3 then generator2 else (if j.val < 4 then generator3 else generator4)))

def codes (i : Fin 64) : Fin (8^8) :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 941143 else 1006033) else (if i.val < 3 then 1174103 else 1238993)) else (if i.val < 6 then (if i.val < 5 then 1457617 else 1521751) else (if i.val < 7 then 1690577 else 1754711))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 3038266 else 3102904) else (if i.val < 11 then 3271226 else 3335864)) else (if i.val < 14 then (if i.val < 13 then 3554488 else 3618874) else (if i.val < 15 then 3787448 else 3851834)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 5135809 else 5199943) else (if i.val < 19 then 5368769 else 5432903)) else (if i.val < 22 then (if i.val < 21 then 5651527 else 5716417) else (if i.val < 23 then 5884487 else 5949377))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 6336302 else 6529964) else (if i.val < 27 then 6583598 else 6648236)) else (if i.val < 30 then (if i.val < 29 then 6852524 else 7045934) else (if i.val < 31 then 8132012 else 8196398))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 8433397 else 8627059) else (if i.val < 35 then 8680693 else 8745331)) else (if i.val < 38 then (if i.val < 37 then 8949619 else 9143029) else (if i.val < 39 then 10229107 else 10293493))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 10530716 else 10724126) else (if i.val < 43 then 10778012 else 10842398)) else (if i.val < 46 then (if i.val < 45 then 11046686 else 11240348) else (if i.val < 47 then 12326174 else 12390812)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 12627811 else 12821221) else (if i.val < 51 then 12875107 else 12939493)) else (if i.val < 54 then (if i.val < 53 then 13143781 else 13337443) else (if i.val < 55 then 14423269 else 14487907))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 15621256 else 15685642) else (if i.val < 59 then 15854216 else 15918602)) else (if i.val < 62 then (if i.val < 61 then 16137226 else 16201864) else (if i.val < 63 then 16370186 else 16434824))))))
def ranks (i : Fin 64) : ℕ :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 23 else 9) else (if i.val < 3 then 25 else 8)) else (if i.val < 6 then (if i.val < 5 then 48 else 1) else (if i.val < 7 then 47 else 24))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 30 else 52) else (if i.val < 11 then 2 else 53)) else (if i.val < 14 then (if i.val < 13 then 11 else 31) else (if i.val < 15 then 12 else 29)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 6 else 57) else (if i.val < 19 then 37 else 56)) else (if i.val < 22 then (if i.val < 21 then 19 else 36) else (if i.val < 23 then 15 else 43))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 14 else 32) else (if i.val < 27 then 54 else 33)) else (if i.val < 30 then (if i.val < 29 then 3 else 55) else (if i.val < 31 then 35 else 13))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 16 else 45) else (if i.val < 35 then 59 else 7)) else (if i.val < 38 then (if i.val < 37 then 39 else 58) else (if i.val < 39 then 38 else 22))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 61 else 10) else (if i.val < 43 then 26 else 49)) else (if i.val < 46 then (if i.val < 45 then 40 else 27) else (if i.val < 47 then 50 else 60)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 62 else 51) else (if i.val < 51 then 34 else 46)) else (if i.val < 54 then (if i.val < 53 then 44 else 28) else (if i.val < 55 then 21 else 63))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 20 else 4) else (if i.val < 59 then 17 else 5)) else (if i.val < 62 then (if i.val < 61 then 41 else 18) else (if i.val < 63 then 42 else 0))))))
def parents (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 3 else 5) else (if i.val < 3 then 1 else 5)) else (if i.val < 6 then (if i.val < 5 then 0 else 63) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 12 else 15) else (if i.val < 11 then 63 else 15)) else (if i.val < 14 then (if i.val < 13 then 10 else 14) else (if i.val < 15 then 10 else 12)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 5 else 21) else (if i.val < 19 then 22 else 21)) else (if i.val < 22 then (if i.val < 21 then 59 else 22) else (if i.val < 23 then 57 else 20))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 28 else 31) else (if i.val < 27 then 25 else 31)) else (if i.val < 30 then (if i.val < 29 then 63 else 25) else (if i.val < 31 then 24 else 28))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 57 else 39) else (if i.val < 35 then 38 else 5)) else (if i.val < 38 then (if i.val < 37 then 32 else 38) else (if i.val < 39 then 32 else 35))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 44 else 10) else (if i.val < 43 then 41 else 2)) else (if i.val < 46 then (if i.val < 45 then 58 else 41) else (if i.val < 47 then 42 else 44)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 60 else 53) else (if i.val < 51 then 24 else 0)) else (if i.val < 54 then (if i.val < 53 then 56 else 12) else (if i.val < 55 then 16 else 52))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 59 else 63) else (if i.val < 59 then 57 else 63)) else (if i.val < 62 then (if i.val < 61 then 58 else 57) else (if i.val < 63 then 58 else 63))))))
def letters (i : Fin 64) : Fin 5 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 3 else 4) else (if i.val < 3 then 3 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 0) else (if i.val < 7 then 3 else 4))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 3) else (if i.val < 11 then 1 else 4)) else (if i.val < 14 then (if i.val < 13 then 3 else 3) else (if i.val < 15 then 4 else 3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 1 else 4) else (if i.val < 19 then 4 else 3)) else (if i.val < 22 then (if i.val < 21 then 0 else 3) else (if i.val < 23 then 0 else 3))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 4 else 3) else (if i.val < 27 then 3 else 4)) else (if i.val < 30 then (if i.val < 29 then 2 else 4) else (if i.val < 31 then 3 else 3))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 2 else 3) else (if i.val < 35 then 4 else 2)) else (if i.val < 38 then (if i.val < 37 then 4 else 3) else (if i.val < 39 then 3 else 4))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 4 else 2) else (if i.val < 43 then 3 else 2)) else (if i.val < 46 then (if i.val < 45 then 2 else 4) else (if i.val < 47 then 4 else 3)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 2 else 4) else (if i.val < 51 then 0 else 2)) else (if i.val < 54 then (if i.val < 53 then 2 else 2) else (if i.val < 55 then 2 else 3))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 3 else 3) else (if i.val < 59 then 3 else 4)) else (if i.val < 62 then (if i.val < 61 then 3 else 4) else (if i.val < 63 then 4 else 0))))))
def nextRow (i : Fin 64) (j : Fin 5) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[58,21,51,6,4] else #[14,20,39,2,5]) else (if i.val < 3 then #[56,23,43,4,6] else #[12,22,31,0,7])) else (if i.val < 6 then (if i.val < 5 then #[11,17,55,7,0] else #[63,16,35,3,1]) else (if i.val < 7 then #[9,19,47,5,2] else #[61,18,27,1,3]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[18,61,49,14,12] else #[6,60,37,10,13]) else (if i.val < 11 then #[16,63,41,12,14] else #[4,62,29,8,15])) else (if i.val < 14 then (if i.val < 13 then #[3,57,53,15,8] else #[23,56,33,11,9]) else (if i.val < 15 then #[1,59,45,13,10] else #[21,58,25,9,11])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[10,5,54,22,20] else #[62,4,34,18,21]) else (if i.val < 19 then #[8,7,46,20,22] else #[60,6,26,16,23])) else (if i.val < 22 then (if i.val < 21 then #[59,1,50,23,16] else #[15,0,38,19,17]) else (if i.val < 23 then #[57,3,42,21,18] else #[13,2,30,17,19]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[50,45,59,30,28] else #[38,44,15,26,29]) else (if i.val < 27 then #[48,47,19,28,30] else #[36,46,7,24,31])) else (if i.val < 30 then (if i.val < 29 then #[35,41,63,31,24] else #[55,40,11,27,25]) else (if i.val < 31 then #[33,43,23,29,26] else #[53,42,3,25,27]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[42,53,57,38,36] else #[30,52,13,34,37]) else (if i.val < 35 then #[40,55,17,36,38] else #[28,54,5,32,39])) else (if i.val < 38 then (if i.val < 37 then #[27,49,61,39,32] else #[47,48,9,35,33]) else (if i.val < 39 then #[25,51,21,37,34] else #[45,50,1,33,35]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[34,29,62,46,44] else #[54,28,10,42,45]) else (if i.val < 43 then #[32,31,22,44,46] else #[52,30,2,40,47])) else (if i.val < 46 then (if i.val < 45 then #[51,25,58,47,40] else #[39,24,14,43,41]) else (if i.val < 47 then #[49,27,18,45,42] else #[37,26,6,41,43])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[26,37,60,54,52] else #[46,36,8,50,53]) else (if i.val < 51 then #[24,39,20,52,54] else #[44,38,0,48,55])) else (if i.val < 54 then (if i.val < 53 then #[43,33,56,55,48] else #[31,32,12,51,49]) else (if i.val < 55 then #[41,35,16,53,50] else #[29,34,4,49,51]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[2,13,52,62,60] else #[22,12,32,58,61]) else (if i.val < 59 then #[0,15,44,60,62] else #[20,14,24,56,63])) else (if i.val < 62 then (if i.val < 61 then #[19,9,48,63,56] else #[7,8,36,59,57]) else (if i.val < 63 then #[17,11,40,61,58] else #[5,10,28,57,59])))))) : Array (Fin 64))[j.val]!
def prevRow (i : Fin 64) (j : Fin 5) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[58,21,51,3,4] else #[14,20,39,7,5]) else (if i.val < 3 then #[56,23,43,1,6] else #[12,22,31,5,7])) else (if i.val < 6 then (if i.val < 5 then #[11,17,55,2,0] else #[63,16,35,6,1]) else (if i.val < 7 then #[9,19,47,0,2] else #[61,18,27,4,3]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[18,61,49,11,12] else #[6,60,37,15,13]) else (if i.val < 11 then #[16,63,41,9,14] else #[4,62,29,13,15])) else (if i.val < 14 then (if i.val < 13 then #[3,57,53,10,8] else #[23,56,33,14,9]) else (if i.val < 15 then #[1,59,45,8,10] else #[21,58,25,12,11])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[10,5,54,19,20] else #[62,4,34,23,21]) else (if i.val < 19 then #[8,7,46,17,22] else #[60,6,26,21,23])) else (if i.val < 22 then (if i.val < 21 then #[59,1,50,18,16] else #[15,0,38,22,17]) else (if i.val < 23 then #[57,3,42,16,18] else #[13,2,30,20,19]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[50,45,59,27,28] else #[38,44,15,31,29]) else (if i.val < 27 then #[48,47,19,25,30] else #[36,46,7,29,31])) else (if i.val < 30 then (if i.val < 29 then #[35,41,63,26,24] else #[55,40,11,30,25]) else (if i.val < 31 then #[33,43,23,24,26] else #[53,42,3,28,27]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[42,53,57,35,36] else #[30,52,13,39,37]) else (if i.val < 35 then #[40,55,17,33,38] else #[28,54,5,37,39])) else (if i.val < 38 then (if i.val < 37 then #[27,49,61,34,32] else #[47,48,9,38,33]) else (if i.val < 39 then #[25,51,21,32,34] else #[45,50,1,36,35]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[34,29,62,43,44] else #[54,28,10,47,45]) else (if i.val < 43 then #[32,31,22,41,46] else #[52,30,2,45,47])) else (if i.val < 46 then (if i.val < 45 then #[51,25,58,42,40] else #[39,24,14,46,41]) else (if i.val < 47 then #[49,27,18,40,42] else #[37,26,6,44,43])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[26,37,60,51,52] else #[46,36,8,55,53]) else (if i.val < 51 then #[24,39,20,49,54] else #[44,38,0,53,55])) else (if i.val < 54 then (if i.val < 53 then #[43,33,56,50,48] else #[31,32,12,54,49]) else (if i.val < 55 then #[41,35,16,48,50] else #[29,34,4,52,51]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[2,13,52,59,60] else #[22,12,32,63,61]) else (if i.val < 59 then #[0,15,44,57,62] else #[20,14,24,61,63])) else (if i.val < 62 then (if i.val < 61 then #[19,9,48,58,56] else #[7,8,36,62,57]) else (if i.val < 63 then #[17,11,40,56,58] else #[5,10,28,60,59])))))) : Array (Fin 64))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 64,
    i ≠ 63 → ranks (parents i) < ranks i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
theorem parent_next_checked : ∀ i : Fin 64,
    i ≠ 63 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 64 where
  rows := codes
  identity := 63
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 31) (n := 32) (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 64 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 64) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 64 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T29

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T30

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T30

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,1,0,7,6,5,4,3] : Array (Fin 8))[x.val]!
  invFun x := (#[2,1,0,7,6,5,4,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,7,4,5,6,3,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,6,3,4,5,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else (if j.val < 2 then generator1 else generator2))

def codes (i : Fin 64) : Fin (8^8) :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 358771 else 473431) else (if i.val < 3 then 858613 else 1006033)) else (if i.val < 6 then (if i.val < 5 then 1390711 else 1538131) else (if i.val < 7 then 1923313 else 2037973))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2206526 else 2353946) else (if i.val < 11 then 2739128 else 2853788)) else (if i.val < 14 then (if i.val < 13 then 3271226 else 3385886) else (if i.val < 15 then 3771068 else 3918488)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 4472167 else 4619587) else (if i.val < 19 then 5004769 else 5119429)) else (if i.val < 22 then (if i.val < 21 then 5536867 else 5651527) else (if i.val < 23 then 6036709 else 6184129))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 6352682 else 6467342) else (if i.val < 27 then 6852524 else 6999944)) else (if i.val < 30 then (if i.val < 29 then 7384622 else 7532042) else (if i.val < 31 then 7917224 else 8031884))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 8728951 else 8876371) else (if i.val < 35 then 9261553 else 9376213)) else (if i.val < 38 then (if i.val < 37 then 9793651 else 9908311) else (if i.val < 39 then 10293493 else 10440913))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 10609466 else 10724126) else (if i.val < 43 then 11109308 else 11256728)) else (if i.val < 46 then (if i.val < 45 then 11641406 else 11788826) else (if i.val < 47 then 12174008 else 12288668)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 12875107 else 12989767) else (if i.val < 51 then 13374949 else 13522369)) else (if i.val < 54 then (if i.val < 53 then 13907047 else 14054467) else (if i.val < 55 then 14439649 else 14554309))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 14722862 else 14870282) else (if i.val < 59 then 15255464 else 15370124)) else (if i.val < 62 then (if i.val < 61 then 15787562 else 15902222) else (if i.val < 63 then 16287404 else 16434824))))))
def ranks (i : Fin 64) : ℕ :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 57 else 50) else (if i.val < 3 then 5 else 3)) else (if i.val < 6 then (if i.val < 5 then 61 else 45) else (if i.val < 7 then 8 else 13))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 46 else 24) else (if i.val < 11 then 36 else 54)) else (if i.val < 14 then (if i.val < 13 then 10 else 22) else (if i.val < 15 then 43 else 20)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 51 else 30) else (if i.val < 19 then 18 else 39)) else (if i.val < 22 then (if i.val < 21 then 49 else 26) else (if i.val < 23 then 17 else 7))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 6 else 11) else (if i.val < 27 then 60 else 44)) else (if i.val < 30 then (if i.val < 29 then 4 else 2) else (if i.val < 31 then 56 else 48))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 14 else 32) else (if i.val < 35 then 53 else 38)) else (if i.val < 38 then (if i.val < 37 then 21 else 9) else (if i.val < 39 then 62 else 63))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 58 else 35) else (if i.val < 43 then 55 else 31)) else (if i.val < 46 then (if i.val < 45 then 15 else 33) else (if i.val < 47 then 25 else 41)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 40 else 37) else (if i.val < 51 then 29 else 52)) else (if i.val < 54 then (if i.val < 53 then 42 else 19) else (if i.val < 55 then 28 else 12))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 34 else 23) else (if i.val < 59 then 1 else 27)) else (if i.val < 62 then (if i.val < 61 then 47 else 59) else (if i.val < 63 then 16 else 0))))))
def parents (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 43 else 46) else (if i.val < 3 then 58 else 63)) else (if i.val < 6 then (if i.val < 5 then 10 else 15) else (if i.val < 7 then 3 else 2))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 13 else 12) else (if i.val < 11 then 44 else 54)) else (if i.val < 14 then (if i.val < 13 then 3 else 6) else (if i.val < 15 then 18 else 23)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 21 else 55) else (if i.val < 19 then 23 else 22)) else (if i.val < 22 then (if i.val < 21 then 9 else 12) else (if i.val < 23 then 24 else 29))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 29 else 28) else (if i.val < 27 then 56 else 53)) else (if i.val < 30 then (if i.val < 29 then 58 else 63) else (if i.val < 31 then 17 else 57))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 2 else 7) else (if i.val < 35 then 59 else 62)) else (if i.val < 38 then (if i.val < 37 then 6 else 3) else (if i.val < 39 then 35 else 5))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 45 else 44) else (if i.val < 43 then 50 else 55)) else (if i.val < 46 then (if i.val < 45 then 2 else 7) else (if i.val < 47 then 12 else 22)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 22 else 44) else (if i.val < 51 then 55 else 21)) else (if i.val < 54 then (if i.val < 53 then 18 else 23) else (if i.val < 55 then 25 else 28))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 32 else 37) else (if i.val < 59 then 63 else 25)) else (if i.val < 62 then (if i.val < 61 then 57 else 56) else (if i.val < 63 then 24 else 63))))))
def letters (i : Fin 64) : Fin 3 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 2) else (if i.val < 3 then 2 else 2)) else (if i.val < 6 then (if i.val < 5 then 2 else 2) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 1 else 2)) else (if i.val < 14 then (if i.val < 13 then 2 else 2) else (if i.val < 15 then 2 else 2)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 1) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 2 else 2) else (if i.val < 23 then 2 else 2))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 1 else 2)) else (if i.val < 30 then (if i.val < 29 then 1 else 1) else (if i.val < 31 then 2 else 1))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 1 else 1) else (if i.val < 35 then 2 else 2)) else (if i.val < 38 then (if i.val < 37 then 1 else 1) else (if i.val < 39 then 0 else 1))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 0) else (if i.val < 43 then 2 else 2)) else (if i.val < 46 then (if i.val < 45 then 2 else 2) else (if i.val < 47 then 1 else 2)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 1 else 2) else (if i.val < 51 then 0 else 1)) else (if i.val < 54 then (if i.val < 53 then 1 else 1) else (if i.val < 55 then 2 else 2))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 2 else 2) else (if i.val < 59 then 0 else 1)) else (if i.val < 62 then (if i.val < 61 then 0 else 0) else (if i.val < 63 then 1 else 0))))))
def nextRow (i : Fin 64) (j : Fin 3) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[5,38,28] else #[4,35,60]) else (if i.val < 3 then #[7,32,44] else #[6,37,12])) else (if i.val < 6 then (if i.val < 5 then #[1,34,61] else #[0,39,29]) else (if i.val < 7 then #[3,36,13] else #[2,33,45]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[13,42,52] else #[12,47,20]) else (if i.val < 11 then #[15,44,4] else #[14,41,36])) else (if i.val < 14 then (if i.val < 13 then #[9,46,21] else #[8,43,53]) else (if i.val < 15 then #[11,40,37] else #[10,45,5])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[21,50,62] else #[20,55,30]) else (if i.val < 19 then #[23,52,14] else #[22,49,46])) else (if i.val < 22 then (if i.val < 21 then #[17,54,31] else #[16,51,63]) else (if i.val < 23 then #[19,48,47] else #[18,53,15]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[29,62,22] else #[28,59,54]) else (if i.val < 27 then #[31,56,38] else #[30,61,6])) else (if i.val < 30 then (if i.val < 29 then #[25,58,55] else #[24,63,23]) else (if i.val < 31 then #[27,60,7] else #[26,57,39]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[37,2,56] else #[36,7,24]) else (if i.val < 35 then #[39,4,8] else #[38,1,40])) else (if i.val < 38 then (if i.val < 37 then #[33,6,25] else #[32,3,57]) else (if i.val < 39 then #[35,0,41] else #[34,5,9]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[45,14,16] else #[44,11,48]) else (if i.val < 43 then #[47,8,32] else #[46,13,0])) else (if i.val < 46 then (if i.val < 45 then #[41,10,49] else #[40,15,17]) else (if i.val < 47 then #[43,12,1] else #[42,9,33])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[53,22,26] else #[52,19,58]) else (if i.val < 51 then #[55,16,42] else #[54,21,10])) else (if i.val < 54 then (if i.val < 53 then #[49,18,59] else #[48,23,27]) else (if i.val < 55 then #[51,20,11] else #[50,17,43]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[61,26,50] else #[60,31,18]) else (if i.val < 59 then #[63,28,2] else #[62,25,34])) else (if i.val < 62 then (if i.val < 61 then #[57,30,19] else #[56,27,51]) else (if i.val < 63 then #[59,24,35] else #[58,29,3])))))) : Array (Fin 64))[j.val]!
def prevRow (i : Fin 64) (j : Fin 3) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[5,38,43] else #[4,35,46]) else (if i.val < 3 then #[7,32,58] else #[6,37,63])) else (if i.val < 6 then (if i.val < 5 then #[1,34,10] else #[0,39,15]) else (if i.val < 7 then #[3,36,27] else #[2,33,30]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[13,42,34] else #[12,47,39]) else (if i.val < 11 then #[15,44,51] else #[14,41,54])) else (if i.val < 14 then (if i.val < 13 then #[9,46,3] else #[8,43,6]) else (if i.val < 15 then #[11,40,18] else #[10,45,23])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[21,50,40] else #[20,55,45]) else (if i.val < 19 then #[23,52,57] else #[22,49,60])) else (if i.val < 22 then (if i.val < 21 then #[17,54,9] else #[16,51,12]) else (if i.val < 23 then #[19,48,24] else #[18,53,29]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[29,62,33] else #[28,59,36]) else (if i.val < 27 then #[31,56,48] else #[30,61,53])) else (if i.val < 30 then (if i.val < 29 then #[25,58,0] else #[24,63,5]) else (if i.val < 31 then #[27,60,17] else #[26,57,20]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[37,2,42] else #[36,7,47]) else (if i.val < 35 then #[39,4,59] else #[38,1,62])) else (if i.val < 38 then (if i.val < 37 then #[33,6,11] else #[32,3,14]) else (if i.val < 39 then #[35,0,26] else #[34,5,31]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[45,14,35] else #[44,11,38]) else (if i.val < 43 then #[47,8,50] else #[46,13,55])) else (if i.val < 46 then (if i.val < 45 then #[41,10,2] else #[40,15,7]) else (if i.val < 47 then #[43,12,19] else #[42,9,22])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[53,22,41] else #[52,19,44]) else (if i.val < 51 then #[55,16,56] else #[54,21,61])) else (if i.val < 54 then (if i.val < 53 then #[49,18,8] else #[48,23,13]) else (if i.val < 55 then #[51,20,25] else #[50,17,28]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[61,26,32] else #[60,31,37]) else (if i.val < 59 then #[63,28,49] else #[62,25,52])) else (if i.val < 62 then (if i.val < 61 then #[57,30,1] else #[56,27,4]) else (if i.val < 63 then #[59,24,16] else #[58,29,21])))))) : Array (Fin 64))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 64,
    i ≠ 63 → ranks (parents i) < ranks i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
theorem parent_next_checked : ∀ i : Fin 64,
    i ≠ 63 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 64 where
  rows := codes
  identity := 63
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 31) (n := 32) (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 64 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 64) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 64 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T30

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T31

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T31

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,7,4,5,6,3] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,7,4,5,6,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  invFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else (if j.val < 2 then generator1 else generator2))

def codes (i : Fin 64) : Fin (8^8) :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 342391 else 358771) else (if i.val < 3 then 473431 else 489811)) else (if i.val < 6 then (if i.val < 5 then 1390711 else 1407091) else (if i.val < 7 then 1521751 else 1538131))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2206526 else 2222906) else (if i.val < 11 then 2337566 else 2353946)) else (if i.val < 14 then (if i.val < 13 then 3254846 else 3271226) else (if i.val < 15 then 3385886 else 3402266)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 4988389 else 5004769) else (if i.val < 19 then 5119429 else 5135809)) else (if i.val < 22 then (if i.val < 21 then 6036709 else 6053089) else (if i.val < 23 then 6167749 else 6184129))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 6852524 else 6868904) else (if i.val < 27 then 6983564 else 6999944)) else (if i.val < 30 then (if i.val < 29 then 7900844 else 7917224) else (if i.val < 31 then 8031884 else 8048264))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 8728951 else 8745331) else (if i.val < 35 then 8859991 else 8876371)) else (if i.val < 38 then (if i.val < 37 then 9777271 else 9793651) else (if i.val < 39 then 9908311 else 9924691))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 10593086 else 10609466) else (if i.val < 43 then 10724126 else 10740506)) else (if i.val < 46 then (if i.val < 45 then 11641406 else 11657786) else (if i.val < 47 then 11772446 else 11788826)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 13374949 else 13391329) else (if i.val < 51 then 13505989 else 13522369)) else (if i.val < 54 then (if i.val < 53 then 14423269 else 14439649) else (if i.val < 55 then 14554309 else 14570689))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 15239084 else 15255464) else (if i.val < 59 then 15370124 else 15386504)) else (if i.val < 62 then (if i.val < 61 then 16287404 else 16303784) else (if i.val < 63 then 16418444 else 16434824))))))
def ranks (i : Fin 64) : ℕ :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 39 else 46) else (if i.val < 3 then 27 else 33)) else (if i.val < 6 then (if i.val < 5 then 25 else 31) else (if i.val < 7 then 2 else 4))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 35 else 22) else (if i.val < 11 then 42 else 28)) else (if i.val < 14 then (if i.val < 13 then 24 else 3) else (if i.val < 15 then 30 else 5)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 48 else 13) else (if i.val < 19 then 15 else 7)) else (if i.val < 22 then (if i.val < 21 then 54 else 18) else (if i.val < 23 then 20 else 10))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 63 else 58) else (if i.val < 27 then 57 else 45)) else (if i.val < 30 then (if i.val < 29 then 55 else 21) else (if i.val < 31 then 17 else 1))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 53 else 59) else (if i.val < 35 then 40 else 47)) else (if i.val < 38 then (if i.val < 37 then 36 else 43) else (if i.val < 39 then 6 else 9))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 50 else 34) else (if i.val < 43 then 56 else 41)) else (if i.val < 46 then (if i.val < 45 then 37 else 8) else (if i.val < 47 then 44 else 11)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 60 else 23) else (if i.val < 51 then 26 else 14)) else (if i.val < 54 then (if i.val < 53 then 62 else 29) else (if i.val < 55 then 32 else 19))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 61 else 52) else (if i.val < 59 then 51 else 38)) else (if i.val < 62 then (if i.val < 61 then 49 else 16) else (if i.val < 63 then 12 else 0))))))
def parents (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 50 else 54) else (if i.val < 3 then 18 else 22)) else (if i.val < 6 then (if i.val < 5 then 51 else 55) else (if i.val < 7 then 63 else 31))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 49 else 62) else (if i.val < 11 then 53 else 30)) else (if i.val < 14 then (if i.val < 13 then 51 else 63) else (if i.val < 15 then 55 else 31)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 41 else 38) else (if i.val < 19 then 45 else 6)) else (if i.val < 22 then (if i.val < 21 then 43 else 39) else (if i.val < 23 then 47 else 7))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 42 else 46) else (if i.val < 27 then 10 else 14)) else (if i.val < 30 then (if i.val < 29 then 43 else 47) else (if i.val < 31 then 39 else 63))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 1) else (if i.val < 35 then 2 else 3)) else (if i.val < 38 then (if i.val < 37 then 49 else 53) else (if i.val < 39 then 6 else 7))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 8 else 9) else (if i.val < 43 then 10 else 11)) else (if i.val < 46 then (if i.val < 45 then 12 else 13) else (if i.val < 47 then 14 else 15)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 16 else 17) else (if i.val < 51 then 18 else 19)) else (if i.val < 54 then (if i.val < 53 then 20 else 21) else (if i.val < 55 then 22 else 23))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 40 else 44) else (if i.val < 59 then 8 else 12)) else (if i.val < 62 then (if i.val < 61 then 41 else 45) else (if i.val < 63 then 38 else 63))))))
def letters (i : Fin 64) : Fin 3 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 2) else (if i.val < 3 then 2 else 2)) else (if i.val < 6 then (if i.val < 5 then 2 else 2) else (if i.val < 7 then 1 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 2) else (if i.val < 11 then 1 else 2)) else (if i.val < 14 then (if i.val < 13 then 1 else 2) else (if i.val < 15 then 1 else 2)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 1 else 2) else (if i.val < 19 then 1 else 2)) else (if i.val < 22 then (if i.val < 21 then 1 else 2) else (if i.val < 23 then 1 else 2))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 2 else 2) else (if i.val < 27 then 2 else 2)) else (if i.val < 30 then (if i.val < 29 then 2 else 2) else (if i.val < 31 then 1 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 0) else (if i.val < 35 then 0 else 0)) else (if i.val < 38 then (if i.val < 37 then 2 else 2) else (if i.val < 39 then 0 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 0) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 0 else 0) else (if i.val < 47 then 0 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 0) else (if i.val < 51 then 0 else 0)) else (if i.val < 54 then (if i.val < 53 then 0 else 0) else (if i.val < 55 then 0 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 2 else 2) else (if i.val < 59 then 2 else 2)) else (if i.val < 62 then (if i.val < 61 then 2 else 2) else (if i.val < 63 then 1 else 0))))))
def nextRow (i : Fin 64) (j : Fin 3) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[32,57,50] else #[33,25,54]) else (if i.val < 3 then #[34,61,18] else #[35,29,22])) else (if i.val < 6 then (if i.val < 5 then #[36,59,51] else #[37,27,55]) else (if i.val < 7 then #[38,63,19] else #[39,31,23]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[40,49,58] else #[41,17,62]) else (if i.val < 11 then #[42,53,26] else #[43,21,30])) else (if i.val < 14 then (if i.val < 13 then #[44,51,59] else #[45,19,63]) else (if i.val < 15 then #[46,55,27] else #[47,23,31])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[48,41,34] else #[49,9,38]) else (if i.val < 19 then #[50,45,2] else #[51,13,6])) else (if i.val < 22 then (if i.val < 21 then #[52,43,35] else #[53,11,39]) else (if i.val < 23 then #[54,47,3] else #[55,15,7]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[56,33,42] else #[57,1,46]) else (if i.val < 27 then #[58,37,10] else #[59,5,14])) else (if i.val < 30 then (if i.val < 29 then #[60,35,43] else #[61,3,47]) else (if i.val < 31 then #[62,39,11] else #[63,7,15]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[0,56,48] else #[1,24,52]) else (if i.val < 35 then #[2,60,16] else #[3,28,20])) else (if i.val < 38 then (if i.val < 37 then #[4,58,49] else #[5,26,53]) else (if i.val < 39 then #[6,62,17] else #[7,30,21]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[8,48,56] else #[9,16,60]) else (if i.val < 43 then #[10,52,24] else #[11,20,28])) else (if i.val < 46 then (if i.val < 45 then #[12,50,57] else #[13,18,61]) else (if i.val < 47 then #[14,54,25] else #[15,22,29])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[16,40,32] else #[17,8,36]) else (if i.val < 51 then #[18,44,0] else #[19,12,4])) else (if i.val < 54 then (if i.val < 53 then #[20,42,33] else #[21,10,37]) else (if i.val < 55 then #[22,46,1] else #[23,14,5]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[24,32,40] else #[25,0,44]) else (if i.val < 59 then #[26,36,8] else #[27,4,12])) else (if i.val < 62 then (if i.val < 61 then #[28,34,41] else #[29,2,45]) else (if i.val < 63 then #[30,38,9] else #[31,6,13])))))) : Array (Fin 64))[j.val]!
def prevRow (i : Fin 64) (j : Fin 3) : Fin 64 :=
  ((if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[32,57,50] else #[33,25,54]) else (if i.val < 3 then #[34,61,18] else #[35,29,22])) else (if i.val < 6 then (if i.val < 5 then #[36,59,51] else #[37,27,55]) else (if i.val < 7 then #[38,63,19] else #[39,31,23]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[40,49,58] else #[41,17,62]) else (if i.val < 11 then #[42,53,26] else #[43,21,30])) else (if i.val < 14 then (if i.val < 13 then #[44,51,59] else #[45,19,63]) else (if i.val < 15 then #[46,55,27] else #[47,23,31])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[48,41,34] else #[49,9,38]) else (if i.val < 19 then #[50,45,2] else #[51,13,6])) else (if i.val < 22 then (if i.val < 21 then #[52,43,35] else #[53,11,39]) else (if i.val < 23 then #[54,47,3] else #[55,15,7]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[56,33,42] else #[57,1,46]) else (if i.val < 27 then #[58,37,10] else #[59,5,14])) else (if i.val < 30 then (if i.val < 29 then #[60,35,43] else #[61,3,47]) else (if i.val < 31 then #[62,39,11] else #[63,7,15]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[0,56,48] else #[1,24,52]) else (if i.val < 35 then #[2,60,16] else #[3,28,20])) else (if i.val < 38 then (if i.val < 37 then #[4,58,49] else #[5,26,53]) else (if i.val < 39 then #[6,62,17] else #[7,30,21]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[8,48,56] else #[9,16,60]) else (if i.val < 43 then #[10,52,24] else #[11,20,28])) else (if i.val < 46 then (if i.val < 45 then #[12,50,57] else #[13,18,61]) else (if i.val < 47 then #[14,54,25] else #[15,22,29])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[16,40,32] else #[17,8,36]) else (if i.val < 51 then #[18,44,0] else #[19,12,4])) else (if i.val < 54 then (if i.val < 53 then #[20,42,33] else #[21,10,37]) else (if i.val < 55 then #[22,46,1] else #[23,14,5]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[24,32,40] else #[25,0,44]) else (if i.val < 59 then #[26,36,8] else #[27,4,12])) else (if i.val < 62 then (if i.val < 61 then #[28,34,41] else #[29,2,45]) else (if i.val < 63 then #[30,38,9] else #[31,6,13])))))) : Array (Fin 64))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 64,
    i ≠ 63 → ranks (parents i) < ranks i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
theorem parent_next_checked : ∀ i : Fin 64,
    i ≠ 63 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 64 where
  rows := codes
  identity := 63
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 31) (n := 32) (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 64 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 64) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 64 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T31

end
end

end

section

@[expose] public section

/-!
# Compact literal action certificate 8T35

Generated from the original menu permutations by export_lean_menu_cayley.py.
All finite equations use Lean's kernel. BFS parents establish actual group
membership; numeric permutation codes establish faithfulness. This certifies
this original action, not finite-menu or normal-registry completeness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryMenuCayley8T35

def generator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,7,4,5,6,3] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,7,4,5,6,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,1,0,3,6,5,4,7] : Array (Fin 8))[x.val]!
  invFun x := (#[2,1,0,3,6,5,4,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,7,4,5,6,3,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,0,1,6,3,4,5,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  (if j.val < 1 then generator0 else (if j.val < 2 then generator1 else generator2))

def codes (i : Fin 128) : Fin (8^8) :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 342391 else 358771) else (if i.val < 3 then 473431 else 489811)) else (if i.val < 6 then (if i.val < 5 then 858613 else 874993) else (if i.val < 7 then 989653 else 1006033))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1390711 else 1407091) else (if i.val < 11 then 1521751 else 1538131)) else (if i.val < 14 then (if i.val < 13 then 1906933 else 1923313) else (if i.val < 15 then 2037973 else 2054353)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 2206526 else 2222906) else (if i.val < 19 then 2337566 else 2353946)) else (if i.val < 22 then (if i.val < 21 then 2722748 else 2739128) else (if i.val < 23 then 2853788 else 2870168))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 3254846 else 3271226) else (if i.val < 27 then 3385886 else 3402266)) else (if i.val < 30 then (if i.val < 29 then 3771068 else 3787448) else (if i.val < 31 then 3902108 else 3918488))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 4472167 else 4488547) else (if i.val < 35 then 4603207 else 4619587)) else (if i.val < 38 then (if i.val < 37 then 4988389 else 5004769) else (if i.val < 39 then 5119429 else 5135809))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 5520487 else 5536867) else (if i.val < 43 then 5651527 else 5667907)) else (if i.val < 46 then (if i.val < 45 then 6036709 else 6053089) else (if i.val < 47 then 6167749 else 6184129)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 6336302 else 6352682) else (if i.val < 51 then 6467342 else 6483722)) else (if i.val < 54 then (if i.val < 53 then 6852524 else 6868904) else (if i.val < 55 then 6983564 else 6999944))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 7384622 else 7401002) else (if i.val < 59 then 7515662 else 7532042)) else (if i.val < 62 then (if i.val < 61 then 7900844 else 7917224) else (if i.val < 63 then 8031884 else 8048264)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 8728951 else 8745331) else (if i.val < 67 then 8859991 else 8876371)) else (if i.val < 70 then (if i.val < 69 then 9245173 else 9261553) else (if i.val < 71 then 9376213 else 9392593))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 9777271 else 9793651) else (if i.val < 75 then 9908311 else 9924691)) else (if i.val < 78 then (if i.val < 77 then 10293493 else 10309873) else (if i.val < 79 then 10424533 else 10440913)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 10593086 else 10609466) else (if i.val < 83 then 10724126 else 10740506)) else (if i.val < 86 then (if i.val < 85 then 11109308 else 11125688) else (if i.val < 87 then 11240348 else 11256728))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 11641406 else 11657786) else (if i.val < 91 then 11772446 else 11788826)) else (if i.val < 94 then (if i.val < 93 then 12157628 else 12174008) else (if i.val < 95 then 12288668 else 12305048))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 12858727 else 12875107) else (if i.val < 99 then 12989767 else 13006147)) else (if i.val < 102 then (if i.val < 101 then 13374949 else 13391329) else (if i.val < 103 then 13505989 else 13522369))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 13907047 else 13923427) else (if i.val < 107 then 14038087 else 14054467)) else (if i.val < 110 then (if i.val < 109 then 14423269 else 14439649) else (if i.val < 111 then 14554309 else 14570689)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 14722862 else 14739242) else (if i.val < 115 then 14853902 else 14870282)) else (if i.val < 118 then (if i.val < 117 then 15239084 else 15255464) else (if i.val < 119 then 15370124 else 15386504))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 15771182 else 15787562) else (if i.val < 123 then 15902222 else 15918602)) else (if i.val < 126 then (if i.val < 125 then 16287404 else 16303784) else (if i.val < 127 then 16418444 else 16434824)))))))
def ranks (i : Fin 128) : ℕ :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 71 else 86) else (if i.val < 3 then 46 else 59)) else (if i.val < 6 then (if i.val < 5 then 100 else 69) else (if i.val < 7 then 74 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 45 else 58) else (if i.val < 11 then 8 else 12)) else (if i.val < 14 then (if i.val < 13 then 110 else 84) else (if i.val < 15 then 89 else 5)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 118 else 18) else (if i.val < 19 then 122 else 24)) else (if i.val < 22 then (if i.val < 21 then 105 else 27) else (if i.val < 23 then 115 else 35))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 44 else 9) else (if i.val < 27 then 57 else 13)) else (if i.val < 30 then (if i.val < 29 then 31 else 16) else (if i.val < 31 then 39 else 22))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 50 else 63) else (if i.val < 35 then 33 else 41)) else (if i.val < 38 then (if i.val < 37 then 78 else 48) else (if i.val < 39 then 53 else 6))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 32 else 40) else (if i.val < 43 then 15 else 21)) else (if i.val < 46 then (if i.val < 45 then 93 else 61) else (if i.val < 47 then 66 else 10)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 124 else 114) else (if i.val < 51 then 112 else 37)) else (if i.val < 54 then (if i.val < 53 then 117 else 97) else (if i.val < 55 then 95 else 55))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 111 else 90) else (if i.val < 59 then 83 else 4)) else (if i.val < 62 then (if i.val < 61 then 94 else 67) else (if i.val < 63 then 60 else 1)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 99 else 109) else (if i.val < 67 then 73 else 88)) else (if i.val < 70 then (if i.val < 69 then 119 else 98) else (if i.val < 71 then 103 else 7))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 72 else 87) else (if i.val < 75 then 17 else 23)) else (if i.val < 78 then (if i.val < 77 then 123 else 108) else (if i.val < 79 then 113 else 11)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 126 else 30) else (if i.val < 83 then 127 else 38)) else (if i.val < 86 then (if i.val < 85 then 121 else 43) else (if i.val < 87 then 125 else 56))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 70 else 19) else (if i.val < 91 then 85 else 25)) else (if i.val < 94 then (if i.val < 93 then 49 else 28) else (if i.val < 95 then 62 else 36))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 77 else 92) else (if i.val < 99 then 52 else 65)) else (if i.val < 102 then (if i.val < 101 then 106 else 76) else (if i.val < 103 then 81 else 14))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 51 else 64) else (if i.val < 107 then 26 else 34)) else (if i.val < 110 then (if i.val < 109 then 116 else 91) else (if i.val < 111 then 96 else 20)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 120 else 104) else (if i.val < 115 then 102 else 29)) else (if i.val < 118 then (if i.val < 117 then 107 else 82) else (if i.val < 119 then 80 else 42))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 101 else 75) else (if i.val < 123 then 68 else 2)) else (if i.val < 126 then (if i.val < 125 then 79 else 54) else (if i.val < 127 then 47 else 0)))))))
def parents (i : Fin 128) : Fin 128 :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 85 else 87) else (if i.val < 3 then 93 else 95)) else (if i.val < 6 then (if i.val < 5 then 0 else 119) else (if i.val < 7 then 2 else 127))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 21 else 23) else (if i.val < 11 then 7 else 15)) else (if i.val < 14 then (if i.val < 13 then 1 else 55) else (if i.val < 15 then 3 else 63)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 69 else 71) else (if i.val < 19 then 77 else 79)) else (if i.val < 22 then (if i.val < 21 then 101 else 103) else (if i.val < 23 then 109 else 111))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 21 else 7) else (if i.val < 27 then 23 else 15)) else (if i.val < 30 then (if i.val < 29 then 17 else 39) else (if i.val < 31 then 19 else 47))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 81 else 83) else (if i.val < 35 then 89 else 91)) else (if i.val < 38 then (if i.val < 37 then 32 else 115) else (if i.val < 39 then 34 else 123))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 17 else 19) else (if i.val < 43 then 39 else 47)) else (if i.val < 46 then (if i.val < 45 then 33 else 51) else (if i.val < 47 then 35 else 59)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 65 else 67) else (if i.val < 51 then 73 else 75)) else (if i.val < 54 then (if i.val < 53 then 97 else 99) else (if i.val < 55 then 105 else 107))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 1 else 3) else (if i.val < 59 then 55 else 63)) else (if i.val < 62 then (if i.val < 61 then 33 else 35) else (if i.val < 63 then 51 else 127)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 0 else 1) else (if i.val < 67 then 2 else 3)) else (if i.val < 70 then (if i.val < 69 then 64 else 5) else (if i.val < 71 then 66 else 7))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 8 else 9) else (if i.val < 75 then 71 else 79)) else (if i.val < 78 then (if i.val < 77 then 65 else 13) else (if i.val < 79 then 67 else 15)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 16 else 17) else (if i.val < 83 then 18 else 19)) else (if i.val < 86 then (if i.val < 85 then 20 else 21) else (if i.val < 87 then 22 else 23))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 85 else 25) else (if i.val < 91 then 87 else 27)) else (if i.val < 94 then (if i.val < 93 then 81 else 29) else (if i.val < 95 then 83 else 31))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 32 else 33) else (if i.val < 99 then 34 else 35)) else (if i.val < 102 then (if i.val < 101 then 96 else 37) else (if i.val < 103 then 98 else 39))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 40 else 41) else (if i.val < 107 then 103 else 111)) else (if i.val < 110 then (if i.val < 109 then 97 else 45) else (if i.val < 111 then 99 else 47)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 64 else 66) else (if i.val < 115 then 72 else 74)) else (if i.val < 118 then (if i.val < 117 then 96 else 98) else (if i.val < 119 then 104 else 106))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 0 else 2) else (if i.val < 123 then 119 else 127)) else (if i.val < 126 then (if i.val < 125 then 32 else 34) else (if i.val < 127 then 115 else 127)))))))
def letters (i : Fin 128) : Fin 3 :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 2) else (if i.val < 3 then 2 else 2)) else (if i.val < 6 then (if i.val < 5 then 1 else 2) else (if i.val < 7 then 1 else 2))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2 else 2) else (if i.val < 11 then 1 else 1)) else (if i.val < 14 then (if i.val < 13 then 1 else 2) else (if i.val < 15 then 1 else 2)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 2 else 2) else (if i.val < 19 then 2 else 2)) else (if i.val < 22 then (if i.val < 21 then 2 else 2) else (if i.val < 23 then 2 else 2))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 2) else (if i.val < 27 then 1 else 2)) else (if i.val < 30 then (if i.val < 29 then 1 else 2) else (if i.val < 31 then 1 else 2))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 2 else 2) else (if i.val < 35 then 2 else 2)) else (if i.val < 38 then (if i.val < 37 then 1 else 2) else (if i.val < 39 then 1 else 2))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 2 else 2) else (if i.val < 43 then 1 else 1)) else (if i.val < 46 then (if i.val < 45 then 1 else 2) else (if i.val < 47 then 1 else 2)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 2 else 2) else (if i.val < 51 then 2 else 2)) else (if i.val < 54 then (if i.val < 53 then 2 else 2) else (if i.val < 55 then 2 else 2))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 2 else 2) else (if i.val < 59 then 1 else 1)) else (if i.val < 62 then (if i.val < 61 then 2 else 2) else (if i.val < 63 then 1 else 0)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 0 else 0) else (if i.val < 67 then 0 else 0)) else (if i.val < 70 then (if i.val < 69 then 1 else 0) else (if i.val < 71 then 1 else 0))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 0 else 0) else (if i.val < 75 then 1 else 1)) else (if i.val < 78 then (if i.val < 77 then 1 else 0) else (if i.val < 79 then 1 else 0)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 0 else 0) else (if i.val < 83 then 0 else 0)) else (if i.val < 86 then (if i.val < 85 then 0 else 0) else (if i.val < 87 then 0 else 0))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 1 else 0) else (if i.val < 91 then 1 else 0)) else (if i.val < 94 then (if i.val < 93 then 1 else 0) else (if i.val < 95 then 1 else 0))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 0 else 0) else (if i.val < 99 then 0 else 0)) else (if i.val < 102 then (if i.val < 101 then 1 else 0) else (if i.val < 103 then 1 else 0))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 0 else 0) else (if i.val < 107 then 1 else 1)) else (if i.val < 110 then (if i.val < 109 then 1 else 0) else (if i.val < 111 then 1 else 0)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 2 else 2) else (if i.val < 115 then 2 else 2)) else (if i.val < 118 then (if i.val < 117 then 2 else 2) else (if i.val < 119 then 2 else 2))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 2 else 2) else (if i.val < 123 then 1 else 1)) else (if i.val < 126 then (if i.val < 125 then 2 else 2) else (if i.val < 127 then 1 else 0)))))))
def nextRow (i : Fin 128) (j : Fin 3) : Fin 128 :=
  ((if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[64,4,120] else #[65,12,56]) else (if i.val < 3 then #[66,6,121] else #[67,14,57])) else (if i.val < 6 then (if i.val < 5 then #[68,0,88] else #[69,8,24]) else (if i.val < 7 then #[70,2,89] else #[71,10,25]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[72,5,122] else #[73,13,58]) else (if i.val < 11 then #[74,7,123] else #[75,15,59])) else (if i.val < 14 then (if i.val < 13 then #[76,1,90] else #[77,9,26]) else (if i.val < 15 then #[78,3,91] else #[79,11,27])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[80,20,104] else #[81,28,40]) else (if i.val < 19 then #[82,22,105] else #[83,30,41])) else (if i.val < 22 then (if i.val < 21 then #[84,16,72] else #[85,24,8]) else (if i.val < 23 then #[86,18,73] else #[87,26,9]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[88,21,106] else #[89,29,42]) else (if i.val < 27 then #[90,23,107] else #[91,31,43])) else (if i.val < 30 then (if i.val < 29 then #[92,17,74] else #[93,25,10]) else (if i.val < 31 then #[94,19,75] else #[95,27,11]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[96,36,124] else #[97,44,60]) else (if i.val < 35 then #[98,38,125] else #[99,46,61])) else (if i.val < 38 then (if i.val < 37 then #[100,32,92] else #[101,40,28]) else (if i.val < 39 then #[102,34,93] else #[103,42,29]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[104,37,126] else #[105,45,62]) else (if i.val < 43 then #[106,39,127] else #[107,47,63])) else (if i.val < 46 then (if i.val < 45 then #[108,33,94] else #[109,41,30]) else (if i.val < 47 then #[110,35,95] else #[111,43,31])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[112,52,108] else #[113,60,44]) else (if i.val < 51 then #[114,54,109] else #[115,62,45])) else (if i.val < 54 then (if i.val < 53 then #[116,48,76] else #[117,56,12]) else (if i.val < 55 then #[118,50,77] else #[119,58,13]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[120,53,110] else #[121,61,46]) else (if i.val < 59 then #[122,55,111] else #[123,63,47])) else (if i.val < 62 then (if i.val < 61 then #[124,49,78] else #[125,57,14]) else (if i.val < 63 then #[126,51,79] else #[127,59,15])))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then #[0,68,112] else #[1,76,48]) else (if i.val < 67 then #[2,70,113] else #[3,78,49])) else (if i.val < 70 then (if i.val < 69 then #[4,64,80] else #[5,72,16]) else (if i.val < 71 then #[6,66,81] else #[7,74,17]))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then #[8,69,114] else #[9,77,50]) else (if i.val < 75 then #[10,71,115] else #[11,79,51])) else (if i.val < 78 then (if i.val < 77 then #[12,65,82] else #[13,73,18]) else (if i.val < 79 then #[14,67,83] else #[15,75,19])))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then #[16,84,96] else #[17,92,32]) else (if i.val < 83 then #[18,86,97] else #[19,94,33])) else (if i.val < 86 then (if i.val < 85 then #[20,80,64] else #[21,88,0]) else (if i.val < 87 then #[22,82,65] else #[23,90,1]))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then #[24,85,98] else #[25,93,34]) else (if i.val < 91 then #[26,87,99] else #[27,95,35])) else (if i.val < 94 then (if i.val < 93 then #[28,81,66] else #[29,89,2]) else (if i.val < 95 then #[30,83,67] else #[31,91,3]))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then #[32,100,116] else #[33,108,52]) else (if i.val < 99 then #[34,102,117] else #[35,110,53])) else (if i.val < 102 then (if i.val < 101 then #[36,96,84] else #[37,104,20]) else (if i.val < 103 then #[38,98,85] else #[39,106,21]))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then #[40,101,118] else #[41,109,54]) else (if i.val < 107 then #[42,103,119] else #[43,111,55])) else (if i.val < 110 then (if i.val < 109 then #[44,97,86] else #[45,105,22]) else (if i.val < 111 then #[46,99,87] else #[47,107,23])))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then #[48,116,100] else #[49,124,36]) else (if i.val < 115 then #[50,118,101] else #[51,126,37])) else (if i.val < 118 then (if i.val < 117 then #[52,112,68] else #[53,120,4]) else (if i.val < 119 then #[54,114,69] else #[55,122,5]))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then #[56,117,102] else #[57,125,38]) else (if i.val < 123 then #[58,119,103] else #[59,127,39])) else (if i.val < 126 then (if i.val < 125 then #[60,113,70] else #[61,121,6]) else (if i.val < 127 then #[62,115,71] else #[63,123,7]))))))) : Array (Fin 128))[j.val]!
def prevRow (i : Fin 128) (j : Fin 3) : Fin 128 :=
  ((if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[64,4,85] else #[65,12,87]) else (if i.val < 3 then #[66,6,93] else #[67,14,95])) else (if i.val < 6 then (if i.val < 5 then #[68,0,117] else #[69,8,119]) else (if i.val < 7 then #[70,2,125] else #[71,10,127]))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then #[72,5,21] else #[73,13,23]) else (if i.val < 11 then #[74,7,29] else #[75,15,31])) else (if i.val < 14 then (if i.val < 13 then #[76,1,53] else #[77,9,55]) else (if i.val < 15 then #[78,3,61] else #[79,11,63])))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then #[80,20,69] else #[81,28,71]) else (if i.val < 19 then #[82,22,77] else #[83,30,79])) else (if i.val < 22 then (if i.val < 21 then #[84,16,101] else #[85,24,103]) else (if i.val < 23 then #[86,18,109] else #[87,26,111]))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then #[88,21,5] else #[89,29,7]) else (if i.val < 27 then #[90,23,13] else #[91,31,15])) else (if i.val < 30 then (if i.val < 29 then #[92,17,37] else #[93,25,39]) else (if i.val < 31 then #[94,19,45] else #[95,27,47]))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then #[96,36,81] else #[97,44,83]) else (if i.val < 35 then #[98,38,89] else #[99,46,91])) else (if i.val < 38 then (if i.val < 37 then #[100,32,113] else #[101,40,115]) else (if i.val < 39 then #[102,34,121] else #[103,42,123]))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then #[104,37,17] else #[105,45,19]) else (if i.val < 43 then #[106,39,25] else #[107,47,27])) else (if i.val < 46 then (if i.val < 45 then #[108,33,49] else #[109,41,51]) else (if i.val < 47 then #[110,35,57] else #[111,43,59])))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then #[112,52,65] else #[113,60,67]) else (if i.val < 51 then #[114,54,73] else #[115,62,75])) else (if i.val < 54 then (if i.val < 53 then #[116,48,97] else #[117,56,99]) else (if i.val < 55 then #[118,50,105] else #[119,58,107]))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then #[120,53,1] else #[121,61,3]) else (if i.val < 59 then #[122,55,9] else #[123,63,11])) else (if i.val < 62 then (if i.val < 61 then #[124,49,33] else #[125,57,35]) else (if i.val < 63 then #[126,51,41] else #[127,59,43])))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then #[0,68,84] else #[1,76,86]) else (if i.val < 67 then #[2,70,92] else #[3,78,94])) else (if i.val < 70 then (if i.val < 69 then #[4,64,116] else #[5,72,118]) else (if i.val < 71 then #[6,66,124] else #[7,74,126]))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then #[8,69,20] else #[9,77,22]) else (if i.val < 75 then #[10,71,28] else #[11,79,30])) else (if i.val < 78 then (if i.val < 77 then #[12,65,52] else #[13,73,54]) else (if i.val < 79 then #[14,67,60] else #[15,75,62])))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then #[16,84,68] else #[17,92,70]) else (if i.val < 83 then #[18,86,76] else #[19,94,78])) else (if i.val < 86 then (if i.val < 85 then #[20,80,100] else #[21,88,102]) else (if i.val < 87 then #[22,82,108] else #[23,90,110]))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then #[24,85,4] else #[25,93,6]) else (if i.val < 91 then #[26,87,12] else #[27,95,14])) else (if i.val < 94 then (if i.val < 93 then #[28,81,36] else #[29,89,38]) else (if i.val < 95 then #[30,83,44] else #[31,91,46]))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then #[32,100,80] else #[33,108,82]) else (if i.val < 99 then #[34,102,88] else #[35,110,90])) else (if i.val < 102 then (if i.val < 101 then #[36,96,112] else #[37,104,114]) else (if i.val < 103 then #[38,98,120] else #[39,106,122]))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then #[40,101,16] else #[41,109,18]) else (if i.val < 107 then #[42,103,24] else #[43,111,26])) else (if i.val < 110 then (if i.val < 109 then #[44,97,48] else #[45,105,50]) else (if i.val < 111 then #[46,99,56] else #[47,107,58])))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then #[48,116,64] else #[49,124,66]) else (if i.val < 115 then #[50,118,72] else #[51,126,74])) else (if i.val < 118 then (if i.val < 117 then #[52,112,96] else #[53,120,98]) else (if i.val < 119 then #[54,114,104] else #[55,122,106]))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then #[56,117,0] else #[57,125,2]) else (if i.val < 123 then #[58,119,8] else #[59,127,10])) else (if i.val < 126 then (if i.val < 125 then #[60,113,32] else #[61,121,34]) else (if i.val < 127 then #[62,115,40] else #[63,123,42]))))))) : Array (Fin 128))[j.val]!

theorem parent_lt_checked : ∀ i : Fin 128,
    i ≠ 127 → ranks (parents i) < ranks i := (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))
theorem parent_next_checked : ∀ i : Fin 128,
    i ≠ 127 → nextRow (parents i) (letters i) = i := (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))

def certificate : EncodedCayleyCertificate
    (permutationGeneratorEncoding generators) 128 where
  rows := codes
  identity := 127
  identity_eq := by decide +kernel
  next := nextRow
  next_eq := (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))
  rank := ranks
  parent i _ := parents i
  letter i _ := letters i
  parent_lt := parent_lt_checked
  parent_next := parent_next_checked

private theorem codes_strict : StrictMono codes :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.addCases (m := 63) (n := 64) (Fin.addCases (m := 31) (n := 32) (Fin.addCases (m := 15) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))

theorem rows_injective : Function.Injective certificate.rows := codes_strict.injective

theorem exact_card : Nat.card (Subgroup.closure (Set.range generators)) = 128 :=
  certificate.card_closure rows_injective

theorem prev_checked : ∀ i j, certificate.next (prevRow i j) j = i :=
  (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))

/-- Executable multiplication and inverse, with laws proved by faithfulness. -/
@[reducible] def group : Group (FiniteGroupRow 128) :=
  certificate.rowGroup rows_injective prevRow prev_checked

/-- Exact identification with the original literal permutation subgroup. -/
def originalEquiv : letI := group
    FiniteGroupRow 128 ≃* Subgroup.closure (Set.range generators) :=
  certificate.rowEquiv rows_injective prevRow prev_checked

end SymmetricSubgroupAsymptotics.BinaryMenuCayley8T35

end
end

end
