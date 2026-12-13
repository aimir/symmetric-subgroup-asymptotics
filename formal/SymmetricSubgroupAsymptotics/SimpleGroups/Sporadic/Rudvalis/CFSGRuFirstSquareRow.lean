import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.CFSGRuFirstPackedSourceColumns
section

/-! ONE selected row0 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow0
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 84939139
  | 2 => 1
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 0 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 0 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 0 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 0 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 0 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 0 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow0

end

section

/-! ONE selected row1 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow1
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 2
  | 1 => 85574168
  | 2 => 2
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 1 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 1 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 1 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 1 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 1 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 1 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow1

end

section

/-! ONE selected row2 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow2
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4
  | 1 => 184392717
  | 2 => 4
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 2 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 2 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 2 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 2 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 2 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 2 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow2

end

section

/-! ONE selected row3 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow3
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 8
  | 1 => 84418247
  | 2 => 8
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 3 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 3 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 3 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 3 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 3 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 3 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow3

end

section

/-! ONE selected row4 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow4
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 16
  | 1 => 53745007
  | 2 => 16
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 4 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 4 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 4 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 4 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 4 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 4 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow4

end

section

/-! ONE selected row5 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow5
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 32
  | 1 => 40366483
  | 2 => 32
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 5 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 5 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 5 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 5 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 5 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 5 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow5

end

section

/-! ONE selected row6 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow6
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 64
  | 1 => 203407393
  | 2 => 64
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 6 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 6 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 6 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 6 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 6 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 6 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow6

end

section

/-! ONE selected row7 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow7
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 128
  | 1 => 257155371
  | 2 => 128
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 7 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 7 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 7 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 7 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 7 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 7 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow7

end

section

/-! ONE selected row8 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow8
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 256
  | 1 => 132491112
  | 2 => 256
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 8 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 8 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 8 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 8 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 8 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 8 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow8

end

section

/-! ONE selected row9 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow9
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 512
  | 1 => 7316447
  | 2 => 512
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 9 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 9 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 9 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 9 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 9 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 9 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow9

end

section

/-! ONE selected row10 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow10
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1024
  | 1 => 44168322
  | 2 => 1024
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 10 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 10 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 10 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 10 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 10 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 10 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow10

end

section

/-! ONE selected row11 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow11
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 2048
  | 1 => 226051366
  | 2 => 2048
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 11 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 11 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 11 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 11 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 11 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 11 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow11

end

section

/-! ONE selected row12 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow12
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4096
  | 1 => 89055852
  | 2 => 4096
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 12 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 12 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 12 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 12 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 12 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 12 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow12

end

section

/-! ONE selected row13 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow13
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 8192
  | 1 => 96681907
  | 2 => 8192
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 13 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 13 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 13 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 13 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 13 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 13 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow13

end

section

/-! ONE selected row14 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow14
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 16384
  | 1 => 136041779
  | 2 => 16384
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 14 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 14 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 14 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 14 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 14 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 14 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow14

end

section

/-! ONE selected row15 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow15
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 32768
  | 1 => 74175814
  | 2 => 32768
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 15 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 15 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 15 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 15 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 15 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 15 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow15

end

section

/-! ONE selected row16 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow16
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 65536
  | 1 => 104758446
  | 2 => 65536
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 16 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 16 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 16 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 16 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 16 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 16 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow16

end

section

/-! ONE selected row17 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow17
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 131072
  | 1 => 39364308
  | 2 => 131072
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 17 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 17 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 17 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 17 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 17 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 17 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow17

end

section

/-! ONE selected row18 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow18
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 262144
  | 1 => 19238032
  | 2 => 262144
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 18 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 18 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 18 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 18 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 18 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 18 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow18

end

section

/-! ONE selected row19 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow19
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 524288
  | 1 => 32285467
  | 2 => 524288
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 19 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 19 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 19 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 19 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 19 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 19 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow19

end

section

/-! ONE selected row20 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow20
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1048576
  | 1 => 257706541
  | 2 => 1048576
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 20 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 20 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 20 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 20 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 20 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 20 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow20

end

section

/-! ONE selected row21 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow21
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 2097152
  | 1 => 90502945
  | 2 => 2097152
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 21 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 21 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 21 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 21 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 21 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 21 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow21

end

section

/-! ONE selected row22 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow22
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4194304
  | 1 => 141396902
  | 2 => 4194304
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 22 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 22 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 22 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 22 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 22 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 22 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow22

end

section

/-! ONE selected row23 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow23
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 8388608
  | 1 => 141619908
  | 2 => 8388608
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 23 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 23 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 23 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 23 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 23 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 23 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow23

end

section

/-! ONE selected row24 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow24
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 16777216
  | 1 => 95393721
  | 2 => 16777216
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 24 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 24 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 24 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 24 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 24 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 24 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow24

end

section

/-! ONE selected row25 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow25
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 33554432
  | 1 => 255620944
  | 2 => 33554432
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 25 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 25 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 25 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 25 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 25 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 25 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow25

end

section

/-! ONE selected row26 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow26
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 67108864
  | 1 => 117615137
  | 2 => 67108864
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 26 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 26 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 26 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 26 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 26 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 26 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow26

end

section

/-! ONE selected row27 of the original A^2;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow27
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuFirstPackedSourceColumns (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 134217728
  | 1 => 133625304
  | 2 => 134217728
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 2) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 27 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 2) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows1 j z := by
  exact (packed_row_step 2 28 1 rows1 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 27 z = rowVector 2 z :=
  matrix_pow_row_eq 2 28 rows1 27 2 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 2 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 27 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2) 27 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 27 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuFirstSquareRow27

end
