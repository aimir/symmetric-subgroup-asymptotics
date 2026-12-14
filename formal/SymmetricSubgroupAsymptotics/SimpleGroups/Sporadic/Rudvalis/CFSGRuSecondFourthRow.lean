import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.CFSGRuSelectedSecondFourthRowPilot
section

/-! ONE selected row1 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow1
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 2
  | 1 => 14019938
  | 2 => 58424764
  | 3 => 255246891
  | 4 => 2
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 1 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 1 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 1 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 1 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 1 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 1 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow1

end

section

/-! ONE selected row2 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow2
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4
  | 1 => 53554120
  | 2 => 222965912
  | 3 => 173219408
  | 4 => 4
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 2 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 2 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 2 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 2 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 2 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 2 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow2

end

section

/-! ONE selected row3 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow3
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 8
  | 1 => 114259112
  | 2 => 224692667
  | 3 => 256922849
  | 4 => 8
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 3 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 3 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 3 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 3 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 3 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 3 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow3

end

section

/-! ONE selected row4 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow4
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 16
  | 1 => 77497393
  | 2 => 62035304
  | 3 => 85848477
  | 4 => 16
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 4 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 4 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 4 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 4 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 4 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 4 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow4

end

section

/-! ONE selected row5 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow5
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 32
  | 1 => 149367072
  | 2 => 125204513
  | 3 => 150973691
  | 4 => 32
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 5 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 5 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 5 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 5 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 5 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 5 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow5

end

section

/-! ONE selected row6 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow6
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 64
  | 1 => 73482723
  | 2 => 79850281
  | 3 => 226804112
  | 4 => 64
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 6 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 6 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 6 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 6 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 6 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 6 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow6

end

section

/-! ONE selected row7 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow7
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 128
  | 1 => 162087201
  | 2 => 183067379
  | 3 => 142486936
  | 4 => 128
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 7 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 7 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 7 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 7 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 7 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 7 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow7

end

section

/-! ONE selected row8 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow8
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 256
  | 1 => 204750753
  | 2 => 219631870
  | 3 => 250005871
  | 4 => 256
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 8 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 8 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 8 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 8 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 8 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 8 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow8

end

section

/-! ONE selected row9 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow9
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 512
  | 1 => 110529740
  | 2 => 209820685
  | 3 => 63987000
  | 4 => 512
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 9 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 9 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 9 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 9 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 9 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 9 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow9

end

section

/-! ONE selected row10 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow10
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1024
  | 1 => 23906216
  | 2 => 95778659
  | 3 => 167665617
  | 4 => 1024
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 10 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 10 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 10 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 10 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 10 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 10 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow10

end

section

/-! ONE selected row11 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow11
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 2048
  | 1 => 252804807
  | 2 => 107593055
  | 3 => 86521992
  | 4 => 2048
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 11 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 11 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 11 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 11 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 11 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 11 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow11

end

section

/-! ONE selected row12 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow12
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4096
  | 1 => 125886263
  | 2 => 204260666
  | 3 => 168345337
  | 4 => 4096
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 12 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 12 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 12 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 12 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 12 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 12 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow12

end

section

/-! ONE selected row13 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow13
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 8192
  | 1 => 173098953
  | 2 => 236966925
  | 3 => 204294345
  | 4 => 8192
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 13 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 13 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 13 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 13 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 13 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 13 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow13

end

section

/-! ONE selected row14 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow14
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 16384
  | 1 => 218514713
  | 2 => 172302437
  | 3 => 179790488
  | 4 => 16384
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 14 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 14 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 14 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 14 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 14 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 14 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow14

end

section

/-! ONE selected row15 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow15
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 32768
  | 1 => 21597915
  | 2 => 188917984
  | 3 => 196022991
  | 4 => 32768
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 15 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 15 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 15 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 15 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 15 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 15 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow15

end

section

/-! ONE selected row16 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow16
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 65536
  | 1 => 36067822
  | 2 => 256252937
  | 3 => 192454711
  | 4 => 65536
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 16 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 16 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 16 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 16 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 16 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 16 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow16

end

section

/-! ONE selected row17 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow17
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 131072
  | 1 => 101593418
  | 2 => 255784210
  | 3 => 140431691
  | 4 => 131072
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 17 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 17 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 17 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 17 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 17 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 17 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow17

end

section

/-! ONE selected row18 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow18
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 262144
  | 1 => 207421632
  | 2 => 251438564
  | 3 => 79446260
  | 4 => 262144
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 18 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 18 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 18 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 18 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 18 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 18 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow18

end

section

/-! ONE selected row19 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow19
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 524288
  | 1 => 247294840
  | 2 => 107856890
  | 3 => 159128694
  | 4 => 524288
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 19 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 19 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 19 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 19 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 19 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 19 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow19

end

section

/-! ONE selected row20 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow20
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1048576
  | 1 => 14481185
  | 2 => 253313316
  | 3 => 241831912
  | 4 => 1048576
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 20 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 20 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 20 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 20 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 20 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 20 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow20

end

section

/-! ONE selected row21 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow21
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 2097152
  | 1 => 203951345
  | 2 => 145170982
  | 3 => 230411728
  | 4 => 2097152
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 21 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 21 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 21 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 21 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 21 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 21 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow21

end

section

/-! ONE selected row22 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow22
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4194304
  | 1 => 211468017
  | 2 => 17928307
  | 3 => 22248565
  | 4 => 4194304
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 22 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 22 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 22 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 22 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 22 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 22 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow22

end

section

/-! ONE selected row23 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow23
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 8388608
  | 1 => 155378214
  | 2 => 26739311
  | 3 => 95791796
  | 4 => 8388608
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 23 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 23 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 23 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 23 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 23 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 23 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow23

end

section

/-! ONE selected row24 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow24
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 16777216
  | 1 => 132582773
  | 2 => 218508262
  | 3 => 187271028
  | 4 => 16777216
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 24 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 24 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 24 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 24 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 24 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 24 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow24

end

section

/-! ONE selected row25 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow25
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 33554432
  | 1 => 10117594
  | 2 => 84045693
  | 3 => 219789696
  | 4 => 33554432
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 25 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 25 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 25 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 25 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 25 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 25 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow25

end

section

/-! ONE selected row26 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow26
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 67108864
  | 1 => 148156748
  | 2 => 252376029
  | 3 => 228875340
  | 4 => 67108864
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 26 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 26 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 26 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 26 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 26 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 26 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow26

end

section

/-! ONE selected row27 of the original B^4;
no other power row or generated-group conclusion is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow27
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.Ru
open CFSGRuSelectedSecondFourthRowPilot (columnCode source_column_binding)

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 134217728
  | 1 => 123760620
  | 2 => 205656499
  | 3 => 31145836
  | 4 => 134217728
  | _ => 0

def rowVector (k : ℕ) (z : Fin 28) : ZMod 2 := packedDigit 1 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 28),
    packedDot 1 (stageCode k.val) (columnCode z.val) 28 % 2 =
      packedDigit 1 (stageCode (k.val+1)) z.val % 2 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 28,
    rowVector 0 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 27 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 28) :
    rowVector (k+1) z = ∑ j : Fin 28,
      rowVector k j * CFSG.Models.MatrixData.matrix 2 28 rows2 j z := by
  exact (packed_row_step 2 28 1 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem row_power (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 27 z = rowVector 4 z :=
  matrix_pow_row_eq 2 28 rows2 27 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 28,
    rowVector 4 z = (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 27 z := by
  decide +kernel

theorem row_identity (z : Fin 28) :
    (CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4) 27 z =
      (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) 27 z :=
  (row_power z).trans (selected_row_return z)

end SymmetricSubgroupAsymptotics.CFSGRuSecondFourthRow27

end
