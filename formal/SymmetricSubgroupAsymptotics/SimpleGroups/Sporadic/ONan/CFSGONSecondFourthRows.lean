import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.CFSGONSelectedSecondFourthRowPilot
section

/-! ONE selected bounded block of original ON B^4 rows,
18..33. All numerical commands are separate
per row. Checked source columns are reused. No full matrix identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows18Through33
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.ON
open CFSGONSelectedSecondFourthRowPilot (columnCode source_column_binding)

namespace Row18

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 68719476736
  | 1 => 18014398509481984
  | 2 => 1208925819614629174706176
  | 3 => 332306998946228968225951765070086144
  | 4 => 68719476736
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 18 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 18 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 18 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 18 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 18 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 18 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row18

namespace Row19

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 274877906944
  | 1 => 288230376151711744
  | 2 => 77371252455336267181195264
  | 3 => 67108864
  | 4 => 274877906944
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 19 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 19 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 19 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 19 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 19 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 19 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row19

namespace Row20

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1099511627776
  | 1 => 1152921504606846976
  | 2 => 1237940039285380274899124224
  | 3 => 5444517870735015415413993718908291383296
  | 4 => 1099511627776
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 20 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 20 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 20 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 20 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 20 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 20 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row20

namespace Row21

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4398046511104
  | 1 => 4096
  | 2 => 262144
  | 3 => 268435456
  | 4 => 4398046511104
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 21 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 21 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 21 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 21 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 21 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 21 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row21

namespace Row22

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 17592186044416
  | 1 => 73786976294838206464
  | 2 => 316912650057057350374175801344
  | 3 => 1073741824
  | 4 => 17592186044416
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 22 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 22 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 22 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 22 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 22 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 22 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row22

namespace Row23

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 70368744177664
  | 1 => 295147905179352825856
  | 2 => 5070602400912917605986812821504
  | 3 => 1427247692705959881058285969449495136382746624
  | 4 => 70368744177664
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 23 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 23 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 23 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 23 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 23 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 23 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row23

namespace Row24

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 281474976710656
  | 1 => 16384
  | 2 => 1048576
  | 3 => 4294967296
  | 4 => 281474976710656
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 24 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 24 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 24 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 24 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 24 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 24 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row24

namespace Row25

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1125899906842624
  | 1 => 4722366482869645213696
  | 2 => 324518553658426726783156020576256
  | 3 => 1461501637330902918203684832716283019655932542976
  | 4 => 1125899906842624
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 25 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 25 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 25 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 25 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 25 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 25 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row25

namespace Row26

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4503599627370496
  | 1 => 75557863725914323419136
  | 2 => 4194304
  | 3 => 17179869184
  | 4 => 4503599627370496
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 26 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 26 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 26 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 26 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 26 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 26 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row26

namespace Row27

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 18014398509481984
  | 1 => 1208925819614629174706176
  | 2 => 332306998946228968225951765070086144
  | 3 => 68719476736
  | 4 => 18014398509481984
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 27 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 27 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 27 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 27 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 27 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 27 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row27

namespace Row28

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 72057594037927936
  | 1 => 4835703278458516698824704
  | 2 => 5316911983139663491615228241121378304
  | 3 => 1532495540865888858358347027150309183618739122183602176
  | 4 => 72057594037927936
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 28 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 28 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 28 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 28 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 28 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 28 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row28

namespace Row29

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 288230376151711744
  | 1 => 77371252455336267181195264
  | 2 => 67108864
  | 3 => 274877906944
  | 4 => 288230376151711744
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 29 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 29 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 29 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 29 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 29 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 29 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row29

namespace Row30

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1152921504606846976
  | 1 => 1237940039285380274899124224
  | 2 => 5444517870735015415413993718908291383296
  | 3 => 1099511627776
  | 4 => 1152921504606846976
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 30 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 30 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 30 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 30 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 30 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 30 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row30

namespace Row31

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4611686018427387904
  | 1 => 4951760157141521099596496896
  | 2 => 87112285931760246646623899502532662132736
  | 3 => 401734511064747568885490523085290650630550748445698208825344
  | 4 => 4611686018427387904
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 31 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 31 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 31 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 31 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 31 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 31 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row31

namespace Row32

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 18446744073709551616
  | 1 => 19807040628566084398385987584
  | 2 => 1393796574908163946345982392040522594123776
  | 3 => 25711008708143844408671393477458601640355247900524685364822016
  | 4 => 18446744073709551616
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 32 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 32 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 32 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 32 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 32 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 32 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row32

namespace Row33

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 73786976294838206464
  | 1 => 316912650057057350374175801344
  | 2 => 1073741824
  | 3 => 17592186044416
  | 4 => 73786976294838206464
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 33 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 33 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 33 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 33 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 33 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 33 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row33

theorem block_identity (i : Fin 16) (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) ⟨i.val + 18, by omega⟩ z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) ⟨i.val + 18, by omega⟩ z := by
  fin_cases i
  · exact Row18.row_identity z
  · exact Row19.row_identity z
  · exact Row20.row_identity z
  · exact Row21.row_identity z
  · exact Row22.row_identity z
  · exact Row23.row_identity z
  · exact Row24.row_identity z
  · exact Row25.row_identity z
  · exact Row26.row_identity z
  · exact Row27.row_identity z
  · exact Row28.row_identity z
  · exact Row29.row_identity z
  · exact Row30.row_identity z
  · exact Row31.row_identity z
  · exact Row32.row_identity z
  · exact Row33.row_identity z

end SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows18Through33

end

section

/-! ONE selected bounded block of original ON B^4 rows,
34..49. All numerical commands are separate
per row. Checked source columns are reused. No full matrix identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows34Through49
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.ON
open CFSGONSelectedSecondFourthRowPilot (columnCode source_column_binding)

namespace Row34

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 295147905179352825856
  | 1 => 5070602400912917605986812821504
  | 2 => 1427247692705959881058285969449495136382746624
  | 3 => 70368744177664
  | 4 => 295147905179352825856
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 34 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 34 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 34 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 34 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 34 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 34 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row34

namespace Row35

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1180591620717411303424
  | 1 => 20282409603651670423947251286016
  | 2 => 22835963083295358096932575511191922182123945984
  | 3 => 26959946667150639794667015087019630673637144422540572481103610249216
  | 4 => 1180591620717411303424
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 35 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 35 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 35 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 35 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 35 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 35 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row35

namespace Row36

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4722366482869645213696
  | 1 => 324518553658426726783156020576256
  | 2 => 1461501637330902918203684832716283019655932542976
  | 3 => 1125899906842624
  | 4 => 4722366482869645213696
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 36 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 36 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 36 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 36 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 36 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 36 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row36

namespace Row37

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 18889465931478580854784
  | 1 => 1298074214633706907132624082305024
  | 2 => 23384026197294446691258957323460528314494920687616
  | 3 => 441711766194596082395824375185729628956870974218904739530401550323154944
  | 4 => 18889465931478580854784
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 37 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 37 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 37 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 37 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 37 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 37 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row37

namespace Row38

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 75557863725914323419136
  | 1 => 4194304
  | 2 => 17179869184
  | 3 => 4503599627370496
  | 4 => 75557863725914323419136
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 38 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 38 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 38 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 38 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 38 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 38 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row38

namespace Row39

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 302231454903657293676544
  | 1 => 20769187434139310514121985316880384
  | 2 => 1496577676626844588240573268701473812127674924007424
  | 3 => 21778071482940062266118884682947752886561
  | 4 => 302231454903657293676544
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 39 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 39 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 39 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 39 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 39 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 39 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row39

namespace Row40

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1208925819614629174706176
  | 1 => 332306998946228968225951765070086144
  | 2 => 68719476736
  | 3 => 18014398509481984
  | 4 => 1208925819614629174706176
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 40 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 40 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 40 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 40 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 40 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 40 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row40

namespace Row41

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4835703278458516698824704
  | 1 => 5316911983139663491615228241121378304
  | 2 => 1532495540865888858358347027150309183618739122183602176
  | 3 => 72057594037927936
  | 4 => 4835703278458516698824704
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 41 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 41 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 41 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 41 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 41 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 41 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row41

namespace Row42

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 19342813113834066795298816
  | 1 => 21267647932558653966460912964485513216
  | 2 => 24519928653854221733733552434404946937899825954937634816
  | 3 => 118571099379011784113736688648896417641748464297615937576404566024103044751294464
  | 4 => 19342813113834066795298816
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 42 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 42 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 42 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 42 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 42 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 42 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row42

namespace Row43

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 77371252455336267181195264
  | 1 => 67108864
  | 2 => 274877906944
  | 3 => 288230376151711744
  | 4 => 77371252455336267181195264
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 43 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 43 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 43 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 43 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 43 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 43 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row43

namespace Row44

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 309485009821345068724781056
  | 1 => 340282366920938463463374607431768211456
  | 2 => 1569275433846670190958947355801916604025588861116008628224
  | 3 => 121416805764108066932466369176469931665150427440758720078238275608681517825325531136
  | 4 => 309485009821345068724781056
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 44 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 44 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 44 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 44 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 44 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 44 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row44

namespace Row45

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1237940039285380274899124224
  | 1 => 5444517870735015415413993718908291383296
  | 2 => 1099511627776
  | 3 => 1152921504606846976
  | 4 => 1237940039285380274899124224
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 45 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 45 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 45 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 45 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 45 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 45 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row45

namespace Row46

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 4951760157141521099596496896
  | 1 => 87112285931760246646623899502532662132736
  | 2 => 401734511064747568885490523085290650630550748445698208825344
  | 3 => 4611686018427387904
  | 4 => 4951760157141521099596496896
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 46 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 46 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 46 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 46 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 46 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 46 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row46

namespace Row47

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 19807040628566084398385987584
  | 1 => 1393796574908163946345982392040522594123776
  | 2 => 25711008708143844408671393477458601640355247900524685364822016
  | 3 => 18446744073709551616
  | 4 => 19807040628566084398385987584
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 47 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 47 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 47 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 47 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 47 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 47 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row47

namespace Row48

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 79228162514264337593543950336
  | 1 => 5575186299632655785383929568162090376495104
  | 2 => 411376139330301510538742295639337626245683966408394965837152256
  | 3 => 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336
  | 4 => 79228162514264337593543950336
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 48 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 48 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 48 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 48 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 48 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 48 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row48

namespace Row49

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 316912650057057350374175801344
  | 1 => 1073741824
  | 2 => 17592186044416
  | 3 => 73786976294838206464
  | 4 => 316912650057057350374175801344
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 49 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 49 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 49 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 49 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 49 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 49 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row49

theorem block_identity (i : Fin 16) (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) ⟨i.val + 34, by omega⟩ z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) ⟨i.val + 34, by omega⟩ z := by
  fin_cases i
  · exact Row34.row_identity z
  · exact Row35.row_identity z
  · exact Row36.row_identity z
  · exact Row37.row_identity z
  · exact Row38.row_identity z
  · exact Row39.row_identity z
  · exact Row40.row_identity z
  · exact Row41.row_identity z
  · exact Row42.row_identity z
  · exact Row43.row_identity z
  · exact Row44.row_identity z
  · exact Row45.row_identity z
  · exact Row46.row_identity z
  · exact Row47.row_identity z
  · exact Row48.row_identity z
  · exact Row49.row_identity z

end SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows34Through49

end

section

/-! ONE selected bounded block of original ON B^4 rows,
50..65. All numerical commands are separate
per row. Checked source columns are reused. No full matrix identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows50Through65
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.ON
open CFSGONSelectedSecondFourthRowPilot (columnCode source_column_binding)

namespace Row50

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1267650600228229401496703205376
  | 1 => 89202980794122492566142873090593446023921664
  | 2 => 26328072917139296674479506920917608079723773850137277813577744384
  | 3 => 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064
  | 4 => 1267650600228229401496703205376
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 50 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 50 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 50 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 50 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 50 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 50 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row50

namespace Row51

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 5070602400912917605986812821504
  | 1 => 1427247692705959881058285969449495136382746624
  | 2 => 70368744177664
  | 3 => 295147905179352825856
  | 4 => 5070602400912917605986812821504
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 51 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 51 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 51 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 51 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 51 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 51 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row51

namespace Row52

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 20282409603651670423947251286016
  | 1 => 22835963083295358096932575511191922182123945984
  | 2 => 26959946667150639794667015087019630673637144422540572481103610249216
  | 3 => 1180591620717411303424
  | 4 => 20282409603651670423947251286016
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 52 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 52 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 52 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 52 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 52 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 52 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row52

namespace Row53

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 81129638414606681695789005144064
  | 1 => 91343852333181432387730302044767688728495783936
  | 2 => 431359146674410236714672241392314090778194310760649159697657763987456
  | 3 => 302034615187171979307516848529413206773907681608956289624774289218964008946371567499371119713
  | 4 => 81129638414606681695789005144064
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 53 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 53 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 53 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 53 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 53 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 53 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row53

namespace Row54

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 324518553658426726783156020576256
  | 1 => 1461501637330902918203684832716283019655932542976
  | 2 => 1125899906842624
  | 3 => 4722366482869645213696
  | 4 => 324518553658426726783156020576256
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 54 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 54 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 54 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 54 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 54 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 54 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row54

namespace Row55

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1298074214633706907132624082305024
  | 1 => 23384026197294446691258957323460528314494920687616
  | 2 => 441711766194596082395824375185729628956870974218904739530401550323154944
  | 3 => 18889465931478580854784
  | 4 => 1298074214633706907132624082305024
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 55 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 55 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 55 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 55 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 55 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 55 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row55

namespace Row56

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 5192296858534827628530496329220096
  | 1 => 93536104789177786765035829293842113257979682750464
  | 2 => 7067388259113537318333190002971674063309935587502475832486424805170479104
  | 3 => 85588121660331236070071918478622714271494057774694440292915090264113803040943528091576451414
  | 4 => 5192296858534827628530496329220096
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 56 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 56 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 56 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 56 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 56 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 56 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row56

namespace Row57

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 20769187434139310514121985316880384
  | 1 => 1496577676626844588240573268701473812127674924007424
  | 2 => 21778071482940062266118884682947752886561
  | 3 => 302231454903657293676544
  | 4 => 20769187434139310514121985316880384
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 57 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 57 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 57 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 57 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 57 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 57 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row57

namespace Row58

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 83076749736557242056487941267521536
  | 1 => 5986310706507378352962293074805895248510699696029696
  | 2 => 1809251394333065553493296640760748560207343510400633813116524750123642650624
  | 3 => 175873688537930819832410824069424234419760838823246374820484813584354935674625679620173736086
  | 4 => 83076749736557242056487941267521536
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 58 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 58 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 58 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 58 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 58 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 58 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row58

namespace Row59

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 332306998946228968225951765070086144
  | 1 => 68719476736
  | 2 => 18014398509481984
  | 3 => 1208925819614629174706176
  | 4 => 332306998946228968225951765070086144
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 59 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 59 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 59 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 59 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 59 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 59 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row59

namespace Row60

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1329227995784915872903807060280344576
  | 1 => 95780971304118053647396689196894323976171195136475136
  | 2 => 115792089237316195423570985008687907853269984665640564039457584007913129639936
  | 3 => 165318832824572755970516216376178964252878650717413631691079791170992942912224367858620736024
  | 4 => 1329227995784915872903807060280344576
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 60 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 60 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 60 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 60 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 60 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 60 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row60

namespace Row61

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 5316911983139663491615228241121378304
  | 1 => 1532495540865888858358347027150309183618739122183602176
  | 2 => 72057594037927936
  | 3 => 4835703278458516698824704
  | 4 => 5316911983139663491615228241121378304
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 61 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 61 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 61 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 61 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 61 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 61 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row61

namespace Row62

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 21267647932558653966460912964485513216
  | 1 => 24519928653854221733733552434404946937899825954937634816
  | 2 => 118571099379011784113736688648896417641748464297615937576404566024103044751294464
  | 3 => 19342813113834066795298816
  | 4 => 21267647932558653966460912964485513216
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 62 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 62 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 62 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 62 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 62 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 62 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row62

namespace Row63

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 85070591730234615865843651857942052864
  | 1 => 98079714615416886934934209737619787751599303819750539264
  | 2 => 1897137590064188545819787018382342682267975428761855001222473056385648716020711424
  | 3 => 37816712447323994196165055163884006033926359288295245638517253301357802893481991815510919770
  | 4 => 85070591730234615865843651857942052864
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 63 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 63 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 63 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 63 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 63 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 63 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row63

namespace Row64

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 340282366920938463463374607431768211456
  | 1 => 1569275433846670190958947355801916604025588861116008628224
  | 2 => 121416805764108066932466369176469931665150427440758720078238275608681517825325531136
  | 3 => 309485009821345068724781056
  | 4 => 340282366920938463463374607431768211456
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 64 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 64 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 64 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 64 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 64 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 64 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row64

namespace Row65

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1361129467683753853853498429727072845824
  | 1 => 6277101735386680763835789423207666416102355444464034512896
  | 2 => 1942668892225729070919461906823518906642406839052139521251812409738904285205208498176
  | 3 => 78681169935539002302568107317423734959450588172137539501951643508459419777547614939504870922
  | 4 => 1361129467683753853853498429727072845824
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 65 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 65 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 65 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 65 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 65 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 65 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row65

theorem block_identity (i : Fin 16) (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) ⟨i.val + 50, by omega⟩ z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) ⟨i.val + 50, by omega⟩ z := by
  fin_cases i
  · exact Row50.row_identity z
  · exact Row51.row_identity z
  · exact Row52.row_identity z
  · exact Row53.row_identity z
  · exact Row54.row_identity z
  · exact Row55.row_identity z
  · exact Row56.row_identity z
  · exact Row57.row_identity z
  · exact Row58.row_identity z
  · exact Row59.row_identity z
  · exact Row60.row_identity z
  · exact Row61.row_identity z
  · exact Row62.row_identity z
  · exact Row63.row_identity z
  · exact Row64.row_identity z
  · exact Row65.row_identity z

end SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows50Through65

end

section

/-! ONE selected bounded block of original ON B^4 rows,
66..81. All numerical commands are separate
per row. Checked source columns are reused. No full matrix identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows66Through81
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.ON
open CFSGONSelectedSecondFourthRowPilot (columnCode source_column_binding)

namespace Row66

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 5444517870735015415413993718908291383296
  | 1 => 1099511627776
  | 2 => 1152921504606846976
  | 3 => 1237940039285380274899124224
  | 4 => 5444517870735015415413993718908291383296
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 66 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 66 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 66 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 66 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 66 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 66 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row66

namespace Row67

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 21778071482940061661655974875633165533184
  | 1 => 20769187434441541969025642610556930
  | 2 => 1496577676626844609009760702840784326249660240887840
  | 3 => 1496577676648622659723513330967592696810622676893729
  | 4 => 21778071482940061661655974875633165533184
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 67 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 67 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 67 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 67 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 67 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 67 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row67

namespace Row68

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 87112285931760246646623899502532662132736
  | 1 => 401734511064747568885490523085290650630550748445698208825344
  | 2 => 4611686018427387904
  | 3 => 4951760157141521099596496896
  | 4 => 87112285931760246646623899502532662132736
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 68 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 68 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 68 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 68 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 68 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 68 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row68

namespace Row69

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 348449143727040986586495598010130648530944
  | 1 => 1606938044258990275541962092341162602522202993782792835301376
  | 2 => 124330809102446660538845562036705210025114037699336929360115994223289874253133343883264
  | 3 => 306908903117234804522845182737761393687925193707447291303264159720268140391961838938205999681
  | 4 => 348449143727040986586495598010130648530944
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 69 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 69 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 69 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 69 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 69 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 69 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row69

namespace Row70

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1393796574908163946345982392040522594123776
  | 1 => 25711008708143844408671393477458601640355247900524685364822016
  | 2 => 18446744073709551616
  | 3 => 19807040628566084398385987584
  | 4 => 1393796574908163946345982392040522594123776
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 70 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 70 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 70 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 70 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 70 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 70 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row70

namespace Row71

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 5575186299632655785383929568162090376495104
  | 1 => 411376139330301510538742295639337626245683966408394965837152256
  | 2 => 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336
  | 3 => 79228162514264337593543950336
  | 4 => 5575186299632655785383929568162090376495104
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 71 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 71 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 71 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 71 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 71 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 71 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row71

namespace Row72

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 22300745198530623141535718272648361505980416
  | 1 => 1645504557321206042154969182557350504982735865633579863348609024
  | 2 => 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376
  | 3 => 52219602553956693048657739409464055110224767032292044177702573307809020812132605521824933269
  | 4 => 22300745198530623141535718272648361505980416
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 72 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 72 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 72 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 72 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 72 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 72 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row72

namespace Row73

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 89202980794122492566142873090593446023921664
  | 1 => 26328072917139296674479506920917608079723773850137277813577744384
  | 2 => 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064
  | 3 => 1267650600228229401496703205376
  | 4 => 89202980794122492566142873090593446023921664
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 73 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 73 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 73 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 73 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 73 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 73 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row73

namespace Row74

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 356811923176489970264571492362373784095686656
  | 1 => 105312291668557186697918027683670432318895095400549111254310977536
  | 2 => 171185127830983319819544812015279218498100092414026890062972921977646687909162480858771827082
  | 3 => 171176933385803896137396030368844549965320815501474677708605221875855804535207299420094204433
  | 4 => 356811923176489970264571492362373784095686656
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 74 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 74 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 74 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 74 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 74 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 74 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row74

namespace Row75

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1427247692705959881058285969449495136382746624
  | 1 => 70368744177664
  | 2 => 295147905179352825856
  | 3 => 5070602400912917605986812821504
  | 4 => 1427247692705959881058285969449495136382746624
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 75 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 75 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 75 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 75 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 75 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 75 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row75

namespace Row76

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 5708990770823839524233143877797980545530986496
  | 1 => 1684996666696914987166688442938726917102321526408785780068975640576
  | 2 => 4726851485832529630037150653417516720494771175268457416925567087007957510038423695214019669
  | 3 => 814930827180348548466311882140564404553719332531745156455847919466408732829745093418265096
  | 4 => 5708990770823839524233143877797980545530986496
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 76 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 76 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 76 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 76 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 76 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 76 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row76

namespace Row77

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 22835963083295358096932575511191922182123945984
  | 1 => 26959946667150639794667015087019630673637144422540572481103610249216
  | 2 => 1180591620717411303424
  | 3 => 20282409603651670423947251286016
  | 4 => 22835963083295358096932575511191922182123945984
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 77 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 77 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 77 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 77 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 77 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 77 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row77

namespace Row78

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 91343852333181432387730302044767688728495783936
  | 1 => 431359146674410236714672241392314090778194310760649159697657763987456
  | 2 => 302034615187171979307516848529413206773907681608956289624774289218964008946371567499371119713
  | 3 => 81129638414606681695789005144064
  | 4 => 91343852333181432387730302044767688728495783936
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 78 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 78 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 78 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 78 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 78 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 78 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row78

namespace Row79

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 365375409332725729550921208179070754913983135744
  | 1 => 1725436586697640946858688965569256363112777243042596638790631055949824
  | 2 => 10257338663609171986350209296027393618883688092286399023543390632766238900307227897240262656
  | 3 => 343005890589446866862435080600148411403808371808479378892871664301343786353832681622924728586
  | 4 => 365375409332725729550921208179070754913983135744
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 79 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 79 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 79 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 79 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 79 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 79 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row79

namespace Row80

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1461501637330902918203684832716283019655932542976
  | 1 => 1125899906842624
  | 2 => 4722366482869645213696
  | 3 => 324518553658426726783156020576256
  | 4 => 1461501637330902918203684832716283019655932542976
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 80 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 80 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 80 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 80 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 80 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 80 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row80

namespace Row81

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 5846006549323611672814739330865132078623730171904
  | 1 => 27606985387162255149739023449108101809804435888681546220650096895197184
  | 2 => 53676109065089758379483220309213674817820618405563925646882758839756744961425337178242853272
  | 3 => 204722942064865511537707941223589131385444353570412567328037864022408978237652518664557121574
  | 4 => 5846006549323611672814739330865132078623730171904
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 81 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 81 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 81 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 81 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 81 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 81 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row81

theorem block_identity (i : Fin 16) (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) ⟨i.val + 66, by omega⟩ z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) ⟨i.val + 66, by omega⟩ z := by
  fin_cases i
  · exact Row66.row_identity z
  · exact Row67.row_identity z
  · exact Row68.row_identity z
  · exact Row69.row_identity z
  · exact Row70.row_identity z
  · exact Row71.row_identity z
  · exact Row72.row_identity z
  · exact Row73.row_identity z
  · exact Row74.row_identity z
  · exact Row75.row_identity z
  · exact Row76.row_identity z
  · exact Row77.row_identity z
  · exact Row78.row_identity z
  · exact Row79.row_identity z
  · exact Row80.row_identity z
  · exact Row81.row_identity z

end SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows66Through81

end

section

/-! ONE selected bounded block of original ON B^4 rows,
82..97. All numerical commands are separate
per row. Checked source columns are reused. No full matrix identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows82Through97
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.ON
open CFSGONSelectedSecondFourthRowPilot (columnCode source_column_binding)

namespace Row82

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 23384026197294446691258957323460528314494920687616
  | 1 => 441711766194596082395824375185729628956870974218904739530401550323154944
  | 2 => 18889465931478580854784
  | 3 => 1298074214633706907132624082305024
  | 4 => 23384026197294446691258957323460528314494920687616
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 82 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 82 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 82 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 82 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 82 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 82 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row82

namespace Row83

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 93536104789177786765035829293842113257979682750464
  | 1 => 7067388259113537318333190002971674063309935587502475832486424805170479104
  | 2 => 85588121660331236070071918478622714271494057774694440292915090264113803040943528091576451414
  | 3 => 5192296858534827628530496329220096
  | 4 => 93536104789177786765035829293842113257979682750464
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 83 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 83 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 83 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 83 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 83 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 83 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row83

namespace Row84

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 374144419156711147060143317175368453031918731001856
  | 1 => 28269553036454149273332760011886696253239742350009903329945699220681916416
  | 2 => 33365083085653543705283783883493442278794766162320093118626006705375819938784537453370352150
  | 3 => 131588252009249116901338795210469841561030829541332858791544400999314088519182890748576441940
  | 4 => 374144419156711147060143317175368453031918731001856
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 84 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 84 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 84 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 84 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 84 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 84 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row84

namespace Row85

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1496577676626844588240573268701473812127674924007424
  | 1 => 21778071482940062266118884682947752886561
  | 2 => 302231454903657293676544
  | 3 => 20769187434139310514121985316880384
  | 4 => 1496577676626844588240573268701473812127674924007424
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 85 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 85 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 85 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 85 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 85 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 85 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row85

namespace Row86

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 5986310706507378352962293074805895248510699696029696
  | 1 => 1809251394333065553493296640760748560207343510400633813116524750123642650624
  | 2 => 175873688537930819832410824069424234419760838823246374820484813584354935674625679620173736086
  | 3 => 83076749736557242056487941267521536
  | 4 => 5986310706507378352962293074805895248510699696029696
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 86 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 86 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 86 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 86 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 86 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 86 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row86

namespace Row87

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 23945242826029513411849172299223580994042798784118784
  | 1 => 7237005577332262213973186563042994240829374041602535252466099000494570602496
  | 2 => 271721646289262542675847330098563656877659654459764073004120346616735260552281249470509748865
  | 3 => 278265580961883574263832754211357567537151998171934451253082223554979982874991301168240105801
  | 4 => 23945242826029513411849172299223580994042798784118784
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 87 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 87 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 87 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 87 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 87 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 87 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row87

namespace Row88

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 95780971304118053647396689196894323976171195136475136
  | 1 => 115792089237316195423570985008687907853269984665640564039457584007913129639936
  | 2 => 165318832824572755970516216376178964252878650717413631691079791170992942912224367858620736024
  | 3 => 1329227995784915872903807060280344576
  | 4 => 95780971304118053647396689196894323976171195136475136
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 88 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 88 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 88 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 88 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 88 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 88 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row88

namespace Row89

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 383123885216472214589586756787577295904684780545900544
  | 1 => 463168356949264781694283940034751631413079938662562256157830336031652518559744
  | 2 => 82647701035593609162238801105962443909765873698925975513485008173992659534511908018790619456
  | 3 => 135717563042151069754506104046991463725261140974055801317060398667051238207984806356957881636
  | 4 => 383123885216472214589586756787577295904684780545900544
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 89 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 89 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 89 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 89 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 89 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 89 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row89

namespace Row90

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1532495540865888858358347027150309183618739122183602176
  | 1 => 72057594037927936
  | 2 => 4835703278458516698824704
  | 3 => 5316911983139663491615228241121378304
  | 4 => 1532495540865888858358347027150309183618739122183602176
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 90 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 90 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 90 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 90 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 90 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 90 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row90

namespace Row91

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 6129982163463555433433388108601236734474956488734408704
  | 1 => 7410693711188236507108543040556026102609279018600996098525285376506440296955904
  | 2 => 296685897152064660983505294070076340525949718547132480114863030307544951054296324187950819716
  | 3 => 334142240118190069465860133663886702102149915165890124490828675458772429906794648739374343434
  | 4 => 6129982163463555433433388108601236734474956488734408704
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 91 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 91 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 91 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 91 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 91 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 91 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row91

namespace Row92

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 24519928653854221733733552434404946937899825954937634816
  | 1 => 118571099379011784113736688648896417641748464297615937576404566024103044751294464
  | 2 => 19342813113834066795298816
  | 3 => 21267647932558653966460912964485513216
  | 4 => 24519928653854221733733552434404946937899825954937634816
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 92 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 92 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 92 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 92 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 92 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 92 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row92

namespace Row93

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 98079714615416886934934209737619787751599303819750539264
  | 1 => 1897137590064188545819787018382342682267975428761855001222473056385648716020711424
  | 2 => 37816712447323994196165055163884006033926359288295245638517253301357802893481991815510919770
  | 3 => 85070591730234615865843651857942052864
  | 4 => 98079714615416886934934209737619787751599303819750539264
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 93 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 93 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 93 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 93 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 93 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 93 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row93

namespace Row94

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 392318858461667547739736838950479151006397215279002157056
  | 1 => 7588550360256754183279148073529370729071901715047420004889892225542594864082845696
  | 2 => 310300485816955569781450174162957062554225420529401075582687610746041576230987830151516538026
  | 3 => 216725581909521329972359585883731682685652373200734266666734890801276922019655132591160628744
  | 4 => 392318858461667547739736838950479151006397215279002157056
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 94 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 94 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 94 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 94 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 94 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 94 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row94

namespace Row95

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1569275433846670190958947355801916604025588861116008628224
  | 1 => 121416805764108066932466369176469931665150427440758720078238275608681517825325531136
  | 2 => 309485009821345068724781056
  | 3 => 340282366920938463463374607431768211456
  | 4 => 1569275433846670190958947355801916604025588861116008628224
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 95 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 95 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 95 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 95 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 95 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 95 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row95

namespace Row96

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 6277101735386680763835789423207666416102355444464034512896
  | 1 => 1942668892225729070919461906823518906642406839052139521251812409738904285205208498176
  | 2 => 78681169935539002302568107317423734959450588172137539501951643508459419777547614939504870922
  | 3 => 1361129467683753853853498429727072845824
  | 4 => 6277101735386680763835789423207666416102355444464034512896
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 96 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 96 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 96 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 96 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 96 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 96 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row96

namespace Row97

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 25108406941546723055343157692830665664409421777856138051584
  | 1 => 7770675568902916283677847627294075626569627356208558085007249638955617140820833992704
  | 2 => 18414964722301311043664671202286640149637932147505580169000408391405202764447655045477275305
  | 3 => 260777417744783814155561174764531032751347600152169049865553244434784603770603902134927398532
  | 4 => 25108406941546723055343157692830665664409421777856138051584
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 97 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 97 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 97 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 97 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 97 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 97 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row97

theorem block_identity (i : Fin 16) (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) ⟨i.val + 82, by omega⟩ z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) ⟨i.val + 82, by omega⟩ z := by
  fin_cases i
  · exact Row82.row_identity z
  · exact Row83.row_identity z
  · exact Row84.row_identity z
  · exact Row85.row_identity z
  · exact Row86.row_identity z
  · exact Row87.row_identity z
  · exact Row88.row_identity z
  · exact Row89.row_identity z
  · exact Row90.row_identity z
  · exact Row91.row_identity z
  · exact Row92.row_identity z
  · exact Row93.row_identity z
  · exact Row94.row_identity z
  · exact Row95.row_identity z
  · exact Row96.row_identity z
  · exact Row97.row_identity z

end SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows82Through97

end

section

/-! ONE selected bounded block of original ON B^4 rows,
98..113. All numerical commands are separate
per row. Checked source columns are reused. No full matrix identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows98Through113
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.ON
open CFSGONSelectedSecondFourthRowPilot (columnCode source_column_binding)

namespace Row98

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 100433627766186892221372630771322662657637687111424552206336
  | 1 => 31082702275611665134711390509176302506278509424834232340028998555822468563283335970816
  | 2 => 295450460647191811810889817619219943394467686453091662569530219677692255662475444878070940245
  | 3 => 53615967703916765418696244650999272271844686610188480874133811542973686632963018527717089321
  | 4 => 100433627766186892221372630771322662657637687111424552206336
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 98 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 98 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 98 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 98 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 98 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 98 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row98

namespace Row99

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 401734511064747568885490523085290650630550748445698208825344
  | 1 => 4611686018427387904
  | 2 => 4951760157141521099596496896
  | 3 => 87112285931760246646623899502532662132736
  | 4 => 401734511064747568885490523085290650630550748445698208825344
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 99 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 99 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 99 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 99 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 99 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 99 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row99

namespace Row100

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1606938044258990275541962092341162602522202993782792835301376
  | 1 => 124330809102446660538845562036705210025114037699336929360115994223289874253133343883264
  | 2 => 306908903117234804522845182737761393687925193707447291303264159720268140391961838938205999681
  | 3 => 348449143727040986586495598010130648530944
  | 4 => 1606938044258990275541962092341162602522202993782792835301376
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 100 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 100 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 100 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 100 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 100 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 100 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row100

namespace Row101

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 6427752177035961102167848369364650410088811975131171341205504
  | 1 => 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056
  | 2 => 184616880426823666441203123824063561306442847735156550712883307039219759027698092656747225177
  | 3 => 65872018993691918147906964995044250572921190636336808154355296351896074883577387596601762840
  | 4 => 6427752177035961102167848369364650410088811975131171341205504
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 101 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 101 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 101 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 101 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 101 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 101 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row101

namespace Row102

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 25711008708143844408671393477458601640355247900524685364822016
  | 1 => 18446744073709551616
  | 2 => 19807040628566084398385987584
  | 3 => 1393796574908163946345982392040522594123776
  | 4 => 25711008708143844408671393477458601640355247900524685364822016
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 102 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 102 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 102 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 102 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 102 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 102 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row102

namespace Row103

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 102844034832575377634685573909834406561420991602098741459288064
  | 1 => 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896
  | 2 => 179837229161890588290118324295903857615147369524460203800677455228109267421063331567500953625
  | 3 => 302520546117586184721644148237502985468061298593512955132495560108416420252310685172260688969
  | 4 => 102844034832575377634685573909834406561420991602098741459288064
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 103 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 103 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 103 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 103 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 103 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 103 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row103

namespace Row104

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 411376139330301510538742295639337626245683966408394965837152256
  | 1 => 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336
  | 2 => 79228162514264337593543950336
  | 3 => 5575186299632655785383929568162090376495104
  | 4 => 411376139330301510538742295639337626245683966408394965837152256
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 104 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 104 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 104 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 104 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 104 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 104 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row104

namespace Row105

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1645504557321206042154969182557350504982735865633579863348609024
  | 1 => 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376
  | 2 => 52219602553956693048657739409464055110224767032292044177702573307809020812132605521824933269
  | 3 => 22300745198530623141535718272648361505980416
  | 4 => 1645504557321206042154969182557350504982735865633579863348609024
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 105 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 105 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 105 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 105 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 105 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 105 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row105

namespace Row106

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 6582018229284824168619876730229402019930943462534319453394436096
  | 1 => 8148143905337944345073782753637512644205873574663745002544561797417525199053346824733589504
  | 2 => 131529267846921953664429623643644324718106198162543656096475598291196165510031112810503227926
  | 3 => 21055967027066828946819845875228461999163109057246102146288464547455647218121485878431326505
  | 4 => 6582018229284824168619876730229402019930943462534319453394436096
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 106 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 106 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 106 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 106 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 106 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 106 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row106

namespace Row107

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 26328072917139296674479506920917608079723773850137277813577744384
  | 1 => 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064
  | 2 => 1267650600228229401496703205376
  | 3 => 89202980794122492566142873090593446023921664
  | 4 => 26328072917139296674479506920917608079723773850137277813577744384
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 107 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 107 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 107 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 107 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 107 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 107 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row107

namespace Row108

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 105312291668557186697918027683670432318895095400549111254310977536
  | 1 => 171185127830983319819544812015279218498100092414026890062972921977646687909162480858771827082
  | 2 => 171176933385803896137396030368844549965320815501474677708605221875855804535207299420094204433
  | 3 => 356811923176489970264571492362373784095686656
  | 4 => 105312291668557186697918027683670432318895095400549111254310977536
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 108 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 108 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 108 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 108 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 108 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 108 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row108

namespace Row109

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 421249166674228746791672110734681729275580381602196445017243910144
  | 1 => 217010262539762680779520894862375162752932810424133532372136265746253172065704473809767519784
  | 2 => 337458014837954028217273235260059020961145287160553347639075091412452802600303635759918113365
  | 3 => 67910989687681337134230009003060686059563892049004761139588462059833740196123760327911630368
  | 4 => 421249166674228746791672110734681729275580381602196445017243910144
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 109 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 109 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 109 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 109 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 109 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 109 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row109

namespace Row110

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1684996666696914987166688442938726917102321526408785780068975640576
  | 1 => 4726851485832529630037150653417516720494771175268457416925567087007957510038423695214019669
  | 2 => 814930827180348548466311882140564404553719332531745156455847919466408732829745093418265096
  | 3 => 5708990770823839524233143877797980545530986496
  | 4 => 1684996666696914987166688442938726917102321526408785780068975640576
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 110 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 110 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 110 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 110 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 110 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 110 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row110

namespace Row111

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 6739986666787659948666753771754907668409286105635143120275902562304
  | 1 => 303711321952178852952265772649904732893218206059833540415645277645558277866214671380659676774
  | 2 => 84555934299653748644064056804923190828480873753819874824333886474551440245526862625255876128
  | 3 => 330196026331056600709837324218051785547706757438795660505350093409829686623980940374875120258
  | 4 => 6739986666787659948666753771754907668409286105635143120275902562304
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 111 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 111 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 111 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 111 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 111 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 111 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row111

namespace Row112

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 26959946667150639794667015087019630673637144422540572481103610249216
  | 1 => 1180591620717411303424
  | 2 => 20282409603651670423947251286016
  | 3 => 22835963083295358096932575511191922182123945984
  | 4 => 26959946667150639794667015087019630673637144422540572481103610249216
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 112 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 112 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 112 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 112 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 112 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 112 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row112

namespace Row113

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 107839786668602559178668060348078522694548577690162289924414440996864
  | 1 => 35935747834817741354074103793098675823927850962649094199561269155824999745644044507283865876
  | 2 => 304669306620530137645746014611849473051936989395805708479224742906521185969104837126243092560
  | 3 => 212058889071186118932714145819129638258673386650462879705517305854900863279612180581768118610
  | 4 => 107839786668602559178668060348078522694548577690162289924414440996864
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 113 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 113 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 113 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 113 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 113 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 113 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row113

theorem block_identity (i : Fin 16) (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) ⟨i.val + 98, by omega⟩ z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) ⟨i.val + 98, by omega⟩ z := by
  fin_cases i
  · exact Row98.row_identity z
  · exact Row99.row_identity z
  · exact Row100.row_identity z
  · exact Row101.row_identity z
  · exact Row102.row_identity z
  · exact Row103.row_identity z
  · exact Row104.row_identity z
  · exact Row105.row_identity z
  · exact Row106.row_identity z
  · exact Row107.row_identity z
  · exact Row108.row_identity z
  · exact Row109.row_identity z
  · exact Row110.row_identity z
  · exact Row111.row_identity z
  · exact Row112.row_identity z
  · exact Row113.row_identity z

end SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows98Through113

end

section

/-! ONE selected bounded block of original ON B^4 rows,
114..129. All numerical commands are separate
per row. Checked source columns are reused. No full matrix identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows114Through129
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.ON
open CFSGONSelectedSecondFourthRowPilot (columnCode source_column_binding)

namespace Row114

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 431359146674410236714672241392314090778194310760649159697657763987456
  | 1 => 302034615187171979307516848529413206773907681608956289624774289218964008946371567499371119713
  | 2 => 81129638414606681695789005144064
  | 3 => 91343852333181432387730302044767688728495783936
  | 4 => 431359146674410236714672241392314090778194310760649159697657763987456
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 114 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 114 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 114 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 114 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 114 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 114 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row114

namespace Row115

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1725436586697640946858688965569256363112777243042596638790631055949824
  | 1 => 10257338663609171986350209296027393618883688092286399023543390632766238900307227897240262656
  | 2 => 343005890589446866862435080600148411403808371808479378892871664301343786353832681622924728586
  | 3 => 365375409332725729550921208179070754913983135744
  | 4 => 1725436586697640946858688965569256363112777243042596638790631055949824
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 115 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 115 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 115 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 115 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 115 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 115 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row115

namespace Row116

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 6901746346790563787434755862277025452451108972170386555162524223799296
  | 1 => 133712830576339053761934984755487454584613029431641316963649785658885564448658313824650701409
  | 2 => 199791350288371592753943563224187405772316066034825479904344597786699621970625963268417802341
  | 3 => 329153435685005988931167332775181539532374201130372268422540631293693763332796070640171487366
  | 4 => 6901746346790563787434755862277025452451108972170386555162524223799296
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 116 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 116 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 116 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 116 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 116 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 116 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row116

namespace Row117

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 27606985387162255149739023449108101809804435888681546220650096895197184
  | 1 => 53676109065089758379483220309213674817820618405563925646882758839756744961425337178242853272
  | 2 => 204722942064865511537707941223589131385444353570412567328037864022408978237652518664557121574
  | 3 => 5846006549323611672814739330865132078623730171904
  | 4 => 27606985387162255149739023449108101809804435888681546220650096895197184
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 117 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 117 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 117 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 117 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 117 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 117 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row117

namespace Row118

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 110427941548649020598956093796432407239217743554726184882600387580788736
  | 1 => 53768848721993948794735368553904508723782297834471565292815952742637333633407711481828041990
  | 2 => 81691622977501969649600181704643108081106942753696925200233648765270328707075166242076797513
  | 3 => 206792973787124470278349045380873863668519515054039550589314537202824131780025119528747800934
  | 4 => 110427941548649020598956093796432407239217743554726184882600387580788736
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 118 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 118 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 118 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 118 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 118 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 118 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row118

namespace Row119

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 441711766194596082395824375185729628956870974218904739530401550323154944
  | 1 => 18889465931478580854784
  | 2 => 1298074214633706907132624082305024
  | 3 => 23384026197294446691258957323460528314494920687616
  | 4 => 441711766194596082395824375185729628956870974218904739530401550323154944
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 119 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 119 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 119 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 119 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 119 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 119 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row119

namespace Row120

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1766847064778384329583297500742918515827483896875618958121606201292619776
  | 1 => 180281858974730822272763224714096153032108234680847784303162972418641758667308450592551231764
  | 2 => 326594300503777996701622806794438303679304100152041230803788224437038205446951360035153121857
  | 3 => 19639077212183159350192673611990900183866647441860428254216833720810230863977633524063147040
  | 4 => 1766847064778384329583297500742918515827483896875618958121606201292619776
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 120 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 120 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 120 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 120 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 120 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 120 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row120

namespace Row121

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 7067388259113537318333190002971674063309935587502475832486424805170479104
  | 1 => 85588121660331236070071918478622714271494057774694440292915090264113803040943528091576451414
  | 2 => 5192296858534827628530496329220096
  | 3 => 93536104789177786765035829293842113257979682750464
  | 4 => 7067388259113537318333190002971674063309935587502475832486424805170479104
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 121 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 121 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 121 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 121 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 121 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 121 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row121

namespace Row122

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 28269553036454149273332760011886696253239742350009903329945699220681916416
  | 1 => 33365083085653543705283783883493442278794766162320093118626006705375819938784537453370352150
  | 2 => 131588252009249116901338795210469841561030829541332858791544400999314088519182890748576441940
  | 3 => 374144419156711147060143317175368453031918731001856
  | 4 => 28269553036454149273332760011886696253239742350009903329945699220681916416
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 122 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 122 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 122 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 122 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 122 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 122 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row122

namespace Row123

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 113078212145816597093331040047546785012958969400039613319782796882727665664
  | 1 => 173784787452120886155090449216128976024202505915821148830294063517747302735936089803043465753
  | 2 => 151016004560443399748173852524213471959347182761604848568046432549572644666757206201950576725
  | 3 => 277104849473771119881213855972722593419482686719616486891247699255749979735124292003785113897
  | 4 => 113078212145816597093331040047546785012958969400039613319782796882727665664
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 123 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 123 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 123 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 123 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 123 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 123 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row123

namespace Row124

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 452312848583266388373324160190187140051835877600158453279131187530910662656
  | 1 => 331336962433363436329744856879219414879832492415297145409217102960066189293077190402442854809
  | 2 => 139300257249295075582755003912782278305287473076972484928223189473717937353240377380003400198
  | 3 => 303656805061430346391402338815406043946894387059100051272296036105830337730338539692323276440
  | 4 => 452312848583266388373324160190187140051835877600158453279131187530910662656
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 124 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 124 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 124 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 124 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 124 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 124 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row124

namespace Row125

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1809251394333065553493296640760748560207343510400633813116524750123642650624
  | 1 => 175873688537930819832410824069424234419760838823246374820484813584354935674625679620173736086
  | 2 => 83076749736557242056487941267521536
  | 3 => 5986310706507378352962293074805895248510699696029696
  | 4 => 1809251394333065553493296640760748560207343510400633813116524750123642650624
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 125 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 125 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 125 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 125 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 125 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 125 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row125

namespace Row126

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 7237005577332262213973186563042994240829374041602535252466099000494570602496
  | 1 => 271721646289262542675847330098563656877659654459764073004120346616735260552281249470509748865
  | 2 => 278265580961883574263832754211357567537151998171934451253082223554979982874991301168240105801
  | 3 => 23945242826029513411849172299223580994042798784118784
  | 4 => 7237005577332262213973186563042994240829374041602535252466099000494570602496
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 126 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 126 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 126 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 126 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 126 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 126 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row126

namespace Row127

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 28948022309329048855892746252171976963317496166410141009864396001978282409984
  | 1 => 19354581955458070869380174730569418990345325355113180449365342128702857512573153941922538778
  | 2 => 84858563252525931304564729335510538621313595598859436384642431215256299716416984082124530214
  | 3 => 86903073669744749291678065235751465451648823298581198507731708519705447440019492433860581728
  | 4 => 28948022309329048855892746252171976963317496166410141009864396001978282409984
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 127 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 127 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 127 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 127 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 127 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 127 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row127

namespace Row128

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 115792089237316195423570985008687907853269984665640564039457584007913129639936
  | 1 => 165318832824572755970516216376178964252878650717413631691079791170992942912224367858620736024
  | 2 => 1329227995784915872903807060280344576
  | 3 => 95780971304118053647396689196894323976171195136475136
  | 4 => 115792089237316195423570985008687907853269984665640564039457584007913129639936
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 128 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 128 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 128 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 128 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 128 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 128 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row128

namespace Row129

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 463168356949264781694283940034751631413079938662562256157830336031652518559744
  | 1 => 82647701035593609162238801105962443909765873698925975513485008173992659534511908018790619456
  | 2 => 135717563042151069754506104046991463725261140974055801317060398667051238207984806356957881636
  | 3 => 383123885216472214589586756787577295904684780545900544
  | 4 => 463168356949264781694283940034751631413079938662562256157830336031652518559744
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 129 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 129 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 129 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 129 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 129 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 129 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row129

theorem block_identity (i : Fin 16) (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) ⟨i.val + 114, by omega⟩ z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) ⟨i.val + 114, by omega⟩ z := by
  fin_cases i
  · exact Row114.row_identity z
  · exact Row115.row_identity z
  · exact Row116.row_identity z
  · exact Row117.row_identity z
  · exact Row118.row_identity z
  · exact Row119.row_identity z
  · exact Row120.row_identity z
  · exact Row121.row_identity z
  · exact Row122.row_identity z
  · exact Row123.row_identity z
  · exact Row124.row_identity z
  · exact Row125.row_identity z
  · exact Row126.row_identity z
  · exact Row127.row_identity z
  · exact Row128.row_identity z
  · exact Row129.row_identity z

end SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows114Through129

end

section

/-! ONE selected bounded block of original ON B^4 rows,
130..145. All numerical commands are separate
per row. Checked source columns are reused. No full matrix identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows130Through145
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.ON
open CFSGONSelectedSecondFourthRowPilot (columnCode source_column_binding)

namespace Row130

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1852673427797059126777135760139006525652319754650249024631321344126610074238976
  | 1 => 302518928031509547053666949608000677286204540550256750526984833126075963488616975154928854122
  | 2 => 198313735417391062483722471037811506875766850560646818396960619871763921767905517181697628546
  | 3 => 295374899388272658477993391686194753566940124525786428496619662750704288544783375770812319320
  | 4 => 1852673427797059126777135760139006525652319754650249024631321344126610074238976
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 130 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 130 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 130 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 130 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 130 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 130 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row130

namespace Row131

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 7410693711188236507108543040556026102609279018600996098525285376506440296955904
  | 1 => 296685897152064660983505294070076340525949718547132480114863030307544951054296324187950819716
  | 2 => 334142240118190069465860133663886702102149915165890124490828675458772429906794648739374343434
  | 3 => 6129982163463555433433388108601236734474956488734408704
  | 4 => 7410693711188236507108543040556026102609279018600996098525285376506440296955904
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 131 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 131 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 131 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 131 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 131 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 131 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row131

namespace Row132

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 29642774844752946028434172162224104410437116074403984394101141506025761187823616
  | 1 => 150774488162024144969219464479584467671132438377566121842588100143711595883928566141922844930
  | 2 => 133211180617431918362801567238652766434016769473763043689365383233686221997109247818730738024
  | 3 => 302547916386000013464888061560594506647557683955114685021090687710709698958646889474674694168
  | 4 => 29642774844752946028434172162224104410437116074403984394101141506025761187823616
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 132 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 132 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 132 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 132 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 132 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 132 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row132

namespace Row133

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 118571099379011784113736688648896417641748464297615937576404566024103044751294464
  | 1 => 19342813113834066795298816
  | 2 => 21267647932558653966460912964485513216
  | 3 => 24519928653854221733733552434404946937899825954937634816
  | 4 => 118571099379011784113736688648896417641748464297615937576404566024103044751294464
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 133 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 133 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 133 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 133 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 133 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 133 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row133

namespace Row134

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 474284397516047136454946754595585670566993857190463750305618264096412179005177856
  | 1 => 330581513988659278581159103331367355324570114102139909407786180611182015462572616987709183578
  | 2 => 298239448006726669929745897960616555422016241164504644302440026966092334504578203859554559105
  | 3 => 198786097594230002165089497246212237638798921602215196811074372386064820597874253198760969256
  | 4 => 474284397516047136454946754595585670566993857190463750305618264096412179005177856
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 134 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 134 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 134 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 134 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 134 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 134 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row134

namespace Row135

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1897137590064188545819787018382342682267975428761855001222473056385648716020711424
  | 1 => 37816712447323994196165055163884006033926359288295245638517253301357802893481991815510919770
  | 2 => 85070591730234615865843651857942052864
  | 3 => 98079714615416886934934209737619787751599303819750539264
  | 4 => 1897137590064188545819787018382342682267975428761855001222473056385648716020711424
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 135 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 135 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 135 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 135 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 135 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 135 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row135

namespace Row136

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 7588550360256754183279148073529370729071901715047420004889892225542594864082845696
  | 1 => 310300485816955569781450174162957062554225420529401075582687610746041576230987830151516538026
  | 2 => 216725581909521329972359585883731682685652373200734266666734890801276922019655132591160628744
  | 3 => 392318858461667547739736838950479151006397215279002157056
  | 4 => 7588550360256754183279148073529370729071901715047420004889892225542594864082845696
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 136 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 136 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 136 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 136 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 136 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 136 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row136

namespace Row137

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 30354201441027016733116592294117482916287606860189680019559568902170379456331382784
  | 1 => 41504750963399465211178726122571770371658205569233421400716678579531566337188460179627852117
  | 2 => 204931550902430245709335163082429099144421519349374457722579751979652220882449056553777914912
  | 3 => 49225870393167775606447776559695334557816051759778141993093887636683869675818278092002060870
  | 4 => 30354201441027016733116592294117482916287606860189680019559568902170379456331382784
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 137 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 137 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 137 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 137 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 137 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 137 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row137

namespace Row138

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 121416805764108066932466369176469931665150427440758720078238275608681517825325531136
  | 1 => 309485009821345068724781056
  | 2 => 340282366920938463463374607431768211456
  | 3 => 1569275433846670190958947355801916604025588861116008628224
  | 4 => 121416805764108066932466369176469931665150427440758720078238275608681517825325531136
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 138 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 138 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 138 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 138 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 138 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 138 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row138

namespace Row139

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 485667223056432267729865476705879726660601709763034880312953102434726071301302124544
  | 1 => 143818749595628536527509436285055288399846593988461358325299947498848117732855159210244183365
  | 2 => 279275628814772039526057772073288179268672596045307032820546020912678272016622650130911794793
  | 3 => 329056970639910216867604312737340231607832730430722919795259291802949249482081698208585255528
  | 4 => 485667223056432267729865476705879726660601709763034880312953102434726071301302124544
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 139 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 139 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 139 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 139 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 139 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 139 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row139

namespace Row140

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1942668892225729070919461906823518906642406839052139521251812409738904285205208498176
  | 1 => 78681169935539002302568107317423734959450588172137539501951643508459419777547614939504870922
  | 2 => 1361129467683753853853498429727072845824
  | 3 => 6277101735386680763835789423207666416102355444464034512896
  | 4 => 1942668892225729070919461906823518906642406839052139521251812409738904285205208498176
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 140 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 140 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 140 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 140 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 140 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 140 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row140

namespace Row141

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 7770675568902916283677847627294075626569627356208558085007249638955617140820833992704
  | 1 => 18414964722301311043664671202286640149637932147505580169000408391405202764447655045477275305
  | 2 => 260777417744783814155561174764531032751347600152169049865553244434784603770603902134927398532
  | 3 => 25108406941546723055343157692830665664409421777856138051584
  | 4 => 7770675568902916283677847627294075626569627356208558085007249638955617140820833992704
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 141 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 141 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 141 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 141 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 141 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 141 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row141

namespace Row142

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 31082702275611665134711390509176302506278509424834232340028998555822468563283335970816
  | 1 => 295450460647191811810889817619219943394467686453091662569530219677692255662475444878070940245
  | 2 => 53615967703916765418696244650999272271844686610188480874133811542973686632963018527717089321
  | 3 => 100433627766186892221372630771322662657637687111424552206336
  | 4 => 31082702275611665134711390509176302506278509424834232340028998555822468563283335970816
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 142 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 142 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 142 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 142 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 142 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 142 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row142

namespace Row143

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 124330809102446660538845562036705210025114037699336929360115994223289874253133343883264
  | 1 => 306908903117234804522845182737761393687925193707447291303264159720268140391961838938205999681
  | 2 => 348449143727040986586495598010130648530944
  | 3 => 1606938044258990275541962092341162602522202993782792835301376
  | 4 => 124330809102446660538845562036705210025114037699336929360115994223289874253133343883264
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 143 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 143 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 143 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 143 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 143 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 143 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row143

namespace Row144

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056
  | 1 => 184616880426823666441203123824063561306442847735156550712883307039219759027698092656747225177
  | 2 => 65872018993691918147906964995044250572921190636336808154355296351896074883577387596601762840
  | 3 => 6427752177035961102167848369364650410088811975131171341205504
  | 4 => 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 144 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 144 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 144 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 144 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 144 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 144 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row144

namespace Row145

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132224
  | 1 => 36877576048528562025202646786636960423182179906911641490295086807813924927204051676648024452
  | 2 => 171623028471711913327879652748032105201321101788251134261313248687711218054676169752589918378
  | 3 => 346348032548336289083312270131422618790877905170485902444857295417548086541961730014253764904
  | 4 => 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132224
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 145 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 145 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 145 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 145 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 145 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 145 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row145

theorem block_identity (i : Fin 16) (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) ⟨i.val + 130, by omega⟩ z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) ⟨i.val + 130, by omega⟩ z := by
  fin_cases i
  · exact Row130.row_identity z
  · exact Row131.row_identity z
  · exact Row132.row_identity z
  · exact Row133.row_identity z
  · exact Row134.row_identity z
  · exact Row135.row_identity z
  · exact Row136.row_identity z
  · exact Row137.row_identity z
  · exact Row138.row_identity z
  · exact Row139.row_identity z
  · exact Row140.row_identity z
  · exact Row141.row_identity z
  · exact Row142.row_identity z
  · exact Row143.row_identity z
  · exact Row144.row_identity z
  · exact Row145.row_identity z

end SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows130Through145

end

section

/-! ONE selected bounded block of original ON B^4 rows,
146..153. All numerical commands are separate
per row. Checked source columns are reused. No full matrix identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows146Through153
open MatrixNaturalRowDotReflection MatrixNaturalRowPowerReflection
open CFSG.Models.MatrixGroups.ON
open CFSGONSelectedSecondFourthRowPilot (columnCode source_column_binding)

namespace Row146

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896
  | 1 => 179837229161890588290118324295903857615147369524460203800677455228109267421063331567500953625
  | 2 => 302520546117586184721644148237502985468061298593512955132495560108416420252310685172260688969
  | 3 => 102844034832575377634685573909834406561420991602098741459288064
  | 4 => 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 146 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 146 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 146 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 146 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 146 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 146 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row146

namespace Row147

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115584
  | 1 => 313998648322300212433761758131559520783270840107057178789777126794067241790404288119925385610
  | 2 => 83654803884539031840841135857286820464276746635267624425438619969747103414891344558786412933
  | 3 => 211855017412658177599318095706733885140103744968067536401274320813468317510194931629506994177
  | 4 => 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115584
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 147 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 147 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 147 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 147 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 147 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 147 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row147

namespace Row148

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336
  | 1 => 79228162514264337593543950336
  | 2 => 5575186299632655785383929568162090376495104
  | 3 => 411376139330301510538742295639337626245683966408394965837152256
  | 4 => 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 148 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 148 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 148 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 148 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 148 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 148 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row148

namespace Row149

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344
  | 1 => 54128700527712209531305509470022897418026882812731412828866990033402770979853189668476987797
  | 2 => 85627907008804952716438677352605686413977027152133924141837517240765961229267642960463937929
  | 3 => 165140319797470185214707837551716501233066651080426187903690122346084616899132468937600095520
  | 4 => 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 149 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 149 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 149 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 149 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 149 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 149 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row149

namespace Row150

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376
  | 1 => 52219602553956693048657739409464055110224767032292044177702573307809020812132605521824933269
  | 2 => 22300745198530623141535718272648361505980416
  | 3 => 1645504557321206042154969182557350504982735865633579863348609024
  | 4 => 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 150 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 150 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 150 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 150 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 150 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 150 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row150

namespace Row151

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 8148143905337944345073782753637512644205873574663745002544561797417525199053346824733589504
  | 1 => 131529267846921953664429623643644324718106198162543656096475598291196165510031112810503227926
  | 2 => 21055967027066828946819845875228461999163109057246102146288464547455647218121485878431326505
  | 3 => 6582018229284824168619876730229402019930943462534319453394436096
  | 4 => 8148143905337944345073782753637512644205873574663745002544561797417525199053346824733589504
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 151 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 151 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 151 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 151 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 151 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 151 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row151

namespace Row152

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016
  | 1 => 214939251112727925999123331732920650013297086614043637712310749319126847740284687729720316197
  | 2 => 17076662589475736892911881245855794497022519740364542328870502569007863759950792708453408842
  | 3 => 282306795216666804851067829645936657768083874368481417615860271956485296285750908372669334661
  | 4 => 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 152 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 152 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 152 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 152 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 152 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 152 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row152

namespace Row153

def stageCode (k : ℕ) : ℕ :=
  match k with
  | 0 => 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064
  | 1 => 1267650600228229401496703205376
  | 2 => 89202980794122492566142873090593446023921664
  | 3 => 26328072917139296674479506920917608079723773850137277813577744384
  | 4 => 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064
  | _ => 0

def rowVector (k : ℕ) (z : Fin 154) : ZMod 3 := packedDigit 2 (stageCode k) z.val

theorem packed_steps : ∀ (k : Fin 4) (z : Fin 154),
    packedDot 2 (stageCode k.val) (columnCode z.val) 154 % 3 =
      packedDigit 2 (stageCode (k.val+1)) z.val % 3 := by
  decide +kernel

theorem row_zero : ∀ z : Fin 154,
    rowVector 0 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 153 z := by
  decide +kernel

theorem row_step (k : ℕ) (hk : k < 4) (z : Fin 154) :
    rowVector (k+1) z = ∑ j : Fin 154,
      rowVector k j * CFSG.Models.MatrixData.matrix 3 154 rows2 j z := by
  exact (packed_row_step 3 154 2 rows2 (stageCode k) (stageCode (k+1)) columnCode
    source_column_binding (packed_steps ⟨k,hk⟩) z).symm

theorem fourth_power_row (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 153 z = rowVector 4 z :=
  matrix_pow_row_eq 3 154 rows2 153 4 rowVector row_zero row_step z

theorem selected_row_return : ∀ z : Fin 154,
    rowVector 4 z = (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 153 z := by
  decide +kernel

theorem row_identity (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) 153 z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) 153 z :=
  (fourth_power_row z).trans (selected_row_return z)

end Row153

theorem block_identity (i : Fin 8) (z : Fin 154) :
    (CFSG.Models.MatrixData.matrix 3 154 rows2 ^ 4) ⟨i.val + 146, by omega⟩ z =
      (1 : Matrix (Fin 154) (Fin 154) (ZMod 3)) ⟨i.val + 146, by omega⟩ z := by
  fin_cases i
  · exact Row146.row_identity z
  · exact Row147.row_identity z
  · exact Row148.row_identity z
  · exact Row149.row_identity z
  · exact Row150.row_identity z
  · exact Row151.row_identity z
  · exact Row152.row_identity z
  · exact Row153.row_identity z

end SymmetricSubgroupAsymptotics.CFSGONSecondFourthRows146Through153

end
