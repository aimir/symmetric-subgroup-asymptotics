module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzPackedRowZeroPilot
section

@[expose] public section

/-! Exactly rows0 through7.
Generated from one hash-guarded first Suz matrix and its first column only.
Literal data require the closed kernel bindings and scalar checks below.
No resource limit is raised. The checked row-zero pilot supplies the shared
column and row-zero theorem; its source bytes are guarded by the producer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedRows00To07
open MatrixNaturalRowDotReflection
open CFSGSuzPackedRowZeroPilot

theorem actual_row_00_dot :
    (a *ᵥ (fun j => a j 0)) (0 : Fin 64) = 1 :=
  CFSGSuzPackedRowZeroPilot.actual_row_zero_dot

def row01Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 2
  | 11 => 0
  | 12 => 2
  | 13 => 2
  | 14 => 0
  | 15 => 1
  | 16 => 0
  | 17 => 0
  | 18 => 2
  | 19 => 2
  | 20 => 0
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 0
  | 26 => 2
  | 27 => 1
  | 28 => 2
  | 29 => 0
  | 30 => 2
  | 31 => 0
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 0
  | 36 => 2
  | 37 => 1
  | 38 => 2
  | 39 => 0
  | 40 => 2
  | 41 => 0
  | 42 => 1
  | 43 => 2
  | 44 => 2
  | 45 => 1
  | 46 => 0
  | 47 => 1
  | 48 => 2
  | 49 => 0
  | 50 => 2
  | 51 => 0
  | 52 => 2
  | 53 => 2
  | 54 => 0
  | 55 => 1
  | 56 => 1
  | 57 => 2
  | 58 => 1
  | 59 => 1
  | 60 => 2
  | 61 => 0
  | 62 => 1
  | 63 => 1
  | _ => 0

def row01Code : ℕ := 109460313688681530642593467373530915841

theorem raw_row_01_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 1 j.val = row01Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_01_binding : ∀ j : Fin 64,
    packedDigit 2 row01Code j.val = row01Digit j.val := by
  decide +kernel

theorem scalar_01_check : packedDot 2 row01Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_01_dot :
    (a *ᵥ (fun j => a j 0)) (1 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (1 : Fin 64) (0 : Fin 64) row01Code columnCode 0
  · intro j
    exact (raw_row_01_binding j).trans (packed_row_01_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_01_check

def row02Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 1
  | 10 => 0
  | 11 => 0
  | 12 => 2
  | 13 => 2
  | 14 => 0
  | 15 => 2
  | 16 => 2
  | 17 => 0
  | 18 => 2
  | 19 => 2
  | 20 => 0
  | 21 => 1
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 1
  | 26 => 0
  | 27 => 1
  | 28 => 2
  | 29 => 1
  | 30 => 0
  | 31 => 2
  | 32 => 0
  | 33 => 2
  | 34 => 0
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 2
  | 39 => 1
  | 40 => 0
  | 41 => 1
  | 42 => 0
  | 43 => 2
  | 44 => 0
  | 45 => 2
  | 46 => 0
  | 47 => 0
  | 48 => 1
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 1
  | 53 => 1
  | 54 => 2
  | 55 => 1
  | 56 => 1
  | 57 => 0
  | 58 => 2
  | 59 => 2
  | 60 => 0
  | 61 => 0
  | 62 => 1
  | 63 => 1
  | _ => 0

def row02Code : ℕ := 107176261372582747393498944450498674978

theorem raw_row_02_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 2 j.val = row02Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_02_binding : ∀ j : Fin 64,
    packedDigit 2 row02Code j.val = row02Digit j.val := by
  decide +kernel

theorem scalar_02_check : packedDot 2 row02Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_02_dot :
    (a *ᵥ (fun j => a j 0)) (2 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (2 : Fin 64) (0 : Fin 64) row02Code columnCode 0
  · intro j
    exact (raw_row_02_binding j).trans (packed_row_02_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_02_check

def row03Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 1
  | 11 => 0
  | 12 => 0
  | 13 => 1
  | 14 => 1
  | 15 => 0
  | 16 => 2
  | 17 => 0
  | 18 => 0
  | 19 => 1
  | 20 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 0
  | 24 => 0
  | 25 => 2
  | 26 => 1
  | 27 => 1
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 1
  | 32 => 0
  | 33 => 0
  | 34 => 2
  | 35 => 1
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 1
  | 40 => 1
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 1
  | 45 => 2
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 2
  | 50 => 1
  | 51 => 0
  | 52 => 1
  | 53 => 0
  | 54 => 0
  | 55 => 2
  | 56 => 2
  | 57 => 0
  | 58 => 1
  | 59 => 2
  | 60 => 2
  | 61 => 2
  | 62 => 0
  | 63 => 0
  | _ => 0

def row03Code : ℕ := 14052973723631873697457771095608863237

theorem raw_row_03_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 3 j.val = row03Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_03_binding : ∀ j : Fin 64,
    packedDigit 2 row03Code j.val = row03Digit j.val := by
  decide +kernel

theorem scalar_03_check : packedDot 2 row03Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_03_dot :
    (a *ᵥ (fun j => a j 0)) (3 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (3 : Fin 64) (0 : Fin 64) row03Code columnCode 0
  · intro j
    exact (raw_row_03_binding j).trans (packed_row_03_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_03_check

def row04Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 0
  | 5 => 2
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 0
  | 10 => 2
  | 11 => 1
  | 12 => 0
  | 13 => 1
  | 14 => 0
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 1
  | 19 => 0
  | 20 => 0
  | 21 => 2
  | 22 => 2
  | 23 => 0
  | 24 => 2
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 1
  | 29 => 0
  | 30 => 2
  | 31 => 1
  | 32 => 1
  | 33 => 2
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 2
  | 39 => 0
  | 40 => 0
  | 41 => 1
  | 42 => 1
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 1
  | 48 => 1
  | 49 => 0
  | 50 => 0
  | 51 => 0
  | 52 => 2
  | 53 => 0
  | 54 => 0
  | 55 => 2
  | 56 => 0
  | 57 => 2
  | 58 => 0
  | 59 => 2
  | 60 => 1
  | 61 => 0
  | 62 => 0
  | 63 => 2
  | _ => 0

def row04Code : ℕ := 172179200654476029832166533818843551781

theorem raw_row_04_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 4 j.val = row04Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_04_binding : ∀ j : Fin 64,
    packedDigit 2 row04Code j.val = row04Digit j.val := by
  decide +kernel

theorem scalar_04_check : packedDot 2 row04Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_04_dot :
    (a *ᵥ (fun j => a j 0)) (4 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (4 : Fin 64) (0 : Fin 64) row04Code columnCode 0
  · intro j
    exact (raw_row_04_binding j).trans (packed_row_04_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_04_check

def row05Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 1
  | 11 => 0
  | 12 => 2
  | 13 => 1
  | 14 => 2
  | 15 => 0
  | 16 => 1
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 0
  | 21 => 2
  | 22 => 1
  | 23 => 0
  | 24 => 1
  | 25 => 2
  | 26 => 1
  | 27 => 0
  | 28 => 1
  | 29 => 0
  | 30 => 2
  | 31 => 1
  | 32 => 1
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 1
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 2
  | 41 => 1
  | 42 => 2
  | 43 => 1
  | 44 => 2
  | 45 => 1
  | 46 => 0
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 1
  | 51 => 2
  | 52 => 2
  | 53 => 1
  | 54 => 2
  | 55 => 2
  | 56 => 2
  | 57 => 0
  | 58 => 1
  | 59 => 2
  | 60 => 0
  | 61 => 2
  | 62 => 0
  | 63 => 0
  | _ => 0

def row05Code : ℕ := 11395278430350954787518086918155359761

theorem raw_row_05_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 5 j.val = row05Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_05_binding : ∀ j : Fin 64,
    packedDigit 2 row05Code j.val = row05Digit j.val := by
  decide +kernel

theorem scalar_05_check : packedDot 2 row05Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_05_dot :
    (a *ᵥ (fun j => a j 0)) (5 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (5 : Fin 64) (0 : Fin 64) row05Code columnCode 0
  · intro j
    exact (raw_row_05_binding j).trans (packed_row_05_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_05_check

def row06Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 1
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 0
  | 10 => 1
  | 11 => 1
  | 12 => 2
  | 13 => 0
  | 14 => 2
  | 15 => 2
  | 16 => 1
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 0
  | 22 => 1
  | 23 => 2
  | 24 => 2
  | 25 => 0
  | 26 => 1
  | 27 => 2
  | 28 => 1
  | 29 => 0
  | 30 => 0
  | 31 => 2
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 2
  | 38 => 1
  | 39 => 0
  | 40 => 1
  | 41 => 2
  | 42 => 2
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 2
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 0
  | 52 => 0
  | 53 => 1
  | 54 => 2
  | 55 => 2
  | 56 => 0
  | 57 => 0
  | 58 => 1
  | 59 => 0
  | 60 => 1
  | 61 => 0
  | 62 => 2
  | 63 => 1
  | _ => 0

def row06Code : ℕ := 129021520366080125607798616011679352196

theorem raw_row_06_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 6 j.val = row06Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_06_binding : ∀ j : Fin 64,
    packedDigit 2 row06Code j.val = row06Digit j.val := by
  decide +kernel

theorem scalar_06_check : packedDot 2 row06Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_06_dot :
    (a *ᵥ (fun j => a j 0)) (6 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (6 : Fin 64) (0 : Fin 64) row06Code columnCode 0
  · intro j
    exact (raw_row_06_binding j).trans (packed_row_06_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_06_check

def row07Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 0
  | 7 => 2
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 0
  | 16 => 1
  | 17 => 0
  | 18 => 2
  | 19 => 2
  | 20 => 0
  | 21 => 2
  | 22 => 1
  | 23 => 0
  | 24 => 2
  | 25 => 1
  | 26 => 1
  | 27 => 2
  | 28 => 1
  | 29 => 1
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 0
  | 34 => 0
  | 35 => 2
  | 36 => 1
  | 37 => 0
  | 38 => 0
  | 39 => 2
  | 40 => 0
  | 41 => 0
  | 42 => 2
  | 43 => 1
  | 44 => 2
  | 45 => 2
  | 46 => 0
  | 47 => 2
  | 48 => 2
  | 49 => 0
  | 50 => 1
  | 51 => 0
  | 52 => 2
  | 53 => 2
  | 54 => 1
  | 55 => 0
  | 56 => 1
  | 57 => 1
  | 58 => 2
  | 59 => 2
  | 60 => 2
  | 61 => 2
  | 62 => 1
  | 63 => 1
  | _ => 0

def row07Code : ℕ := 120487777413882895149552661626385107301

theorem raw_row_07_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 7 j.val = row07Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_07_binding : ∀ j : Fin 64,
    packedDigit 2 row07Code j.val = row07Digit j.val := by
  decide +kernel

theorem scalar_07_check : packedDot 2 row07Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_07_dot :
    (a *ᵥ (fun j => a j 0)) (7 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (7 : Fin 64) (0 : Fin 64) row07Code columnCode 0
  · intro j
    exact (raw_row_07_binding j).trans (packed_row_07_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_07_check

end SymmetricSubgroupAsymptotics.CFSGSuzPackedRows00To07

end
end

end

section

@[expose] public section

/-! Exactly rows8 through15.
Generated from one hash-guarded first Suz matrix and its first column only.
Literal data require the closed kernel bindings and scalar checks below.
No resource limit is raised. The checked row-zero pilot supplies the shared
column and row-zero theorem; its source bytes are guarded by the producer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedRows08To15
open MatrixNaturalRowDotReflection
open CFSGSuzPackedRowZeroPilot

def row08Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 1
  | 11 => 2
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 0
  | 16 => 2
  | 17 => 0
  | 18 => 1
  | 19 => 0
  | 20 => 2
  | 21 => 2
  | 22 => 0
  | 23 => 2
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 1
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 1
  | 32 => 0
  | 33 => 1
  | 34 => 0
  | 35 => 2
  | 36 => 1
  | 37 => 0
  | 38 => 2
  | 39 => 1
  | 40 => 2
  | 41 => 0
  | 42 => 1
  | 43 => 2
  | 44 => 0
  | 45 => 2
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 0
  | 50 => 2
  | 51 => 1
  | 52 => 2
  | 53 => 0
  | 54 => 0
  | 55 => 1
  | 56 => 2
  | 57 => 2
  | 58 => 1
  | 59 => 2
  | 60 => 1
  | 61 => 0
  | 62 => 2
  | 63 => 1
  | _ => 0

def row08Code : ℕ := 129736075554941489266497194452307216745

theorem raw_row_08_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 8 j.val = row08Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_08_binding : ∀ j : Fin 64,
    packedDigit 2 row08Code j.val = row08Digit j.val := by
  decide +kernel

theorem scalar_08_check : packedDot 2 row08Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_08_dot :
    (a *ᵥ (fun j => a j 0)) (8 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (8 : Fin 64) (0 : Fin 64) row08Code columnCode 0
  · intro j
    exact (raw_row_08_binding j).trans (packed_row_08_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_08_check

def row09Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 2
  | 6 => 0
  | 7 => 0
  | 8 => 2
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 2
  | 13 => 2
  | 14 => 1
  | 15 => 2
  | 16 => 1
  | 17 => 2
  | 18 => 1
  | 19 => 2
  | 20 => 1
  | 21 => 2
  | 22 => 2
  | 23 => 1
  | 24 => 2
  | 25 => 2
  | 26 => 1
  | 27 => 0
  | 28 => 2
  | 29 => 2
  | 30 => 1
  | 31 => 2
  | 32 => 1
  | 33 => 0
  | 34 => 0
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 2
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 2
  | 45 => 1
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 1
  | 51 => 1
  | 52 => 2
  | 53 => 0
  | 54 => 1
  | 55 => 0
  | 56 => 0
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 0
  | 61 => 0
  | 62 => 0
  | 63 => 1
  | _ => 0

def row09Code : ℕ := 85507116931633720968544044335052753442

theorem raw_row_09_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 9 j.val = row09Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_09_binding : ∀ j : Fin 64,
    packedDigit 2 row09Code j.val = row09Digit j.val := by
  decide +kernel

theorem scalar_09_check : packedDot 2 row09Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_09_dot :
    (a *ᵥ (fun j => a j 0)) (9 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (9 : Fin 64) (0 : Fin 64) row09Code columnCode 0
  · intro j
    exact (raw_row_09_binding j).trans (packed_row_09_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_09_check

def row10Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | 9 => 0
  | 10 => 1
  | 11 => 1
  | 12 => 2
  | 13 => 2
  | 14 => 1
  | 15 => 0
  | 16 => 1
  | 17 => 1
  | 18 => 2
  | 19 => 2
  | 20 => 1
  | 21 => 1
  | 22 => 0
  | 23 => 2
  | 24 => 2
  | 25 => 1
  | 26 => 0
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 1
  | 31 => 2
  | 32 => 1
  | 33 => 0
  | 34 => 1
  | 35 => 2
  | 36 => 1
  | 37 => 0
  | 38 => 2
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 2
  | 44 => 2
  | 45 => 0
  | 46 => 2
  | 47 => 0
  | 48 => 0
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 0
  | 55 => 1
  | 56 => 0
  | 57 => 2
  | 58 => 2
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 0
  | 63 => 2
  | _ => 0

def row10Code : ℕ := 177328836532026486826103373647525816336

theorem raw_row_10_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 10 j.val = row10Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_10_binding : ∀ j : Fin 64,
    packedDigit 2 row10Code j.val = row10Digit j.val := by
  decide +kernel

theorem scalar_10_check : packedDot 2 row10Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_10_dot :
    (a *ᵥ (fun j => a j 0)) (10 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (10 : Fin 64) (0 : Fin 64) row10Code columnCode 0
  · intro j
    exact (raw_row_10_binding j).trans (packed_row_10_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_10_check

def row11Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 0
  | 6 => 1
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 0
  | 13 => 2
  | 14 => 0
  | 15 => 1
  | 16 => 0
  | 17 => 0
  | 18 => 2
  | 19 => 1
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 0
  | 27 => 2
  | 28 => 0
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 0
  | 33 => 0
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 2
  | 43 => 0
  | 44 => 1
  | 45 => 0
  | 46 => 2
  | 47 => 1
  | 48 => 0
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 0
  | 53 => 1
  | 54 => 0
  | 55 => 2
  | 56 => 2
  | 57 => 2
  | 58 => 2
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 2
  | 63 => 0
  | _ => 0

def row11Code : ℕ := 49734509929504320121583033391257096857

theorem raw_row_11_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 11 j.val = row11Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_11_binding : ∀ j : Fin 64,
    packedDigit 2 row11Code j.val = row11Digit j.val := by
  decide +kernel

theorem scalar_11_check : packedDot 2 row11Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_11_dot :
    (a *ᵥ (fun j => a j 0)) (11 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (11 : Fin 64) (0 : Fin 64) row11Code columnCode 0
  · intro j
    exact (raw_row_11_binding j).trans (packed_row_11_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_11_check

def row12Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 2
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 1
  | 16 => 1
  | 17 => 2
  | 18 => 2
  | 19 => 1
  | 20 => 0
  | 21 => 0
  | 22 => 2
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 1
  | 27 => 2
  | 28 => 0
  | 29 => 0
  | 30 => 2
  | 31 => 2
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 2
  | 36 => 1
  | 37 => 0
  | 38 => 1
  | 39 => 2
  | 40 => 1
  | 41 => 1
  | 42 => 2
  | 43 => 1
  | 44 => 2
  | 45 => 0
  | 46 => 1
  | 47 => 1
  | 48 => 0
  | 49 => 1
  | 50 => 0
  | 51 => 2
  | 52 => 0
  | 53 => 1
  | 54 => 1
  | 55 => 2
  | 56 => 2
  | 57 => 1
  | 58 => 2
  | 59 => 1
  | 60 => 1
  | 61 => 0
  | 62 => 0
  | 63 => 1
  | _ => 0

def row12Code : ℕ := 86932446285829436303378915427910043716

theorem raw_row_12_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 12 j.val = row12Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_12_binding : ∀ j : Fin 64,
    packedDigit 2 row12Code j.val = row12Digit j.val := by
  decide +kernel

theorem scalar_12_check : packedDot 2 row12Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_12_dot :
    (a *ᵥ (fun j => a j 0)) (12 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (12 : Fin 64) (0 : Fin 64) row12Code columnCode 0
  · intro j
    exact (raw_row_12_binding j).trans (packed_row_12_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_12_check

def row13Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 0
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | 13 => 2
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 2
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 2
  | 34 => 2
  | 35 => 1
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 1
  | 42 => 2
  | 43 => 1
  | 44 => 2
  | 45 => 0
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 0
  | 51 => 0
  | 52 => 1
  | 53 => 2
  | 54 => 2
  | 55 => 1
  | 56 => 2
  | 57 => 2
  | 58 => 2
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 0
  | 63 => 2
  | _ => 0

def row13Code : ℕ := 177339836981046364127331832095973070489

theorem raw_row_13_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 13 j.val = row13Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_13_binding : ∀ j : Fin 64,
    packedDigit 2 row13Code j.val = row13Digit j.val := by
  decide +kernel

theorem scalar_13_check : packedDot 2 row13Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_13_dot :
    (a *ᵥ (fun j => a j 0)) (13 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (13 : Fin 64) (0 : Fin 64) row13Code columnCode 0
  · intro j
    exact (raw_row_13_binding j).trans (packed_row_13_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_13_check

def row14Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 0
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 0
  | 10 => 1
  | 11 => 0
  | 12 => 1
  | 13 => 1
  | 14 => 0
  | 15 => 0
  | 16 => 2
  | 17 => 0
  | 18 => 0
  | 19 => 2
  | 20 => 1
  | 21 => 2
  | 22 => 0
  | 23 => 1
  | 24 => 0
  | 25 => 2
  | 26 => 2
  | 27 => 1
  | 28 => 1
  | 29 => 2
  | 30 => 2
  | 31 => 0
  | 32 => 2
  | 33 => 2
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 1
  | 38 => 1
  | 39 => 2
  | 40 => 1
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 2
  | 45 => 2
  | 46 => 0
  | 47 => 2
  | 48 => 1
  | 49 => 2
  | 50 => 0
  | 51 => 2
  | 52 => 2
  | 53 => 0
  | 54 => 2
  | 55 => 2
  | 56 => 1
  | 57 => 2
  | 58 => 1
  | 59 => 1
  | 60 => 2
  | 61 => 0
  | 62 => 1
  | 63 => 0
  | _ => 0

def row14Code : ℕ := 24391514991862980774886526162270593601

theorem raw_row_14_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 14 j.val = row14Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_14_binding : ∀ j : Fin 64,
    packedDigit 2 row14Code j.val = row14Digit j.val := by
  decide +kernel

theorem scalar_14_check : packedDot 2 row14Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_14_dot :
    (a *ᵥ (fun j => a j 0)) (14 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (14 : Fin 64) (0 : Fin 64) row14Code columnCode 0
  · intro j
    exact (raw_row_14_binding j).trans (packed_row_14_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_14_check

def row15Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 1
  | 20 => 0
  | 21 => 2
  | 22 => 0
  | 23 => 2
  | 24 => 1
  | 25 => 2
  | 26 => 2
  | 27 => 0
  | 28 => 1
  | 29 => 0
  | 30 => 1
  | 31 => 2
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 2
  | 36 => 2
  | 37 => 0
  | 38 => 2
  | 39 => 1
  | 40 => 0
  | 41 => 2
  | 42 => 2
  | 43 => 0
  | 44 => 1
  | 45 => 0
  | 46 => 2
  | 47 => 2
  | 48 => 1
  | 49 => 0
  | 50 => 1
  | 51 => 0
  | 52 => 1
  | 53 => 0
  | 54 => 1
  | 55 => 2
  | 56 => 0
  | 57 => 0
  | 58 => 1
  | 59 => 1
  | 60 => 2
  | 61 => 1
  | 62 => 2
  | 63 => 0
  | _ => 0

def row15Code : ℕ := 50928989934656790392912064749035477673

theorem raw_row_15_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 15 j.val = row15Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_15_binding : ∀ j : Fin 64,
    packedDigit 2 row15Code j.val = row15Digit j.val := by
  decide +kernel

theorem scalar_15_check : packedDot 2 row15Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_15_dot :
    (a *ᵥ (fun j => a j 0)) (15 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (15 : Fin 64) (0 : Fin 64) row15Code columnCode 0
  · intro j
    exact (raw_row_15_binding j).trans (packed_row_15_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_15_check

end SymmetricSubgroupAsymptotics.CFSGSuzPackedRows08To15

end
end

end

section

@[expose] public section

/-! Exactly rows16 through23.
Generated from one hash-guarded first Suz matrix and its first column only.
Literal data require the closed kernel bindings and scalar checks below.
No resource limit is raised. The checked row-zero pilot supplies the shared
column and row-zero theorem; its source bytes are guarded by the producer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedRows16To23
open MatrixNaturalRowDotReflection
open CFSGSuzPackedRowZeroPilot

def row16Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 0
  | 6 => 2
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 2
  | 11 => 0
  | 12 => 2
  | 13 => 1
  | 14 => 1
  | 15 => 0
  | 16 => 2
  | 17 => 1
  | 18 => 2
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 1
  | 24 => 2
  | 25 => 0
  | 26 => 1
  | 27 => 1
  | 28 => 2
  | 29 => 1
  | 30 => 0
  | 31 => 2
  | 32 => 1
  | 33 => 1
  | 34 => 2
  | 35 => 0
  | 36 => 2
  | 37 => 1
  | 38 => 1
  | 39 => 2
  | 40 => 0
  | 41 => 2
  | 42 => 1
  | 43 => 2
  | 44 => 0
  | 45 => 2
  | 46 => 2
  | 47 => 1
  | 48 => 2
  | 49 => 1
  | 50 => 1
  | 51 => 2
  | 52 => 2
  | 53 => 1
  | 54 => 1
  | 55 => 0
  | 56 => 1
  | 57 => 1
  | 58 => 0
  | 59 => 2
  | 60 => 1
  | 61 => 2
  | 62 => 0
  | 63 => 2
  | _ => 0

def row16Code : ℕ := 182795269034325170931998230178779505152

theorem raw_row_16_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 16 j.val = row16Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_16_binding : ∀ j : Fin 64,
    packedDigit 2 row16Code j.val = row16Digit j.val := by
  decide +kernel

theorem scalar_16_check : packedDot 2 row16Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_16_dot :
    (a *ᵥ (fun j => a j 0)) (16 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (16 : Fin 64) (0 : Fin 64) row16Code columnCode 0
  · intro j
    exact (raw_row_16_binding j).trans (packed_row_16_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_16_check

def row17Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 1
  | 10 => 1
  | 11 => 0
  | 12 => 0
  | 13 => 2
  | 14 => 1
  | 15 => 2
  | 16 => 0
  | 17 => 0
  | 18 => 2
  | 19 => 2
  | 20 => 1
  | 21 => 2
  | 22 => 2
  | 23 => 0
  | 24 => 0
  | 25 => 1
  | 26 => 2
  | 27 => 0
  | 28 => 1
  | 29 => 0
  | 30 => 0
  | 31 => 2
  | 32 => 2
  | 33 => 0
  | 34 => 2
  | 35 => 0
  | 36 => 0
  | 37 => 1
  | 38 => 1
  | 39 => 0
  | 40 => 2
  | 41 => 0
  | 42 => 1
  | 43 => 0
  | 44 => 2
  | 45 => 1
  | 46 => 2
  | 47 => 2
  | 48 => 1
  | 49 => 1
  | 50 => 2
  | 51 => 2
  | 52 => 1
  | 53 => 1
  | 54 => 0
  | 55 => 1
  | 56 => 0
  | 57 => 2
  | 58 => 1
  | 59 => 0
  | 60 => 0
  | 61 => 1
  | 62 => 0
  | 63 => 0
  | _ => 0

def row17Code : ℕ := 5442939718050333552495824580377838596

theorem raw_row_17_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 17 j.val = row17Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_17_binding : ∀ j : Fin 64,
    packedDigit 2 row17Code j.val = row17Digit j.val := by
  decide +kernel

theorem scalar_17_check : packedDot 2 row17Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_17_dot :
    (a *ᵥ (fun j => a j 0)) (17 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (17 : Fin 64) (0 : Fin 64) row17Code columnCode 0
  · intro j
    exact (raw_row_17_binding j).trans (packed_row_17_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_17_check

def row18Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 2
  | 7 => 2
  | 8 => 0
  | 9 => 0
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 0
  | 14 => 0
  | 15 => 1
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 2
  | 24 => 1
  | 25 => 2
  | 26 => 0
  | 27 => 2
  | 28 => 1
  | 29 => 0
  | 30 => 1
  | 31 => 0
  | 32 => 2
  | 33 => 2
  | 34 => 1
  | 35 => 1
  | 36 => 2
  | 37 => 1
  | 38 => 0
  | 39 => 2
  | 40 => 1
  | 41 => 2
  | 42 => 1
  | 43 => 0
  | 44 => 1
  | 45 => 0
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 2
  | 50 => 0
  | 51 => 1
  | 52 => 0
  | 53 => 1
  | 54 => 2
  | 55 => 0
  | 56 => 1
  | 57 => 2
  | 58 => 2
  | 59 => 1
  | 60 => 2
  | 61 => 2
  | 62 => 1
  | 63 => 1
  | _ => 0

def row18Code : ℕ := 120176446751434043391944377530008510725

theorem raw_row_18_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 18 j.val = row18Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_18_binding : ∀ j : Fin 64,
    packedDigit 2 row18Code j.val = row18Digit j.val := by
  decide +kernel

theorem scalar_18_check : packedDot 2 row18Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_18_dot :
    (a *ᵥ (fun j => a j 0)) (18 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (18 : Fin 64) (0 : Fin 64) row18Code columnCode 0
  · intro j
    exact (raw_row_18_binding j).trans (packed_row_18_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_18_check

def row19Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 1
  | 8 => 0
  | 9 => 0
  | 10 => 2
  | 11 => 1
  | 12 => 2
  | 13 => 1
  | 14 => 2
  | 15 => 1
  | 16 => 2
  | 17 => 1
  | 18 => 2
  | 19 => 0
  | 20 => 2
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 2
  | 26 => 2
  | 27 => 1
  | 28 => 1
  | 29 => 2
  | 30 => 0
  | 31 => 1
  | 32 => 0
  | 33 => 0
  | 34 => 1
  | 35 => 0
  | 36 => 0
  | 37 => 2
  | 38 => 2
  | 39 => 0
  | 40 => 0
  | 41 => 1
  | 42 => 1
  | 43 => 0
  | 44 => 2
  | 45 => 0
  | 46 => 1
  | 47 => 1
  | 48 => 2
  | 49 => 0
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 2
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 2
  | 60 => 1
  | 61 => 0
  | 62 => 2
  | 63 => 1
  | _ => 0

def row19Code : ℕ := 129710552858962113880685977887832037728

theorem raw_row_19_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 19 j.val = row19Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_19_binding : ∀ j : Fin 64,
    packedDigit 2 row19Code j.val = row19Digit j.val := by
  decide +kernel

theorem scalar_19_check : packedDot 2 row19Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_19_dot :
    (a *ᵥ (fun j => a j 0)) (19 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (19 : Fin 64) (0 : Fin 64) row19Code columnCode 0
  · intro j
    exact (raw_row_19_binding j).trans (packed_row_19_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_19_check

def row20Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 0
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | 11 => 0
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 2
  | 18 => 0
  | 19 => 1
  | 20 => 0
  | 21 => 1
  | 22 => 0
  | 23 => 1
  | 24 => 2
  | 25 => 1
  | 26 => 2
  | 27 => 1
  | 28 => 0
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 0
  | 34 => 2
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 1
  | 39 => 0
  | 40 => 2
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 1
  | 45 => 2
  | 46 => 2
  | 47 => 0
  | 48 => 0
  | 49 => 2
  | 50 => 1
  | 51 => 2
  | 52 => 1
  | 53 => 0
  | 54 => 0
  | 55 => 1
  | 56 => 0
  | 57 => 1
  | 58 => 0
  | 59 => 1
  | 60 => 2
  | 61 => 1
  | 62 => 1
  | 63 => 2
  | _ => 0

def row20Code : ℕ := 199738605966114068192569866410672916866

theorem raw_row_20_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 20 j.val = row20Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_20_binding : ∀ j : Fin 64,
    packedDigit 2 row20Code j.val = row20Digit j.val := by
  decide +kernel

theorem scalar_20_check : packedDot 2 row20Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_20_dot :
    (a *ᵥ (fun j => a j 0)) (20 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (20 : Fin 64) (0 : Fin 64) row20Code columnCode 0
  · intro j
    exact (raw_row_20_binding j).trans (packed_row_20_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_20_check

def row21Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | 11 => 0
  | 12 => 0
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 0
  | 17 => 0
  | 18 => 2
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 2
  | 24 => 0
  | 25 => 1
  | 26 => 0
  | 27 => 2
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 2
  | 32 => 1
  | 33 => 0
  | 34 => 2
  | 35 => 2
  | 36 => 1
  | 37 => 2
  | 38 => 0
  | 39 => 0
  | 40 => 2
  | 41 => 0
  | 42 => 2
  | 43 => 0
  | 44 => 0
  | 45 => 2
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 1
  | 50 => 2
  | 51 => 0
  | 52 => 1
  | 53 => 0
  | 54 => 2
  | 55 => 1
  | 56 => 2
  | 57 => 2
  | 58 => 1
  | 59 => 1
  | 60 => 2
  | 61 => 2
  | 62 => 1
  | 63 => 1
  | _ => 0

def row21Code : ℕ := 120099796586372996810380123593128958289

theorem raw_row_21_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 21 j.val = row21Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_21_binding : ∀ j : Fin 64,
    packedDigit 2 row21Code j.val = row21Digit j.val := by
  decide +kernel

theorem scalar_21_check : packedDot 2 row21Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_21_dot :
    (a *ᵥ (fun j => a j 0)) (21 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (21 : Fin 64) (0 : Fin 64) row21Code columnCode 0
  · intro j
    exact (raw_row_21_binding j).trans (packed_row_21_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_21_check

def row22Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 0
  | 10 => 2
  | 11 => 2
  | 12 => 0
  | 13 => 2
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 1
  | 18 => 0
  | 19 => 2
  | 20 => 0
  | 21 => 1
  | 22 => 2
  | 23 => 2
  | 24 => 1
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 1
  | 32 => 1
  | 33 => 0
  | 34 => 1
  | 35 => 2
  | 36 => 2
  | 37 => 1
  | 38 => 0
  | 39 => 1
  | 40 => 1
  | 41 => 0
  | 42 => 0
  | 43 => 1
  | 44 => 1
  | 45 => 2
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 0
  | 50 => 1
  | 51 => 2
  | 52 => 1
  | 53 => 2
  | 54 => 1
  | 55 => 1
  | 56 => 2
  | 57 => 2
  | 58 => 0
  | 59 => 0
  | 60 => 2
  | 61 => 1
  | 62 => 2
  | 63 => 1
  | _ => 0

def row22Code : ℕ := 135634995084821172876916866345901032980

theorem raw_row_22_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 22 j.val = row22Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_22_binding : ∀ j : Fin 64,
    packedDigit 2 row22Code j.val = row22Digit j.val := by
  decide +kernel

theorem scalar_22_check : packedDot 2 row22Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_22_dot :
    (a *ᵥ (fun j => a j 0)) (22 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (22 : Fin 64) (0 : Fin 64) row22Code columnCode 0
  · intro j
    exact (raw_row_22_binding j).trans (packed_row_22_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_22_check

def row23Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | 9 => 2
  | 10 => 0
  | 11 => 1
  | 12 => 0
  | 13 => 0
  | 14 => 2
  | 15 => 2
  | 16 => 0
  | 17 => 1
  | 18 => 0
  | 19 => 2
  | 20 => 0
  | 21 => 0
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 1
  | 31 => 0
  | 32 => 0
  | 33 => 2
  | 34 => 0
  | 35 => 2
  | 36 => 2
  | 37 => 0
  | 38 => 1
  | 39 => 1
  | 40 => 0
  | 41 => 1
  | 42 => 2
  | 43 => 2
  | 44 => 0
  | 45 => 1
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 2
  | 50 => 1
  | 51 => 1
  | 52 => 2
  | 53 => 0
  | 54 => 0
  | 55 => 1
  | 56 => 0
  | 57 => 0
  | 58 => 1
  | 59 => 1
  | 60 => 2
  | 61 => 1
  | 62 => 0
  | 63 => 0
  | _ => 0

def row23Code : ℕ := 8392097335941017331647094860034971216

theorem raw_row_23_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 23 j.val = row23Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_23_binding : ∀ j : Fin 64,
    packedDigit 2 row23Code j.val = row23Digit j.val := by
  decide +kernel

theorem scalar_23_check : packedDot 2 row23Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_23_dot :
    (a *ᵥ (fun j => a j 0)) (23 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (23 : Fin 64) (0 : Fin 64) row23Code columnCode 0
  · intro j
    exact (raw_row_23_binding j).trans (packed_row_23_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_23_check

end SymmetricSubgroupAsymptotics.CFSGSuzPackedRows16To23

end
end

end

section

@[expose] public section

/-! Exactly rows24 through31.
Generated from one hash-guarded first Suz matrix and its first column only.
Literal data require the closed kernel bindings and scalar checks below.
No resource limit is raised. The checked row-zero pilot supplies the shared
column and row-zero theorem; its source bytes are guarded by the producer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedRows24To31
open MatrixNaturalRowDotReflection
open CFSGSuzPackedRowZeroPilot

def row24Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 0
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 1
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 2
  | 14 => 0
  | 15 => 1
  | 16 => 1
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 1
  | 21 => 0
  | 22 => 0
  | 23 => 1
  | 24 => 2
  | 25 => 0
  | 26 => 0
  | 27 => 2
  | 28 => 1
  | 29 => 2
  | 30 => 0
  | 31 => 1
  | 32 => 1
  | 33 => 0
  | 34 => 2
  | 35 => 1
  | 36 => 2
  | 37 => 1
  | 38 => 0
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 1
  | 43 => 1
  | 44 => 0
  | 45 => 2
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 1
  | 50 => 1
  | 51 => 2
  | 52 => 0
  | 53 => 1
  | 54 => 0
  | 55 => 0
  | 56 => 1
  | 57 => 2
  | 58 => 0
  | 59 => 2
  | 60 => 0
  | 61 => 2
  | 62 => 2
  | 63 => 1
  | _ => 0

def row24Code : ℕ := 138951149089242306878984097064630358570

theorem raw_row_24_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 24 j.val = row24Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_24_binding : ∀ j : Fin 64,
    packedDigit 2 row24Code j.val = row24Digit j.val := by
  decide +kernel

theorem scalar_24_check : packedDot 2 row24Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_24_dot :
    (a *ᵥ (fun j => a j 0)) (24 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (24 : Fin 64) (0 : Fin 64) row24Code columnCode 0
  · intro j
    exact (raw_row_24_binding j).trans (packed_row_24_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_24_check

def row25Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 0
  | 9 => 1
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 1
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 1
  | 19 => 1
  | 20 => 2
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 25 => 2
  | 26 => 0
  | 27 => 2
  | 28 => 0
  | 29 => 0
  | 30 => 1
  | 31 => 2
  | 32 => 0
  | 33 => 2
  | 34 => 2
  | 35 => 1
  | 36 => 1
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 1
  | 42 => 1
  | 43 => 2
  | 44 => 1
  | 45 => 2
  | 46 => 1
  | 47 => 0
  | 48 => 1
  | 49 => 0
  | 50 => 0
  | 51 => 1
  | 52 => 2
  | 53 => 2
  | 54 => 1
  | 55 => 2
  | 56 => 1
  | 57 => 0
  | 58 => 1
  | 59 => 2
  | 60 => 1
  | 61 => 2
  | 62 => 1
  | 63 => 1
  | _ => 0

def row25Code : ℕ := 119057303318170641397082676549160053252

theorem raw_row_25_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 25 j.val = row25Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_25_binding : ∀ j : Fin 64,
    packedDigit 2 row25Code j.val = row25Digit j.val := by
  decide +kernel

theorem scalar_25_check : packedDot 2 row25Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_25_dot :
    (a *ᵥ (fun j => a j 0)) (25 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (25 : Fin 64) (0 : Fin 64) row25Code columnCode 0
  · intro j
    exact (raw_row_25_binding j).trans (packed_row_25_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_25_check

def row26Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 2
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 0
  | 16 => 2
  | 17 => 1
  | 18 => 0
  | 19 => 0
  | 20 => 2
  | 21 => 2
  | 22 => 0
  | 23 => 2
  | 24 => 1
  | 25 => 2
  | 26 => 0
  | 27 => 2
  | 28 => 1
  | 29 => 2
  | 30 => 0
  | 31 => 1
  | 32 => 0
  | 33 => 0
  | 34 => 2
  | 35 => 1
  | 36 => 2
  | 37 => 2
  | 38 => 0
  | 39 => 0
  | 40 => 2
  | 41 => 1
  | 42 => 2
  | 43 => 0
  | 44 => 2
  | 45 => 0
  | 46 => 0
  | 47 => 2
  | 48 => 2
  | 49 => 0
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 0
  | 54 => 0
  | 55 => 1
  | 56 => 1
  | 57 => 0
  | 58 => 1
  | 59 => 0
  | 60 => 1
  | 61 => 2
  | 62 => 2
  | 63 => 1
  | _ => 0

def row26Code : ℕ := 139658560118286466503426823250830316705

theorem raw_row_26_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 26 j.val = row26Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_26_binding : ∀ j : Fin 64,
    packedDigit 2 row26Code j.val = row26Digit j.val := by
  decide +kernel

theorem scalar_26_check : packedDot 2 row26Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_26_dot :
    (a *ᵥ (fun j => a j 0)) (26 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (26 : Fin 64) (0 : Fin 64) row26Code columnCode 0
  · intro j
    exact (raw_row_26_binding j).trans (packed_row_26_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_26_check

def row27Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 2
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 0
  | 15 => 2
  | 16 => 1
  | 17 => 0
  | 18 => 2
  | 19 => 0
  | 20 => 2
  | 21 => 0
  | 22 => 2
  | 23 => 0
  | 24 => 1
  | 25 => 2
  | 26 => 1
  | 27 => 0
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 2
  | 32 => 1
  | 33 => 0
  | 34 => 0
  | 35 => 1
  | 36 => 0
  | 37 => 1
  | 38 => 2
  | 39 => 0
  | 40 => 2
  | 41 => 2
  | 42 => 1
  | 43 => 2
  | 44 => 0
  | 45 => 0
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 0
  | 51 => 2
  | 52 => 1
  | 53 => 1
  | 54 => 2
  | 55 => 1
  | 56 => 1
  | 57 => 2
  | 58 => 0
  | 59 => 0
  | 60 => 1
  | 61 => 2
  | 62 => 0
  | 63 => 2
  | _ => 0

def row27Code : ℕ := 182153025179921017829251722741765120342

theorem raw_row_27_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 27 j.val = row27Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_27_binding : ∀ j : Fin 64,
    packedDigit 2 row27Code j.val = row27Digit j.val := by
  decide +kernel

theorem scalar_27_check : packedDot 2 row27Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_27_dot :
    (a *ᵥ (fun j => a j 0)) (27 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (27 : Fin 64) (0 : Fin 64) row27Code columnCode 0
  · intro j
    exact (raw_row_27_binding j).trans (packed_row_27_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_27_check

def row28Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 2
  | 5 => 2
  | 6 => 1
  | 7 => 0
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | 13 => 0
  | 14 => 2
  | 15 => 0
  | 16 => 2
  | 17 => 1
  | 18 => 1
  | 19 => 0
  | 20 => 0
  | 21 => 2
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 1
  | 37 => 0
  | 38 => 0
  | 39 => 1
  | 40 => 0
  | 41 => 2
  | 42 => 1
  | 43 => 2
  | 44 => 0
  | 45 => 1
  | 46 => 0
  | 47 => 1
  | 48 => 0
  | 49 => 1
  | 50 => 2
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 2
  | 55 => 1
  | 56 => 2
  | 57 => 1
  | 58 => 2
  | 59 => 1
  | 60 => 2
  | 61 => 2
  | 62 => 1
  | 63 => 1
  | _ => 0

def row28Code : ℕ := 120162190367628245582959283601884715544

theorem raw_row_28_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 28 j.val = row28Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_28_binding : ∀ j : Fin 64,
    packedDigit 2 row28Code j.val = row28Digit j.val := by
  decide +kernel

theorem scalar_28_check : packedDot 2 row28Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_28_dot :
    (a *ᵥ (fun j => a j 0)) (28 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (28 : Fin 64) (0 : Fin 64) row28Code columnCode 0
  · intro j
    exact (raw_row_28_binding j).trans (packed_row_28_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_28_check

def row29Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 0
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 2
  | 24 => 2
  | 25 => 0
  | 26 => 1
  | 27 => 2
  | 28 => 0
  | 29 => 0
  | 30 => 2
  | 31 => 0
  | 32 => 2
  | 33 => 1
  | 34 => 2
  | 35 => 1
  | 36 => 2
  | 37 => 1
  | 38 => 1
  | 39 => 2
  | 40 => 2
  | 41 => 1
  | 42 => 1
  | 43 => 2
  | 44 => 0
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 0
  | 49 => 1
  | 50 => 0
  | 51 => 1
  | 52 => 1
  | 53 => 2
  | 54 => 0
  | 55 => 0
  | 56 => 2
  | 57 => 1
  | 58 => 0
  | 59 => 1
  | 60 => 0
  | 61 => 0
  | 62 => 0
  | 63 => 1
  | _ => 0

def row29Code : ℕ := 85434240465712327571672143786471494016

theorem raw_row_29_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 29 j.val = row29Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_29_binding : ∀ j : Fin 64,
    packedDigit 2 row29Code j.val = row29Digit j.val := by
  decide +kernel

theorem scalar_29_check : packedDot 2 row29Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_29_dot :
    (a *ᵥ (fun j => a j 0)) (29 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (29 : Fin 64) (0 : Fin 64) row29Code columnCode 0
  · intro j
    exact (raw_row_29_binding j).trans (packed_row_29_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_29_check

def row30Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 2
  | 7 => 1
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 1
  | 15 => 1
  | 16 => 0
  | 17 => 0
  | 18 => 2
  | 19 => 2
  | 20 => 0
  | 21 => 2
  | 22 => 1
  | 23 => 0
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 2
  | 29 => 2
  | 30 => 1
  | 31 => 2
  | 32 => 2
  | 33 => 1
  | 34 => 2
  | 35 => 1
  | 36 => 2
  | 37 => 1
  | 38 => 2
  | 39 => 0
  | 40 => 1
  | 41 => 2
  | 42 => 1
  | 43 => 0
  | 44 => 2
  | 45 => 0
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 2
  | 50 => 0
  | 51 => 0
  | 52 => 2
  | 53 => 1
  | 54 => 2
  | 55 => 2
  | 56 => 2
  | 57 => 2
  | 58 => 1
  | 59 => 1
  | 60 => 0
  | 61 => 2
  | 62 => 0
  | 63 => 0
  | _ => 0

def row30Code : ℕ := 11104498287148025097498779300212531562

theorem raw_row_30_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 30 j.val = row30Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_30_binding : ∀ j : Fin 64,
    packedDigit 2 row30Code j.val = row30Digit j.val := by
  decide +kernel

theorem scalar_30_check : packedDot 2 row30Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_30_dot :
    (a *ᵥ (fun j => a j 0)) (30 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (30 : Fin 64) (0 : Fin 64) row30Code columnCode 0
  · intro j
    exact (raw_row_30_binding j).trans (packed_row_30_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_30_check

def row31Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 2
  | 2 => 0
  | 3 => 2
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 2
  | 10 => 0
  | 11 => 0
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 1
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 2
  | 25 => 1
  | 26 => 0
  | 27 => 0
  | 28 => 2
  | 29 => 0
  | 30 => 2
  | 31 => 0
  | 32 => 2
  | 33 => 2
  | 34 => 0
  | 35 => 2
  | 36 => 1
  | 37 => 2
  | 38 => 1
  | 39 => 2
  | 40 => 0
  | 41 => 0
  | 42 => 1
  | 43 => 1
  | 44 => 0
  | 45 => 0
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 1
  | 50 => 1
  | 51 => 2
  | 52 => 2
  | 53 => 0
  | 54 => 1
  | 55 => 0
  | 56 => 1
  | 57 => 0
  | 58 => 2
  | 59 => 0
  | 60 => 1
  | 61 => 1
  | 62 => 0
  | 63 => 1
  | _ => 0

def row31Code : ℕ := 91888454522703128118981054971660211848

theorem raw_row_31_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 31 j.val = row31Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_31_binding : ∀ j : Fin 64,
    packedDigit 2 row31Code j.val = row31Digit j.val := by
  decide +kernel

theorem scalar_31_check : packedDot 2 row31Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_31_dot :
    (a *ᵥ (fun j => a j 0)) (31 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (31 : Fin 64) (0 : Fin 64) row31Code columnCode 0
  · intro j
    exact (raw_row_31_binding j).trans (packed_row_31_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_31_check

end SymmetricSubgroupAsymptotics.CFSGSuzPackedRows24To31

end
end

end

section

@[expose] public section

/-! Exactly rows32 through39.
Generated from one hash-guarded first Suz matrix and its first column only.
Literal data require the closed kernel bindings and scalar checks below.
No resource limit is raised. The checked row-zero pilot supplies the shared
column and row-zero theorem; its source bytes are guarded by the producer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedRows32To39
open MatrixNaturalRowDotReflection
open CFSGSuzPackedRowZeroPilot

def row32Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 0
  | 7 => 2
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 2
  | 12 => 0
  | 13 => 1
  | 14 => 0
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 1
  | 21 => 0
  | 22 => 1
  | 23 => 2
  | 24 => 0
  | 25 => 1
  | 26 => 2
  | 27 => 2
  | 28 => 0
  | 29 => 1
  | 30 => 1
  | 31 => 2
  | 32 => 2
  | 33 => 0
  | 34 => 1
  | 35 => 1
  | 36 => 2
  | 37 => 1
  | 38 => 1
  | 39 => 0
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 0
  | 44 => 2
  | 45 => 0
  | 46 => 0
  | 47 => 2
  | 48 => 2
  | 49 => 0
  | 50 => 2
  | 51 => 1
  | 52 => 1
  | 53 => 0
  | 54 => 0
  | 55 => 0
  | 56 => 1
  | 57 => 0
  | 58 => 1
  | 59 => 2
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 0
  | _ => 0

def row32Code : ℕ := 28666699042998857521085627646798301841

theorem raw_row_32_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 32 j.val = row32Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_32_binding : ∀ j : Fin 64,
    packedDigit 2 row32Code j.val = row32Digit j.val := by
  decide +kernel

theorem scalar_32_check : packedDot 2 row32Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_32_dot :
    (a *ᵥ (fun j => a j 0)) (32 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (32 : Fin 64) (0 : Fin 64) row32Code columnCode 0
  · intro j
    exact (raw_row_32_binding j).trans (packed_row_32_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_32_check

def row33Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 2
  | 14 => 1
  | 15 => 0
  | 16 => 2
  | 17 => 1
  | 18 => 1
  | 19 => 0
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 0
  | 25 => 1
  | 26 => 2
  | 27 => 1
  | 28 => 0
  | 29 => 0
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 2
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 2
  | 41 => 1
  | 42 => 0
  | 43 => 1
  | 44 => 0
  | 45 => 1
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 1
  | 50 => 2
  | 51 => 1
  | 52 => 0
  | 53 => 2
  | 54 => 1
  | 55 => 1
  | 56 => 0
  | 57 => 1
  | 58 => 1
  | 59 => 2
  | 60 => 0
  | 61 => 0
  | 62 => 2
  | 63 => 1
  | _ => 0

def row33Code : ℕ := 128376140395730705106344489528403050838

theorem raw_row_33_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 33 j.val = row33Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_33_binding : ∀ j : Fin 64,
    packedDigit 2 row33Code j.val = row33Digit j.val := by
  decide +kernel

theorem scalar_33_check : packedDot 2 row33Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_33_dot :
    (a *ᵥ (fun j => a j 0)) (33 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (33 : Fin 64) (0 : Fin 64) row33Code columnCode 0
  · intro j
    exact (raw_row_33_binding j).trans (packed_row_33_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_33_check

def row34Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 0
  | 11 => 2
  | 12 => 2
  | 13 => 0
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 1
  | 18 => 2
  | 19 => 0
  | 20 => 2
  | 21 => 0
  | 22 => 0
  | 23 => 2
  | 24 => 1
  | 25 => 0
  | 26 => 0
  | 27 => 1
  | 28 => 0
  | 29 => 1
  | 30 => 1
  | 31 => 2
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 0
  | 39 => 2
  | 40 => 2
  | 41 => 1
  | 42 => 1
  | 43 => 2
  | 44 => 2
  | 45 => 1
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 2
  | 50 => 1
  | 51 => 1
  | 52 => 0
  | 53 => 1
  | 54 => 2
  | 55 => 1
  | 56 => 1
  | 57 => 2
  | 58 => 1
  | 59 => 1
  | 60 => 0
  | 61 => 2
  | 62 => 2
  | 63 => 0
  | _ => 0

def row34Code : ℕ := 53633269556015487203635710010111709314

theorem raw_row_34_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 34 j.val = row34Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_34_binding : ∀ j : Fin 64,
    packedDigit 2 row34Code j.val = row34Digit j.val := by
  decide +kernel

theorem scalar_34_check : packedDot 2 row34Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_34_dot :
    (a *ᵥ (fun j => a j 0)) (34 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (34 : Fin 64) (0 : Fin 64) row34Code columnCode 0
  · intro j
    exact (raw_row_34_binding j).trans (packed_row_34_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_34_check

def row35Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 2
  | 5 => 0
  | 6 => 2
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | 12 => 2
  | 13 => 0
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 1
  | 18 => 2
  | 19 => 0
  | 20 => 2
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 0
  | 25 => 0
  | 26 => 1
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 0
  | 33 => 1
  | 34 => 1
  | 35 => 0
  | 36 => 0
  | 37 => 2
  | 38 => 0
  | 39 => 1
  | 40 => 0
  | 41 => 0
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 2
  | 46 => 0
  | 47 => 2
  | 48 => 2
  | 49 => 0
  | 50 => 1
  | 51 => 0
  | 52 => 0
  | 53 => 2
  | 54 => 0
  | 55 => 1
  | 56 => 0
  | 57 => 2
  | 58 => 1
  | 59 => 1
  | 60 => 0
  | 61 => 1
  | 62 => 0
  | 63 => 2
  | _ => 0

def row35Code : ℕ := 175916479369254849034347331861240947220

theorem raw_row_35_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 35 j.val = row35Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_35_binding : ∀ j : Fin 64,
    packedDigit 2 row35Code j.val = row35Digit j.val := by
  decide +kernel

theorem scalar_35_check : packedDot 2 row35Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_35_dot :
    (a *ᵥ (fun j => a j 0)) (35 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (35 : Fin 64) (0 : Fin 64) row35Code columnCode 0
  · intro j
    exact (raw_row_35_binding j).trans (packed_row_35_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_35_check

def row36Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 2
  | 6 => 2
  | 7 => 0
  | 8 => 2
  | 9 => 2
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 0
  | 14 => 2
  | 15 => 1
  | 16 => 1
  | 17 => 0
  | 18 => 1
  | 19 => 1
  | 20 => 2
  | 21 => 2
  | 22 => 1
  | 23 => 0
  | 24 => 0
  | 25 => 2
  | 26 => 1
  | 27 => 1
  | 28 => 2
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 2
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 0
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 0
  | 47 => 0
  | 48 => 2
  | 49 => 2
  | 50 => 0
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 1
  | 55 => 2
  | 56 => 1
  | 57 => 2
  | 58 => 2
  | 59 => 2
  | 60 => 1
  | 61 => 1
  | 62 => 0
  | 63 => 2
  | _ => 0

def row36Code : ℕ := 177667956034682880575216110747345627156

theorem raw_row_36_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 36 j.val = row36Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_36_binding : ∀ j : Fin 64,
    packedDigit 2 row36Code j.val = row36Digit j.val := by
  decide +kernel

theorem scalar_36_check : packedDot 2 row36Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_36_dot :
    (a *ᵥ (fun j => a j 0)) (36 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (36 : Fin 64) (0 : Fin 64) row36Code columnCode 0
  · intro j
    exact (raw_row_36_binding j).trans (packed_row_36_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_36_check

def row37Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 0
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | 10 => 2
  | 11 => 1
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 2
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 1
  | 22 => 1
  | 23 => 0
  | 24 => 0
  | 25 => 2
  | 26 => 0
  | 27 => 0
  | 28 => 1
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 2
  | 40 => 2
  | 41 => 1
  | 42 => 1
  | 43 => 2
  | 44 => 1
  | 45 => 2
  | 46 => 1
  | 47 => 0
  | 48 => 1
  | 49 => 0
  | 50 => 0
  | 51 => 0
  | 52 => 2
  | 53 => 0
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 2
  | 59 => 0
  | 60 => 0
  | 61 => 0
  | 62 => 0
  | 63 => 1
  | _ => 0

def row37Code : ℕ := 85264369958735234239493645500223422744

theorem raw_row_37_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 37 j.val = row37Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_37_binding : ∀ j : Fin 64,
    packedDigit 2 row37Code j.val = row37Digit j.val := by
  decide +kernel

theorem scalar_37_check : packedDot 2 row37Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_37_dot :
    (a *ᵥ (fun j => a j 0)) (37 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (37 : Fin 64) (0 : Fin 64) row37Code columnCode 0
  · intro j
    exact (raw_row_37_binding j).trans (packed_row_37_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_37_check

def row38Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 2
  | 16 => 0
  | 17 => 2
  | 18 => 2
  | 19 => 0
  | 20 => 2
  | 21 => 1
  | 22 => 1
  | 23 => 2
  | 24 => 1
  | 25 => 1
  | 26 => 0
  | 27 => 1
  | 28 => 0
  | 29 => 0
  | 30 => 2
  | 31 => 1
  | 32 => 1
  | 33 => 0
  | 34 => 2
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 2
  | 39 => 1
  | 40 => 2
  | 41 => 1
  | 42 => 0
  | 43 => 1
  | 44 => 2
  | 45 => 2
  | 46 => 0
  | 47 => 2
  | 48 => 1
  | 49 => 2
  | 50 => 1
  | 51 => 1
  | 52 => 0
  | 53 => 2
  | 54 => 1
  | 55 => 0
  | 56 => 2
  | 57 => 2
  | 58 => 1
  | 59 => 0
  | 60 => 2
  | 61 => 2
  | 62 => 1
  | 63 => 0
  | _ => 0

def row38Code : ℕ := 34695421480660704541461701443871316368

theorem raw_row_38_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 38 j.val = row38Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_38_binding : ∀ j : Fin 64,
    packedDigit 2 row38Code j.val = row38Digit j.val := by
  decide +kernel

theorem scalar_38_check : packedDot 2 row38Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_38_dot :
    (a *ᵥ (fun j => a j 0)) (38 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (38 : Fin 64) (0 : Fin 64) row38Code columnCode 0
  · intro j
    exact (raw_row_38_binding j).trans (packed_row_38_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_38_check

def row39Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 1
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 1
  | 12 => 0
  | 13 => 0
  | 14 => 2
  | 15 => 2
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 0
  | 22 => 1
  | 23 => 0
  | 24 => 2
  | 25 => 0
  | 26 => 0
  | 27 => 1
  | 28 => 2
  | 29 => 0
  | 30 => 0
  | 31 => 2
  | 32 => 2
  | 33 => 0
  | 34 => 2
  | 35 => 1
  | 36 => 0
  | 37 => 2
  | 38 => 0
  | 39 => 0
  | 40 => 1
  | 41 => 2
  | 42 => 0
  | 43 => 1
  | 44 => 2
  | 45 => 2
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 2
  | 51 => 1
  | 52 => 2
  | 53 => 1
  | 54 => 0
  | 55 => 1
  | 56 => 1
  | 57 => 0
  | 58 => 2
  | 59 => 0
  | 60 => 1
  | 61 => 1
  | 62 => 0
  | 63 => 0
  | _ => 0

def row39Code : ℕ := 6818913573914840298740104864329650198

theorem raw_row_39_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 39 j.val = row39Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_39_binding : ∀ j : Fin 64,
    packedDigit 2 row39Code j.val = row39Digit j.val := by
  decide +kernel

theorem scalar_39_check : packedDot 2 row39Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_39_dot :
    (a *ᵥ (fun j => a j 0)) (39 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (39 : Fin 64) (0 : Fin 64) row39Code columnCode 0
  · intro j
    exact (raw_row_39_binding j).trans (packed_row_39_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_39_check

end SymmetricSubgroupAsymptotics.CFSGSuzPackedRows32To39

end
end

end

section

@[expose] public section

/-! Exactly rows40 through47.
Generated from one hash-guarded first Suz matrix and its first column only.
Literal data require the closed kernel bindings and scalar checks below.
No resource limit is raised. The checked row-zero pilot supplies the shared
column and row-zero theorem; its source bytes are guarded by the producer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedRows40To47
open MatrixNaturalRowDotReflection
open CFSGSuzPackedRowZeroPilot

def row40Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 2
  | 6 => 0
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 0
  | 11 => 0
  | 12 => 2
  | 13 => 2
  | 14 => 1
  | 15 => 2
  | 16 => 0
  | 17 => 0
  | 18 => 1
  | 19 => 0
  | 20 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 2
  | 24 => 0
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 1
  | 29 => 1
  | 30 => 0
  | 31 => 2
  | 32 => 1
  | 33 => 1
  | 34 => 0
  | 35 => 1
  | 36 => 0
  | 37 => 1
  | 38 => 1
  | 39 => 0
  | 40 => 1
  | 41 => 0
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 0
  | 46 => 1
  | 47 => 0
  | 48 => 0
  | 49 => 1
  | 50 => 1
  | 51 => 0
  | 52 => 1
  | 53 => 0
  | 54 => 2
  | 55 => 0
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 2
  | 60 => 0
  | 61 => 2
  | 62 => 1
  | 63 => 0
  | _ => 0

def row40Code : ℕ := 32675795040199104944890921240003741701

theorem raw_row_40_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 40 j.val = row40Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_40_binding : ∀ j : Fin 64,
    packedDigit 2 row40Code j.val = row40Digit j.val := by
  decide +kernel

theorem scalar_40_check : packedDot 2 row40Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_40_dot :
    (a *ᵥ (fun j => a j 0)) (40 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (40 : Fin 64) (0 : Fin 64) row40Code columnCode 0
  · intro j
    exact (raw_row_40_binding j).trans (packed_row_40_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_40_check

def row41Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 0
  | 9 => 1
  | 10 => 2
  | 11 => 2
  | 12 => 0
  | 13 => 2
  | 14 => 1
  | 15 => 1
  | 16 => 0
  | 17 => 1
  | 18 => 0
  | 19 => 2
  | 20 => 1
  | 21 => 2
  | 22 => 0
  | 23 => 0
  | 24 => 1
  | 25 => 2
  | 26 => 2
  | 27 => 1
  | 28 => 0
  | 29 => 2
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 0
  | 34 => 1
  | 35 => 1
  | 36 => 2
  | 37 => 1
  | 38 => 1
  | 39 => 2
  | 40 => 0
  | 41 => 2
  | 42 => 1
  | 43 => 0
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => 0
  | 55 => 0
  | 56 => 0
  | 57 => 2
  | 58 => 0
  | 59 => 0
  | 60 => 1
  | 61 => 1
  | 62 => 2
  | 63 => 1
  | _ => 0

def row41Code : ℕ := 134293566794068582671784879806969326177

theorem raw_row_41_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 41 j.val = row41Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_41_binding : ∀ j : Fin 64,
    packedDigit 2 row41Code j.val = row41Digit j.val := by
  decide +kernel

theorem scalar_41_check : packedDot 2 row41Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_41_dot :
    (a *ᵥ (fun j => a j 0)) (41 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (41 : Fin 64) (0 : Fin 64) row41Code columnCode 0
  · intro j
    exact (raw_row_41_binding j).trans (packed_row_41_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_41_check

def row42Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 1
  | 8 => 0
  | 9 => 1
  | 10 => 1
  | 11 => 2
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 1
  | 16 => 2
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 0
  | 24 => 1
  | 25 => 0
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 1
  | 30 => 0
  | 31 => 1
  | 32 => 0
  | 33 => 1
  | 34 => 2
  | 35 => 1
  | 36 => 0
  | 37 => 1
  | 38 => 1
  | 39 => 2
  | 40 => 1
  | 41 => 1
  | 42 => 0
  | 43 => 1
  | 44 => 0
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 0
  | 52 => 2
  | 53 => 0
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 2
  | 58 => 2
  | 59 => 0
  | 60 => 2
  | 61 => 0
  | 62 => 0
  | 63 => 0
  | _ => 0

def row42Code : ℕ := 2873006674020942181203970217219479908

theorem raw_row_42_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 42 j.val = row42Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_42_binding : ∀ j : Fin 64,
    packedDigit 2 row42Code j.val = row42Digit j.val := by
  decide +kernel

theorem scalar_42_check : packedDot 2 row42Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_42_dot :
    (a *ᵥ (fun j => a j 0)) (42 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (42 : Fin 64) (0 : Fin 64) row42Code columnCode 0
  · intro j
    exact (raw_row_42_binding j).trans (packed_row_42_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_42_check

def row43Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 0
  | 7 => 2
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 2
  | 14 => 0
  | 15 => 2
  | 16 => 0
  | 17 => 2
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 1
  | 25 => 1
  | 26 => 2
  | 27 => 2
  | 28 => 0
  | 29 => 2
  | 30 => 2
  | 31 => 0
  | 32 => 2
  | 33 => 2
  | 34 => 1
  | 35 => 1
  | 36 => 2
  | 37 => 2
  | 38 => 0
  | 39 => 2
  | 40 => 1
  | 41 => 2
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 0
  | 48 => 2
  | 49 => 0
  | 50 => 1
  | 51 => 0
  | 52 => 2
  | 53 => 2
  | 54 => 0
  | 55 => 2
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 0
  | 62 => 1
  | 63 => 0
  | _ => 0

def row43Code : ℕ := 23041021566558692328970878032302672512

theorem raw_row_43_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 43 j.val = row43Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_43_binding : ∀ j : Fin 64,
    packedDigit 2 row43Code j.val = row43Digit j.val := by
  decide +kernel

theorem scalar_43_check : packedDot 2 row43Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_43_dot :
    (a *ᵥ (fun j => a j 0)) (43 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (43 : Fin 64) (0 : Fin 64) row43Code columnCode 0
  · intro j
    exact (raw_row_43_binding j).trans (packed_row_43_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_43_check

def row44Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 1
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 0
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 1
  | 20 => 1
  | 21 => 0
  | 22 => 2
  | 23 => 0
  | 24 => 1
  | 25 => 1
  | 26 => 2
  | 27 => 1
  | 28 => 0
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 1
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 0
  | 42 => 2
  | 43 => 2
  | 44 => 2
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 0
  | 53 => 2
  | 54 => 0
  | 55 => 1
  | 56 => 0
  | 57 => 1
  | 58 => 0
  | 59 => 2
  | 60 => 0
  | 61 => 0
  | 62 => 1
  | 63 => 1
  | _ => 0

def row44Code : ℕ := 107025096677211288916596524148772051242

theorem raw_row_44_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 44 j.val = row44Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_44_binding : ∀ j : Fin 64,
    packedDigit 2 row44Code j.val = row44Digit j.val := by
  decide +kernel

theorem scalar_44_check : packedDot 2 row44Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_44_dot :
    (a *ᵥ (fun j => a j 0)) (44 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (44 : Fin 64) (0 : Fin 64) row44Code columnCode 0
  · intro j
    exact (raw_row_44_binding j).trans (packed_row_44_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_44_check

def row45Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 0
  | 12 => 2
  | 13 => 0
  | 14 => 2
  | 15 => 2
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 0
  | 20 => 2
  | 21 => 2
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 1
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 1
  | 32 => 1
  | 33 => 2
  | 34 => 2
  | 35 => 0
  | 36 => 0
  | 37 => 1
  | 38 => 1
  | 39 => 2
  | 40 => 0
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 0
  | 45 => 0
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 2
  | 50 => 0
  | 51 => 0
  | 52 => 1
  | 53 => 1
  | 54 => 0
  | 55 => 2
  | 56 => 2
  | 57 => 2
  | 58 => 2
  | 59 => 2
  | 60 => 0
  | 61 => 2
  | 62 => 2
  | 63 => 0
  | _ => 0

def row45Code : ℕ := 54054508580985623439766439695855141136

theorem raw_row_45_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 45 j.val = row45Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_45_binding : ∀ j : Fin 64,
    packedDigit 2 row45Code j.val = row45Digit j.val := by
  decide +kernel

theorem scalar_45_check : packedDot 2 row45Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_45_dot :
    (a *ᵥ (fun j => a j 0)) (45 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (45 : Fin 64) (0 : Fin 64) row45Code columnCode 0
  · intro j
    exact (raw_row_45_binding j).trans (packed_row_45_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_45_check

def row46Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 0
  | 14 => 1
  | 15 => 0
  | 16 => 2
  | 17 => 2
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 2
  | 23 => 2
  | 24 => 1
  | 25 => 0
  | 26 => 1
  | 27 => 0
  | 28 => 2
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 2
  | 33 => 1
  | 34 => 0
  | 35 => 1
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 0
  | 40 => 0
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 2
  | 45 => 0
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 2
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 1
  | 54 => 2
  | 55 => 0
  | 56 => 1
  | 57 => 1
  | 58 => 0
  | 59 => 1
  | 60 => 0
  | 61 => 1
  | 62 => 1
  | 63 => 2
  | _ => 0

def row46Code : ℕ := 197084742660698203289685778759432540257

theorem raw_row_46_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 46 j.val = row46Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_46_binding : ∀ j : Fin 64,
    packedDigit 2 row46Code j.val = row46Digit j.val := by
  decide +kernel

theorem scalar_46_check : packedDot 2 row46Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_46_dot :
    (a *ᵥ (fun j => a j 0)) (46 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (46 : Fin 64) (0 : Fin 64) row46Code columnCode 0
  · intro j
    exact (raw_row_46_binding j).trans (packed_row_46_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_46_check

def row47Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 2
  | 16 => 0
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 2
  | 24 => 2
  | 25 => 0
  | 26 => 1
  | 27 => 0
  | 28 => 2
  | 29 => 1
  | 30 => 1
  | 31 => 2
  | 32 => 1
  | 33 => 2
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 2
  | 38 => 1
  | 39 => 0
  | 40 => 0
  | 41 => 2
  | 42 => 1
  | 43 => 0
  | 44 => 0
  | 45 => 2
  | 46 => 1
  | 47 => 1
  | 48 => 0
  | 49 => 2
  | 50 => 1
  | 51 => 1
  | 52 => 0
  | 53 => 1
  | 54 => 1
  | 55 => 2
  | 56 => 0
  | 57 => 2
  | 58 => 1
  | 59 => 1
  | 60 => 0
  | 61 => 2
  | 62 => 0
  | 63 => 1
  | _ => 0

def row47Code : ℕ := 96164346616028464178554530496345365136

theorem raw_row_47_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 47 j.val = row47Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_47_binding : ∀ j : Fin 64,
    packedDigit 2 row47Code j.val = row47Digit j.val := by
  decide +kernel

theorem scalar_47_check : packedDot 2 row47Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_47_dot :
    (a *ᵥ (fun j => a j 0)) (47 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (47 : Fin 64) (0 : Fin 64) row47Code columnCode 0
  · intro j
    exact (raw_row_47_binding j).trans (packed_row_47_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_47_check

end SymmetricSubgroupAsymptotics.CFSGSuzPackedRows40To47

end
end

end

section

@[expose] public section

/-! Exactly rows48 through55.
Generated from one hash-guarded first Suz matrix and its first column only.
Literal data require the closed kernel bindings and scalar checks below.
No resource limit is raised. The checked row-zero pilot supplies the shared
column and row-zero theorem; its source bytes are guarded by the producer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedRows48To55
open MatrixNaturalRowDotReflection
open CFSGSuzPackedRowZeroPilot

def row48Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 1
  | 17 => 0
  | 18 => 1
  | 19 => 2
  | 20 => 0
  | 21 => 0
  | 22 => 1
  | 23 => 0
  | 24 => 2
  | 25 => 2
  | 26 => 1
  | 27 => 2
  | 28 => 2
  | 29 => 0
  | 30 => 0
  | 31 => 1
  | 32 => 0
  | 33 => 1
  | 34 => 0
  | 35 => 2
  | 36 => 2
  | 37 => 0
  | 38 => 1
  | 39 => 2
  | 40 => 1
  | 41 => 0
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 2
  | 46 => 0
  | 47 => 0
  | 48 => 2
  | 49 => 1
  | 50 => 0
  | 51 => 0
  | 52 => 1
  | 53 => 1
  | 54 => 2
  | 55 => 2
  | 56 => 2
  | 57 => 1
  | 58 => 0
  | 59 => 1
  | 60 => 2
  | 61 => 1
  | 62 => 1
  | 63 => 0
  | _ => 0

def row48Code : ℕ := 29609823763203144734143640774359138320

theorem raw_row_48_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 48 j.val = row48Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_48_binding : ∀ j : Fin 64,
    packedDigit 2 row48Code j.val = row48Digit j.val := by
  decide +kernel

theorem scalar_48_check : packedDot 2 row48Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_48_dot :
    (a *ᵥ (fun j => a j 0)) (48 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (48 : Fin 64) (0 : Fin 64) row48Code columnCode 0
  · intro j
    exact (raw_row_48_binding j).trans (packed_row_48_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_48_check

def row49Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 0
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 0
  | 21 => 1
  | 22 => 2
  | 23 => 2
  | 24 => 1
  | 25 => 0
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 0
  | 30 => 1
  | 31 => 1
  | 32 => 0
  | 33 => 2
  | 34 => 0
  | 35 => 1
  | 36 => 0
  | 37 => 2
  | 38 => 1
  | 39 => 2
  | 40 => 0
  | 41 => 2
  | 42 => 0
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 0
  | 47 => 1
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 1
  | 53 => 0
  | 54 => 2
  | 55 => 1
  | 56 => 2
  | 57 => 0
  | 58 => 1
  | 59 => 0
  | 60 => 0
  | 61 => 0
  | 62 => 2
  | 63 => 0
  | _ => 0

def row49Code : ℕ := 42630738092532343937714142329550744069

theorem raw_row_49_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 49 j.val = row49Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_49_binding : ∀ j : Fin 64,
    packedDigit 2 row49Code j.val = row49Digit j.val := by
  decide +kernel

theorem scalar_49_check : packedDot 2 row49Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_49_dot :
    (a *ᵥ (fun j => a j 0)) (49 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (49 : Fin 64) (0 : Fin 64) row49Code columnCode 0
  · intro j
    exact (raw_row_49_binding j).trans (packed_row_49_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_49_check

def row50Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | 10 => 0
  | 11 => 2
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 2
  | 16 => 1
  | 17 => 0
  | 18 => 1
  | 19 => 2
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 1
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 0
  | 28 => 1
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 2
  | 35 => 0
  | 36 => 2
  | 37 => 1
  | 38 => 2
  | 39 => 2
  | 40 => 1
  | 41 => 1
  | 42 => 0
  | 43 => 0
  | 44 => 2
  | 45 => 1
  | 46 => 1
  | 47 => 2
  | 48 => 0
  | 49 => 0
  | 50 => 1
  | 51 => 2
  | 52 => 1
  | 53 => 0
  | 54 => 0
  | 55 => 2
  | 56 => 1
  | 57 => 1
  | 58 => 0
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 0
  | 63 => 2
  | _ => 0

def row50Code : ℕ := 177148219808756567927639996641231340561

theorem raw_row_50_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 50 j.val = row50Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_50_binding : ∀ j : Fin 64,
    packedDigit 2 row50Code j.val = row50Digit j.val := by
  decide +kernel

theorem scalar_50_check : packedDot 2 row50Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_50_dot :
    (a *ᵥ (fun j => a j 0)) (50 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (50 : Fin 64) (0 : Fin 64) row50Code columnCode 0
  · intro j
    exact (raw_row_50_binding j).trans (packed_row_50_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_50_check

def row51Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 0
  | 13 => 0
  | 14 => 2
  | 15 => 0
  | 16 => 0
  | 17 => 1
  | 18 => 2
  | 19 => 1
  | 20 => 2
  | 21 => 1
  | 22 => 2
  | 23 => 0
  | 24 => 2
  | 25 => 1
  | 26 => 0
  | 27 => 0
  | 28 => 2
  | 29 => 2
  | 30 => 1
  | 31 => 0
  | 32 => 2
  | 33 => 1
  | 34 => 2
  | 35 => 2
  | 36 => 0
  | 37 => 2
  | 38 => 0
  | 39 => 2
  | 40 => 2
  | 41 => 1
  | 42 => 2
  | 43 => 1
  | 44 => 1
  | 45 => 2
  | 46 => 0
  | 47 => 1
  | 48 => 2
  | 49 => 2
  | 50 => 0
  | 51 => 1
  | 52 => 0
  | 53 => 2
  | 54 => 0
  | 55 => 1
  | 56 => 0
  | 57 => 1
  | 58 => 2
  | 59 => 2
  | 60 => 0
  | 61 => 2
  | 62 => 0
  | 63 => 2
  | _ => 0

def row51Code : ℕ := 181628010330640120878263564927055012996

theorem raw_row_51_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 51 j.val = row51Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_51_binding : ∀ j : Fin 64,
    packedDigit 2 row51Code j.val = row51Digit j.val := by
  decide +kernel

theorem scalar_51_check : packedDot 2 row51Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_51_dot :
    (a *ᵥ (fun j => a j 0)) (51 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (51 : Fin 64) (0 : Fin 64) row51Code columnCode 0
  · intro j
    exact (raw_row_51_binding j).trans (packed_row_51_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_51_check

def row52Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 2
  | 6 => 0
  | 7 => 2
  | 8 => 0
  | 9 => 1
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 0
  | 16 => 2
  | 17 => 2
  | 18 => 0
  | 19 => 2
  | 20 => 1
  | 21 => 0
  | 22 => 2
  | 23 => 0
  | 24 => 1
  | 25 => 0
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 0
  | 30 => 2
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 0
  | 35 => 1
  | 36 => 0
  | 37 => 1
  | 38 => 1
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 0
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 1
  | 47 => 2
  | 48 => 2
  | 49 => 1
  | 50 => 2
  | 51 => 2
  | 52 => 0
  | 53 => 0
  | 54 => 2
  | 55 => 2
  | 56 => 2
  | 57 => 0
  | 58 => 2
  | 59 => 1
  | 60 => 1
  | 61 => 2
  | 62 => 0
  | 63 => 2
  | _ => 0

def row52Code : ℕ := 182616338899909672796331191754262087705

theorem raw_row_52_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 52 j.val = row52Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_52_binding : ∀ j : Fin 64,
    packedDigit 2 row52Code j.val = row52Digit j.val := by
  decide +kernel

theorem scalar_52_check : packedDot 2 row52Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_52_dot :
    (a *ᵥ (fun j => a j 0)) (52 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (52 : Fin 64) (0 : Fin 64) row52Code columnCode 0
  · intro j
    exact (raw_row_52_binding j).trans (packed_row_52_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_52_check

def row53Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 0
  | 11 => 1
  | 12 => 0
  | 13 => 0
  | 14 => 2
  | 15 => 2
  | 16 => 1
  | 17 => 0
  | 18 => 0
  | 19 => 1
  | 20 => 0
  | 21 => 0
  | 22 => 2
  | 23 => 1
  | 24 => 1
  | 25 => 0
  | 26 => 2
  | 27 => 1
  | 28 => 2
  | 29 => 1
  | 30 => 1
  | 31 => 2
  | 32 => 1
  | 33 => 1
  | 34 => 0
  | 35 => 0
  | 36 => 1
  | 37 => 1
  | 38 => 0
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 2
  | 45 => 1
  | 46 => 2
  | 47 => 1
  | 48 => 0
  | 49 => 1
  | 50 => 0
  | 51 => 1
  | 52 => 1
  | 53 => 2
  | 54 => 1
  | 55 => 2
  | 56 => 0
  | 57 => 0
  | 58 => 2
  | 59 => 1
  | 60 => 1
  | 61 => 2
  | 62 => 1
  | 63 => 2
  | _ => 0

def row53Code : ℕ := 203873452481366437324972755038186940056

theorem raw_row_53_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 53 j.val = row53Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_53_binding : ∀ j : Fin 64,
    packedDigit 2 row53Code j.val = row53Digit j.val := by
  decide +kernel

theorem scalar_53_check : packedDot 2 row53Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_53_dot :
    (a *ᵥ (fun j => a j 0)) (53 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (53 : Fin 64) (0 : Fin 64) row53Code columnCode 0
  · intro j
    exact (raw_row_53_binding j).trans (packed_row_53_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_53_check

def row54Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 1
  | 16 => 2
  | 17 => 1
  | 18 => 0
  | 19 => 0
  | 20 => 2
  | 21 => 1
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 2
  | 29 => 0
  | 30 => 0
  | 31 => 1
  | 32 => 0
  | 33 => 0
  | 34 => 2
  | 35 => 1
  | 36 => 1
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 0
  | 44 => 0
  | 45 => 0
  | 46 => 1
  | 47 => 0
  | 48 => 2
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 0
  | 53 => 2
  | 54 => 0
  | 55 => 0
  | 56 => 2
  | 57 => 0
  | 58 => 1
  | 59 => 2
  | 60 => 2
  | 61 => 1
  | 62 => 2
  | 63 => 2
  | _ => 0

def row54Code : ℕ := 221410091719518872630826860154679026769

theorem raw_row_54_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 54 j.val = row54Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_54_binding : ∀ j : Fin 64,
    packedDigit 2 row54Code j.val = row54Digit j.val := by
  decide +kernel

theorem scalar_54_check : packedDot 2 row54Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_54_dot :
    (a *ᵥ (fun j => a j 0)) (54 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (54 : Fin 64) (0 : Fin 64) row54Code columnCode 0
  · intro j
    exact (raw_row_54_binding j).trans (packed_row_54_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_54_check

def row55Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 1
  | 15 => 1
  | 16 => 0
  | 17 => 0
  | 18 => 1
  | 19 => 1
  | 20 => 2
  | 21 => 0
  | 22 => 0
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 0
  | 27 => 0
  | 28 => 2
  | 29 => 2
  | 30 => 0
  | 31 => 2
  | 32 => 0
  | 33 => 2
  | 34 => 1
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 1
  | 39 => 2
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 2
  | 44 => 0
  | 45 => 0
  | 46 => 2
  | 47 => 1
  | 48 => 1
  | 49 => 2
  | 50 => 0
  | 51 => 2
  | 52 => 2
  | 53 => 1
  | 54 => 0
  | 55 => 0
  | 56 => 0
  | 57 => 0
  | 58 => 1
  | 59 => 2
  | 60 => 1
  | 61 => 2
  | 62 => 1
  | 63 => 0
  | _ => 0

def row55Code : ℕ := 33978523220859169728754365328598929750

theorem raw_row_55_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 55 j.val = row55Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_55_binding : ∀ j : Fin 64,
    packedDigit 2 row55Code j.val = row55Digit j.val := by
  decide +kernel

theorem scalar_55_check : packedDot 2 row55Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_55_dot :
    (a *ᵥ (fun j => a j 0)) (55 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (55 : Fin 64) (0 : Fin 64) row55Code columnCode 0
  · intro j
    exact (raw_row_55_binding j).trans (packed_row_55_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_55_check

end SymmetricSubgroupAsymptotics.CFSGSuzPackedRows48To55

end
end

end

section

@[expose] public section

/-! Exactly rows56 through63.
Generated from one hash-guarded first Suz matrix and its first column only.
Literal data require the closed kernel bindings and scalar checks below.
No resource limit is raised. The checked row-zero pilot supplies the shared
column and row-zero theorem; its source bytes are guarded by the producer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedRows56To63
open MatrixNaturalRowDotReflection
open CFSGSuzPackedRowZeroPilot

def row56Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 1
  | 13 => 0
  | 14 => 1
  | 15 => 1
  | 16 => 2
  | 17 => 1
  | 18 => 2
  | 19 => 2
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 1
  | 25 => 2
  | 26 => 1
  | 27 => 1
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 0
  | 32 => 1
  | 33 => 0
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 0
  | 42 => 0
  | 43 => 1
  | 44 => 2
  | 45 => 0
  | 46 => 1
  | 47 => 0
  | 48 => 1
  | 49 => 1
  | 50 => 0
  | 51 => 2
  | 52 => 1
  | 53 => 2
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 0
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 0
  | 63 => 2
  | _ => 0

def row56Code : ℕ := 177209715162385184783389887427234563097

theorem raw_row_56_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 56 j.val = row56Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_56_binding : ∀ j : Fin 64,
    packedDigit 2 row56Code j.val = row56Digit j.val := by
  decide +kernel

theorem scalar_56_check : packedDot 2 row56Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_56_dot :
    (a *ᵥ (fun j => a j 0)) (56 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (56 : Fin 64) (0 : Fin 64) row56Code columnCode 0
  · intro j
    exact (raw_row_56_binding j).trans (packed_row_56_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_56_check

def row57Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 1
  | 8 => 0
  | 9 => 2
  | 10 => 0
  | 11 => 1
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 0
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 0
  | 22 => 0
  | 23 => 2
  | 24 => 0
  | 25 => 2
  | 26 => 2
  | 27 => 1
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 1
  | 32 => 0
  | 33 => 2
  | 34 => 1
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 0
  | 39 => 1
  | 40 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 1
  | 44 => 0
  | 45 => 1
  | 46 => 1
  | 47 => 0
  | 48 => 1
  | 49 => 1
  | 50 => 0
  | 51 => 1
  | 52 => 1
  | 53 => 2
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 2
  | 60 => 0
  | 61 => 0
  | 62 => 1
  | 63 => 0
  | _ => 0

def row57Code : ℕ := 22043110771996480366017387802699260996

theorem raw_row_57_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 57 j.val = row57Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_57_binding : ∀ j : Fin 64,
    packedDigit 2 row57Code j.val = row57Digit j.val := by
  decide +kernel

theorem scalar_57_check : packedDot 2 row57Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_57_dot :
    (a *ᵥ (fun j => a j 0)) (57 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (57 : Fin 64) (0 : Fin 64) row57Code columnCode 0
  · intro j
    exact (raw_row_57_binding j).trans (packed_row_57_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_57_check

def row58Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 0
  | 12 => 0
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 2
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 2
  | 24 => 1
  | 25 => 0
  | 26 => 2
  | 27 => 2
  | 28 => 0
  | 29 => 2
  | 30 => 1
  | 31 => 0
  | 32 => 0
  | 33 => 1
  | 34 => 2
  | 35 => 1
  | 36 => 1
  | 37 => 0
  | 38 => 1
  | 39 => 0
  | 40 => 1
  | 41 => 1
  | 42 => 0
  | 43 => 0
  | 44 => 2
  | 45 => 0
  | 46 => 0
  | 47 => 2
  | 48 => 0
  | 49 => 1
  | 50 => 2
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => 2
  | 55 => 1
  | 56 => 2
  | 57 => 2
  | 58 => 2
  | 59 => 2
  | 60 => 1
  | 61 => 2
  | 62 => 1
  | 63 => 0
  | _ => 0

def row58Code : ℕ := 34115340364348796625874625347871655522

theorem raw_row_58_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 58 j.val = row58Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_58_binding : ∀ j : Fin 64,
    packedDigit 2 row58Code j.val = row58Digit j.val := by
  decide +kernel

theorem scalar_58_check : packedDot 2 row58Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_58_dot :
    (a *ᵥ (fun j => a j 0)) (58 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (58 : Fin 64) (0 : Fin 64) row58Code columnCode 0
  · intro j
    exact (raw_row_58_binding j).trans (packed_row_58_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_58_check

def row59Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 2
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 0
  | 12 => 0
  | 13 => 2
  | 14 => 1
  | 15 => 2
  | 16 => 2
  | 17 => 0
  | 18 => 0
  | 19 => 2
  | 20 => 0
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 0
  | 25 => 2
  | 26 => 1
  | 27 => 2
  | 28 => 1
  | 29 => 0
  | 30 => 1
  | 31 => 0
  | 32 => 2
  | 33 => 0
  | 34 => 2
  | 35 => 1
  | 36 => 1
  | 37 => 2
  | 38 => 1
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 2
  | 43 => 0
  | 44 => 2
  | 45 => 1
  | 46 => 0
  | 47 => 2
  | 48 => 2
  | 49 => 0
  | 50 => 0
  | 51 => 2
  | 52 => 2
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 0
  | 57 => 2
  | 58 => 0
  | 59 => 0
  | 60 => 1
  | 61 => 0
  | 62 => 2
  | 63 => 0
  | _ => 0

def row59Code : ℕ := 43907816864167340135372978106565402949

theorem raw_row_59_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 59 j.val = row59Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_59_binding : ∀ j : Fin 64,
    packedDigit 2 row59Code j.val = row59Digit j.val := by
  decide +kernel

theorem scalar_59_check : packedDot 2 row59Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_59_dot :
    (a *ᵥ (fun j => a j 0)) (59 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (59 : Fin 64) (0 : Fin 64) row59Code columnCode 0
  · intro j
    exact (raw_row_59_binding j).trans (packed_row_59_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_59_check

def row60Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 0
  | 7 => 2
  | 8 => 0
  | 9 => 1
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 0
  | 16 => 0
  | 17 => 1
  | 18 => 2
  | 19 => 0
  | 20 => 1
  | 21 => 0
  | 22 => 0
  | 23 => 2
  | 24 => 0
  | 25 => 2
  | 26 => 1
  | 27 => 1
  | 28 => 2
  | 29 => 0
  | 30 => 2
  | 31 => 1
  | 32 => 0
  | 33 => 2
  | 34 => 0
  | 35 => 1
  | 36 => 0
  | 37 => 1
  | 38 => 2
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 0
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 2
  | 48 => 0
  | 49 => 1
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => 2
  | 55 => 0
  | 56 => 0
  | 57 => 2
  | 58 => 0
  | 59 => 0
  | 60 => 2
  | 61 => 1
  | 62 => 2
  | 63 => 1
  | _ => 0

def row60Code : ℕ := 135623443345146820484561721736019872408

theorem raw_row_60_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 60 j.val = row60Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_60_binding : ∀ j : Fin 64,
    packedDigit 2 row60Code j.val = row60Digit j.val := by
  decide +kernel

theorem scalar_60_check : packedDot 2 row60Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_60_dot :
    (a *ᵥ (fun j => a j 0)) (60 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (60 : Fin 64) (0 : Fin 64) row60Code columnCode 0
  · intro j
    exact (raw_row_60_binding j).trans (packed_row_60_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_60_check

def row61Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 2
  | 6 => 2
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 0
  | 11 => 2
  | 12 => 1
  | 13 => 2
  | 14 => 1
  | 15 => 0
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 1
  | 25 => 0
  | 26 => 0
  | 27 => 2
  | 28 => 2
  | 29 => 0
  | 30 => 0
  | 31 => 1
  | 32 => 0
  | 33 => 1
  | 34 => 0
  | 35 => 2
  | 36 => 2
  | 37 => 1
  | 38 => 2
  | 39 => 1
  | 40 => 1
  | 41 => 2
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 0
  | 46 => 2
  | 47 => 0
  | 48 => 0
  | 49 => 1
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 1
  | 54 => 1
  | 55 => 2
  | 56 => 1
  | 57 => 0
  | 58 => 2
  | 59 => 1
  | 60 => 0
  | 61 => 0
  | 62 => 0
  | 63 => 0
  | _ => 0

def row61Code : ℕ := 506654919132952627441224068555679812

theorem raw_row_61_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 61 j.val = row61Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_61_binding : ∀ j : Fin 64,
    packedDigit 2 row61Code j.val = row61Digit j.val := by
  decide +kernel

theorem scalar_61_check : packedDot 2 row61Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_61_dot :
    (a *ᵥ (fun j => a j 0)) (61 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (61 : Fin 64) (0 : Fin 64) row61Code columnCode 0
  · intro j
    exact (raw_row_61_binding j).trans (packed_row_61_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_61_check

def row62Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 1
  | 8 => 0
  | 9 => 0
  | 10 => 2
  | 11 => 0
  | 12 => 2
  | 13 => 2
  | 14 => 0
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 1
  | 19 => 0
  | 20 => 2
  | 21 => 0
  | 22 => 0
  | 23 => 2
  | 24 => 0
  | 25 => 1
  | 26 => 2
  | 27 => 1
  | 28 => 2
  | 29 => 2
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 0
  | 34 => 1
  | 35 => 1
  | 36 => 2
  | 37 => 1
  | 38 => 0
  | 39 => 1
  | 40 => 2
  | 41 => 0
  | 42 => 0
  | 43 => 2
  | 44 => 2
  | 45 => 0
  | 46 => 2
  | 47 => 1
  | 48 => 0
  | 49 => 0
  | 50 => 0
  | 51 => 2
  | 52 => 0
  | 53 => 1
  | 54 => 1
  | 55 => 0
  | 56 => 1
  | 57 => 0
  | 58 => 2
  | 59 => 2
  | 60 => 0
  | 61 => 0
  | 62 => 0
  | 63 => 1
  | _ => 0

def row62Code : ℕ := 85906967344342621358676016070559557972

theorem raw_row_62_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 62 j.val = row62Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_62_binding : ∀ j : Fin 64,
    packedDigit 2 row62Code j.val = row62Digit j.val := by
  decide +kernel

theorem scalar_62_check : packedDot 2 row62Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_62_dot :
    (a *ᵥ (fun j => a j 0)) (62 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (62 : Fin 64) (0 : Fin 64) row62Code columnCode 0
  · intro j
    exact (raw_row_62_binding j).trans (packed_row_62_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_62_check

def row63Digit (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 0
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 0
  | 21 => 2
  | 22 => 1
  | 23 => 0
  | 24 => 1
  | 25 => 2
  | 26 => 1
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 2
  | 31 => 2
  | 32 => 0
  | 33 => 0
  | 34 => 2
  | 35 => 2
  | 36 => 1
  | 37 => 2
  | 38 => 1
  | 39 => 0
  | 40 => 2
  | 41 => 1
  | 42 => 1
  | 43 => 2
  | 44 => 1
  | 45 => 1
  | 46 => 2
  | 47 => 1
  | 48 => 0
  | 49 => 1
  | 50 => 2
  | 51 => 2
  | 52 => 1
  | 53 => 1
  | 54 => 2
  | 55 => 0
  | 56 => 0
  | 57 => 1
  | 58 => 1
  | 59 => 2
  | 60 => 0
  | 61 => 1
  | 62 => 2
  | 63 => 0
  | _ => 0

def row63Code : ℕ := 48621431257333559251792067819928117601

theorem raw_row_63_binding : ∀ j : Fin 64,
    rawDigit CFSG.Models.MatrixGroups.Suz.rows1 63 j.val = row63Digit j.val := by
  simp only [rawDigit, String.toUTF8_eq_toByteArray]
  decide +kernel

theorem packed_row_63_binding : ∀ j : Fin 64,
    packedDigit 2 row63Code j.val = row63Digit j.val := by
  decide +kernel

theorem scalar_63_check : packedDot 2 row63Code columnCode 64 % 3 = 0 % 3 := by
  decide +kernel

theorem actual_row_63_dot :
    (a *ᵥ (fun j => a j 0)) (63 : Fin 64) = 0 := by
  apply selected_packed_row_dot_mod 3 64 2 CFSG.Models.MatrixGroups.Suz.rows1
    (63 : Fin 64) (0 : Fin 64) row63Code columnCode 0
  · intro j
    exact (raw_row_63_binding j).trans (packed_row_63_binding j).symm
  · intro j
    exact (raw_column_binding j).trans (packed_column_binding j).symm
  · exact scalar_63_check

end SymmetricSubgroupAsymptotics.CFSGSuzPackedRows56To63

end
end

end
