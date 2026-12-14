import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwelveSelectedInvolutionOrbitData
section

/-! RECOVERY PILOT ONLY: the SAME selected x orbit, rows0..31.
Every numerical command is confined to ONE row. In particular there is no
495-row universal decision, no new orbit search, and no class-size claim. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock00
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 :=
  ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩

private theorem row_image_0 (p : Fin 12) :
    (rows 0).val p = rowForward 0 p := by
  calc
    (rows 0).val p = rowPoint 0 p := (rowPoint_eq 0 p).symm
    _ = rowForward 0 p := by fin_cases p <;> decide +kernel

private theorem transition_check_0 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 0) (generatorPermutation s p) =
      generatorPermutation s (rowForward 0 p) := by
  decide +kernel

private theorem code_encoding_0 :
    code 0 = ∑ p : Fin 12, (rowForward 0 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_0 : code 0 < code 1 := by
  decide +kernel

private theorem row_image_1 (p : Fin 12) :
    (rows 1).val p = rowForward 1 p := by
  calc
    (rows 1).val p = rowPoint 1 p := (rowPoint_eq 1 p).symm
    _ = rowForward 1 p := by fin_cases p <;> decide +kernel

private theorem transition_check_1 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 1) (generatorPermutation s p) =
      generatorPermutation s (rowForward 1 p) := by
  decide +kernel

private theorem code_encoding_1 :
    code 1 = ∑ p : Fin 12, (rowForward 1 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_1 : code 1 < code 2 := by
  decide +kernel

private theorem row_image_2 (p : Fin 12) :
    (rows 2).val p = rowForward 2 p := by
  calc
    (rows 2).val p = rowPoint 2 p := (rowPoint_eq 2 p).symm
    _ = rowForward 2 p := by fin_cases p <;> decide +kernel

private theorem transition_check_2 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 2) (generatorPermutation s p) =
      generatorPermutation s (rowForward 2 p) := by
  decide +kernel

private theorem code_encoding_2 :
    code 2 = ∑ p : Fin 12, (rowForward 2 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_2 : code 2 < code 3 := by
  decide +kernel

private theorem row_image_3 (p : Fin 12) :
    (rows 3).val p = rowForward 3 p := by
  calc
    (rows 3).val p = rowPoint 3 p := (rowPoint_eq 3 p).symm
    _ = rowForward 3 p := by fin_cases p <;> decide +kernel

private theorem transition_check_3 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 3) (generatorPermutation s p) =
      generatorPermutation s (rowForward 3 p) := by
  decide +kernel

private theorem code_encoding_3 :
    code 3 = ∑ p : Fin 12, (rowForward 3 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_3 : code 3 < code 4 := by
  decide +kernel

private theorem row_image_4 (p : Fin 12) :
    (rows 4).val p = rowForward 4 p := by
  calc
    (rows 4).val p = rowPoint 4 p := (rowPoint_eq 4 p).symm
    _ = rowForward 4 p := by fin_cases p <;> decide +kernel

private theorem transition_check_4 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 4) (generatorPermutation s p) =
      generatorPermutation s (rowForward 4 p) := by
  decide +kernel

private theorem code_encoding_4 :
    code 4 = ∑ p : Fin 12, (rowForward 4 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_4 : code 4 < code 5 := by
  decide +kernel

private theorem row_image_5 (p : Fin 12) :
    (rows 5).val p = rowForward 5 p := by
  calc
    (rows 5).val p = rowPoint 5 p := (rowPoint_eq 5 p).symm
    _ = rowForward 5 p := by fin_cases p <;> decide +kernel

private theorem transition_check_5 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 5) (generatorPermutation s p) =
      generatorPermutation s (rowForward 5 p) := by
  decide +kernel

private theorem code_encoding_5 :
    code 5 = ∑ p : Fin 12, (rowForward 5 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_5 : code 5 < code 6 := by
  decide +kernel

private theorem row_image_6 (p : Fin 12) :
    (rows 6).val p = rowForward 6 p := by
  calc
    (rows 6).val p = rowPoint 6 p := (rowPoint_eq 6 p).symm
    _ = rowForward 6 p := by fin_cases p <;> decide +kernel

private theorem transition_check_6 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 6) (generatorPermutation s p) =
      generatorPermutation s (rowForward 6 p) := by
  decide +kernel

private theorem code_encoding_6 :
    code 6 = ∑ p : Fin 12, (rowForward 6 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_6 : code 6 < code 7 := by
  decide +kernel

private theorem row_image_7 (p : Fin 12) :
    (rows 7).val p = rowForward 7 p := by
  calc
    (rows 7).val p = rowPoint 7 p := (rowPoint_eq 7 p).symm
    _ = rowForward 7 p := by fin_cases p <;> decide +kernel

private theorem transition_check_7 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 7) (generatorPermutation s p) =
      generatorPermutation s (rowForward 7 p) := by
  decide +kernel

private theorem code_encoding_7 :
    code 7 = ∑ p : Fin 12, (rowForward 7 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_7 : code 7 < code 8 := by
  decide +kernel

private theorem row_image_8 (p : Fin 12) :
    (rows 8).val p = rowForward 8 p := by
  calc
    (rows 8).val p = rowPoint 8 p := (rowPoint_eq 8 p).symm
    _ = rowForward 8 p := by fin_cases p <;> decide +kernel

private theorem transition_check_8 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 8) (generatorPermutation s p) =
      generatorPermutation s (rowForward 8 p) := by
  decide +kernel

private theorem code_encoding_8 :
    code 8 = ∑ p : Fin 12, (rowForward 8 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_8 : code 8 < code 9 := by
  decide +kernel

private theorem row_image_9 (p : Fin 12) :
    (rows 9).val p = rowForward 9 p := by
  calc
    (rows 9).val p = rowPoint 9 p := (rowPoint_eq 9 p).symm
    _ = rowForward 9 p := by fin_cases p <;> decide +kernel

private theorem transition_check_9 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 9) (generatorPermutation s p) =
      generatorPermutation s (rowForward 9 p) := by
  decide +kernel

private theorem code_encoding_9 :
    code 9 = ∑ p : Fin 12, (rowForward 9 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_9 : code 9 < code 10 := by
  decide +kernel

private theorem row_image_10 (p : Fin 12) :
    (rows 10).val p = rowForward 10 p := by
  calc
    (rows 10).val p = rowPoint 10 p := (rowPoint_eq 10 p).symm
    _ = rowForward 10 p := by fin_cases p <;> decide +kernel

private theorem transition_check_10 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 10) (generatorPermutation s p) =
      generatorPermutation s (rowForward 10 p) := by
  decide +kernel

private theorem code_encoding_10 :
    code 10 = ∑ p : Fin 12, (rowForward 10 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_10 : code 10 < code 11 := by
  decide +kernel

private theorem row_image_11 (p : Fin 12) :
    (rows 11).val p = rowForward 11 p := by
  calc
    (rows 11).val p = rowPoint 11 p := (rowPoint_eq 11 p).symm
    _ = rowForward 11 p := by fin_cases p <;> decide +kernel

private theorem transition_check_11 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 11) (generatorPermutation s p) =
      generatorPermutation s (rowForward 11 p) := by
  decide +kernel

private theorem code_encoding_11 :
    code 11 = ∑ p : Fin 12, (rowForward 11 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_11 : code 11 < code 12 := by
  decide +kernel

private theorem row_image_12 (p : Fin 12) :
    (rows 12).val p = rowForward 12 p := by
  calc
    (rows 12).val p = rowPoint 12 p := (rowPoint_eq 12 p).symm
    _ = rowForward 12 p := by fin_cases p <;> decide +kernel

private theorem transition_check_12 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 12) (generatorPermutation s p) =
      generatorPermutation s (rowForward 12 p) := by
  decide +kernel

private theorem code_encoding_12 :
    code 12 = ∑ p : Fin 12, (rowForward 12 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_12 : code 12 < code 13 := by
  decide +kernel

private theorem row_image_13 (p : Fin 12) :
    (rows 13).val p = rowForward 13 p := by
  calc
    (rows 13).val p = rowPoint 13 p := (rowPoint_eq 13 p).symm
    _ = rowForward 13 p := by fin_cases p <;> decide +kernel

private theorem transition_check_13 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 13) (generatorPermutation s p) =
      generatorPermutation s (rowForward 13 p) := by
  decide +kernel

private theorem code_encoding_13 :
    code 13 = ∑ p : Fin 12, (rowForward 13 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_13 : code 13 < code 14 := by
  decide +kernel

private theorem row_image_14 (p : Fin 12) :
    (rows 14).val p = rowForward 14 p := by
  calc
    (rows 14).val p = rowPoint 14 p := (rowPoint_eq 14 p).symm
    _ = rowForward 14 p := by fin_cases p <;> decide +kernel

private theorem transition_check_14 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 14) (generatorPermutation s p) =
      generatorPermutation s (rowForward 14 p) := by
  decide +kernel

private theorem code_encoding_14 :
    code 14 = ∑ p : Fin 12, (rowForward 14 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_14 : code 14 < code 15 := by
  decide +kernel

private theorem row_image_15 (p : Fin 12) :
    (rows 15).val p = rowForward 15 p := by
  calc
    (rows 15).val p = rowPoint 15 p := (rowPoint_eq 15 p).symm
    _ = rowForward 15 p := by fin_cases p <;> decide +kernel

private theorem transition_check_15 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 15) (generatorPermutation s p) =
      generatorPermutation s (rowForward 15 p) := by
  decide +kernel

private theorem code_encoding_15 :
    code 15 = ∑ p : Fin 12, (rowForward 15 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_15 : code 15 < code 16 := by
  decide +kernel

private theorem row_image_16 (p : Fin 12) :
    (rows 16).val p = rowForward 16 p := by
  calc
    (rows 16).val p = rowPoint 16 p := (rowPoint_eq 16 p).symm
    _ = rowForward 16 p := by fin_cases p <;> decide +kernel

private theorem transition_check_16 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 16) (generatorPermutation s p) =
      generatorPermutation s (rowForward 16 p) := by
  decide +kernel

private theorem code_encoding_16 :
    code 16 = ∑ p : Fin 12, (rowForward 16 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_16 : code 16 < code 17 := by
  decide +kernel

private theorem row_image_17 (p : Fin 12) :
    (rows 17).val p = rowForward 17 p := by
  calc
    (rows 17).val p = rowPoint 17 p := (rowPoint_eq 17 p).symm
    _ = rowForward 17 p := by fin_cases p <;> decide +kernel

private theorem transition_check_17 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 17) (generatorPermutation s p) =
      generatorPermutation s (rowForward 17 p) := by
  decide +kernel

private theorem code_encoding_17 :
    code 17 = ∑ p : Fin 12, (rowForward 17 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_17 : code 17 < code 18 := by
  decide +kernel

private theorem row_image_18 (p : Fin 12) :
    (rows 18).val p = rowForward 18 p := by
  calc
    (rows 18).val p = rowPoint 18 p := (rowPoint_eq 18 p).symm
    _ = rowForward 18 p := by fin_cases p <;> decide +kernel

private theorem transition_check_18 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 18) (generatorPermutation s p) =
      generatorPermutation s (rowForward 18 p) := by
  decide +kernel

private theorem code_encoding_18 :
    code 18 = ∑ p : Fin 12, (rowForward 18 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_18 : code 18 < code 19 := by
  decide +kernel

private theorem row_image_19 (p : Fin 12) :
    (rows 19).val p = rowForward 19 p := by
  calc
    (rows 19).val p = rowPoint 19 p := (rowPoint_eq 19 p).symm
    _ = rowForward 19 p := by fin_cases p <;> decide +kernel

private theorem transition_check_19 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 19) (generatorPermutation s p) =
      generatorPermutation s (rowForward 19 p) := by
  decide +kernel

private theorem code_encoding_19 :
    code 19 = ∑ p : Fin 12, (rowForward 19 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_19 : code 19 < code 20 := by
  decide +kernel

private theorem row_image_20 (p : Fin 12) :
    (rows 20).val p = rowForward 20 p := by
  calc
    (rows 20).val p = rowPoint 20 p := (rowPoint_eq 20 p).symm
    _ = rowForward 20 p := by fin_cases p <;> decide +kernel

private theorem transition_check_20 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 20) (generatorPermutation s p) =
      generatorPermutation s (rowForward 20 p) := by
  decide +kernel

private theorem code_encoding_20 :
    code 20 = ∑ p : Fin 12, (rowForward 20 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_20 : code 20 < code 21 := by
  decide +kernel

private theorem row_image_21 (p : Fin 12) :
    (rows 21).val p = rowForward 21 p := by
  calc
    (rows 21).val p = rowPoint 21 p := (rowPoint_eq 21 p).symm
    _ = rowForward 21 p := by fin_cases p <;> decide +kernel

private theorem transition_check_21 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 21) (generatorPermutation s p) =
      generatorPermutation s (rowForward 21 p) := by
  decide +kernel

private theorem code_encoding_21 :
    code 21 = ∑ p : Fin 12, (rowForward 21 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_21 : code 21 < code 22 := by
  decide +kernel

private theorem row_image_22 (p : Fin 12) :
    (rows 22).val p = rowForward 22 p := by
  calc
    (rows 22).val p = rowPoint 22 p := (rowPoint_eq 22 p).symm
    _ = rowForward 22 p := by fin_cases p <;> decide +kernel

private theorem transition_check_22 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 22) (generatorPermutation s p) =
      generatorPermutation s (rowForward 22 p) := by
  decide +kernel

private theorem code_encoding_22 :
    code 22 = ∑ p : Fin 12, (rowForward 22 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_22 : code 22 < code 23 := by
  decide +kernel

private theorem row_image_23 (p : Fin 12) :
    (rows 23).val p = rowForward 23 p := by
  calc
    (rows 23).val p = rowPoint 23 p := (rowPoint_eq 23 p).symm
    _ = rowForward 23 p := by fin_cases p <;> decide +kernel

private theorem transition_check_23 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 23) (generatorPermutation s p) =
      generatorPermutation s (rowForward 23 p) := by
  decide +kernel

private theorem code_encoding_23 :
    code 23 = ∑ p : Fin 12, (rowForward 23 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_23 : code 23 < code 24 := by
  decide +kernel

private theorem row_image_24 (p : Fin 12) :
    (rows 24).val p = rowForward 24 p := by
  calc
    (rows 24).val p = rowPoint 24 p := (rowPoint_eq 24 p).symm
    _ = rowForward 24 p := by fin_cases p <;> decide +kernel

private theorem transition_check_24 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 24) (generatorPermutation s p) =
      generatorPermutation s (rowForward 24 p) := by
  decide +kernel

private theorem code_encoding_24 :
    code 24 = ∑ p : Fin 12, (rowForward 24 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_24 : code 24 < code 25 := by
  decide +kernel

private theorem row_image_25 (p : Fin 12) :
    (rows 25).val p = rowForward 25 p := by
  calc
    (rows 25).val p = rowPoint 25 p := (rowPoint_eq 25 p).symm
    _ = rowForward 25 p := by fin_cases p <;> decide +kernel

private theorem transition_check_25 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 25) (generatorPermutation s p) =
      generatorPermutation s (rowForward 25 p) := by
  decide +kernel

private theorem code_encoding_25 :
    code 25 = ∑ p : Fin 12, (rowForward 25 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_25 : code 25 < code 26 := by
  decide +kernel

private theorem row_image_26 (p : Fin 12) :
    (rows 26).val p = rowForward 26 p := by
  calc
    (rows 26).val p = rowPoint 26 p := (rowPoint_eq 26 p).symm
    _ = rowForward 26 p := by fin_cases p <;> decide +kernel

private theorem transition_check_26 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 26) (generatorPermutation s p) =
      generatorPermutation s (rowForward 26 p) := by
  decide +kernel

private theorem code_encoding_26 :
    code 26 = ∑ p : Fin 12, (rowForward 26 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_26 : code 26 < code 27 := by
  decide +kernel

private theorem row_image_27 (p : Fin 12) :
    (rows 27).val p = rowForward 27 p := by
  calc
    (rows 27).val p = rowPoint 27 p := (rowPoint_eq 27 p).symm
    _ = rowForward 27 p := by fin_cases p <;> decide +kernel

private theorem transition_check_27 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 27) (generatorPermutation s p) =
      generatorPermutation s (rowForward 27 p) := by
  decide +kernel

private theorem code_encoding_27 :
    code 27 = ∑ p : Fin 12, (rowForward 27 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_27 : code 27 < code 28 := by
  decide +kernel

private theorem row_image_28 (p : Fin 12) :
    (rows 28).val p = rowForward 28 p := by
  calc
    (rows 28).val p = rowPoint 28 p := (rowPoint_eq 28 p).symm
    _ = rowForward 28 p := by fin_cases p <;> decide +kernel

private theorem transition_check_28 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 28) (generatorPermutation s p) =
      generatorPermutation s (rowForward 28 p) := by
  decide +kernel

private theorem code_encoding_28 :
    code 28 = ∑ p : Fin 12, (rowForward 28 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_28 : code 28 < code 29 := by
  decide +kernel

private theorem row_image_29 (p : Fin 12) :
    (rows 29).val p = rowForward 29 p := by
  calc
    (rows 29).val p = rowPoint 29 p := (rowPoint_eq 29 p).symm
    _ = rowForward 29 p := by fin_cases p <;> decide +kernel

private theorem transition_check_29 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 29) (generatorPermutation s p) =
      generatorPermutation s (rowForward 29 p) := by
  decide +kernel

private theorem code_encoding_29 :
    code 29 = ∑ p : Fin 12, (rowForward 29 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_29 : code 29 < code 30 := by
  decide +kernel

private theorem row_image_30 (p : Fin 12) :
    (rows 30).val p = rowForward 30 p := by
  calc
    (rows 30).val p = rowPoint 30 p := (rowPoint_eq 30 p).symm
    _ = rowForward 30 p := by fin_cases p <;> decide +kernel

private theorem transition_check_30 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 30) (generatorPermutation s p) =
      generatorPermutation s (rowForward 30 p) := by
  decide +kernel

private theorem code_encoding_30 :
    code 30 = ∑ p : Fin 12, (rowForward 30 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_30 : code 30 < code 31 := by
  decide +kernel

private theorem row_image_31 (p : Fin 12) :
    (rows 31).val p = rowForward 31 p := by
  calc
    (rows 31).val p = rowPoint 31 p := (rowPoint_eq 31 p).symm
    _ = rowForward 31 p := by fin_cases p <;> decide +kernel

private theorem transition_check_31 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 31) (generatorPermutation s p) =
      generatorPermutation s (rowForward 31 p) := by
  decide +kernel

private theorem code_encoding_31 :
    code 31 = ∑ p : Fin 12, (rowForward 31 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_31 : code 31 < code 32 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (0 : Fin 495) from rfl))
      (row_image_0 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (1 : Fin 495) from rfl))
      (row_image_1 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (2 : Fin 495) from rfl))
      (row_image_2 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (3 : Fin 495) from rfl))
      (row_image_3 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (4 : Fin 495) from rfl))
      (row_image_4 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (5 : Fin 495) from rfl))
      (row_image_5 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (6 : Fin 495) from rfl))
      (row_image_6 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (7 : Fin 495) from rfl))
      (row_image_7 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (8 : Fin 495) from rfl))
      (row_image_8 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (9 : Fin 495) from rfl))
      (row_image_9 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (10 : Fin 495) from rfl))
      (row_image_10 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (11 : Fin 495) from rfl))
      (row_image_11 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (12 : Fin 495) from rfl))
      (row_image_12 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (13 : Fin 495) from rfl))
      (row_image_13 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (14 : Fin 495) from rfl))
      (row_image_14 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (15 : Fin 495) from rfl))
      (row_image_15 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (16 : Fin 495) from rfl))
      (row_image_16 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (17 : Fin 495) from rfl))
      (row_image_17 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (18 : Fin 495) from rfl))
      (row_image_18 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (19 : Fin 495) from rfl))
      (row_image_19 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (20 : Fin 495) from rfl))
      (row_image_20 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (21 : Fin 495) from rfl))
      (row_image_21 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (22 : Fin 495) from rfl))
      (row_image_22 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (23 : Fin 495) from rfl))
      (row_image_23 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (24 : Fin 495) from rfl))
      (row_image_24 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (25 : Fin 495) from rfl))
      (row_image_25 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (26 : Fin 495) from rfl))
      (row_image_26 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (27 : Fin 495) from rfl))
      (row_image_27 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (28 : Fin 495) from rfl))
      (row_image_28 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (29 : Fin 495) from rfl))
      (row_image_29 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (30 : Fin 495) from rfl))
      (row_image_30 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (31 : Fin 495) from rfl))
      (row_image_31 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i
  · exact transition_check_0 s p
  · exact transition_check_1 s p
  · exact transition_check_2 s p
  · exact transition_check_3 s p
  · exact transition_check_4 s p
  · exact transition_check_5 s p
  · exact transition_check_6 s p
  · exact transition_check_7 s p
  · exact transition_check_8 s p
  · exact transition_check_9 s p
  · exact transition_check_10 s p
  · exact transition_check_11 s p
  · exact transition_check_12 s p
  · exact transition_check_13 s p
  · exact transition_check_14 s p
  · exact transition_check_15 s p
  · exact transition_check_16 s p
  · exact transition_check_17 s p
  · exact transition_check_18 s p
  · exact transition_check_19 s p
  · exact transition_check_20 s p
  · exact transition_check_21 s p
  · exact transition_check_22 s p
  · exact transition_check_23 s p
  · exact transition_check_24 s p
  · exact transition_check_25 s p
  · exact transition_check_26 s p
  · exact transition_check_27 s p
  · exact transition_check_28 s p
  · exact transition_check_29 s p
  · exact transition_check_30 s p
  · exact transition_check_31 s p

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i
  · exact code_encoding_0
  · exact code_encoding_1
  · exact code_encoding_2
  · exact code_encoding_3
  · exact code_encoding_4
  · exact code_encoding_5
  · exact code_encoding_6
  · exact code_encoding_7
  · exact code_encoding_8
  · exact code_encoding_9
  · exact code_encoding_10
  · exact code_encoding_11
  · exact code_encoding_12
  · exact code_encoding_13
  · exact code_encoding_14
  · exact code_encoding_15
  · exact code_encoding_16
  · exact code_encoding_17
  · exact code_encoding_18
  · exact code_encoding_19
  · exact code_encoding_20
  · exact code_encoding_21
  · exact code_encoding_22
  · exact code_encoding_23
  · exact code_encoding_24
  · exact code_encoding_25
  · exact code_encoding_26
  · exact code_encoding_27
  · exact code_encoding_28
  · exact code_encoding_29
  · exact code_encoding_30
  · exact code_encoding_31

theorem code_adjacent (i : Fin 32) :
    code (blockIndex i) < code ⟨i.val+1,Nat.lt_trans (Nat.succ_lt_succ i.isLt) (by decide)⟩ := by
  fin_cases i
  · exact code_adjacent_0
  · exact code_adjacent_1
  · exact code_adjacent_2
  · exact code_adjacent_3
  · exact code_adjacent_4
  · exact code_adjacent_5
  · exact code_adjacent_6
  · exact code_adjacent_7
  · exact code_adjacent_8
  · exact code_adjacent_9
  · exact code_adjacent_10
  · exact code_adjacent_11
  · exact code_adjacent_12
  · exact code_adjacent_13
  · exact code_adjacent_14
  · exact code_adjacent_15
  · exact code_adjacent_16
  · exact code_adjacent_17
  · exact code_adjacent_18
  · exact code_adjacent_19
  · exact code_adjacent_20
  · exact code_adjacent_21
  · exact code_adjacent_22
  · exact code_adjacent_23
  · exact code_adjacent_24
  · exact code_adjacent_25
  · exact code_adjacent_26
  · exact code_adjacent_27
  · exact code_adjacent_28
  · exact code_adjacent_29
  · exact code_adjacent_30
  · exact code_adjacent_31

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock00

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows32..63.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock01
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨32+i.val,by omega⟩

private theorem row_image_32 (p : Fin 12) :
    (rows 32).val p = rowForward 32 p := by
  calc
    (rows 32).val p = rowPoint 32 p := (rowPoint_eq 32 p).symm
    _ = rowForward 32 p := by fin_cases p <;> decide +kernel

private theorem transition_check_32 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 32) (generatorPermutation s p) =
      generatorPermutation s (rowForward 32 p) := by
  decide +kernel

private theorem code_encoding_32 :
    code 32 = ∑ p : Fin 12, (rowForward 32 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_32 : code 32 < code 33 := by
  decide +kernel

private theorem row_image_33 (p : Fin 12) :
    (rows 33).val p = rowForward 33 p := by
  calc
    (rows 33).val p = rowPoint 33 p := (rowPoint_eq 33 p).symm
    _ = rowForward 33 p := by fin_cases p <;> decide +kernel

private theorem transition_check_33 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 33) (generatorPermutation s p) =
      generatorPermutation s (rowForward 33 p) := by
  decide +kernel

private theorem code_encoding_33 :
    code 33 = ∑ p : Fin 12, (rowForward 33 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_33 : code 33 < code 34 := by
  decide +kernel

private theorem row_image_34 (p : Fin 12) :
    (rows 34).val p = rowForward 34 p := by
  calc
    (rows 34).val p = rowPoint 34 p := (rowPoint_eq 34 p).symm
    _ = rowForward 34 p := by fin_cases p <;> decide +kernel

private theorem transition_check_34 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 34) (generatorPermutation s p) =
      generatorPermutation s (rowForward 34 p) := by
  decide +kernel

private theorem code_encoding_34 :
    code 34 = ∑ p : Fin 12, (rowForward 34 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_34 : code 34 < code 35 := by
  decide +kernel

private theorem row_image_35 (p : Fin 12) :
    (rows 35).val p = rowForward 35 p := by
  calc
    (rows 35).val p = rowPoint 35 p := (rowPoint_eq 35 p).symm
    _ = rowForward 35 p := by fin_cases p <;> decide +kernel

private theorem transition_check_35 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 35) (generatorPermutation s p) =
      generatorPermutation s (rowForward 35 p) := by
  decide +kernel

private theorem code_encoding_35 :
    code 35 = ∑ p : Fin 12, (rowForward 35 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_35 : code 35 < code 36 := by
  decide +kernel

private theorem row_image_36 (p : Fin 12) :
    (rows 36).val p = rowForward 36 p := by
  calc
    (rows 36).val p = rowPoint 36 p := (rowPoint_eq 36 p).symm
    _ = rowForward 36 p := by fin_cases p <;> decide +kernel

private theorem transition_check_36 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 36) (generatorPermutation s p) =
      generatorPermutation s (rowForward 36 p) := by
  decide +kernel

private theorem code_encoding_36 :
    code 36 = ∑ p : Fin 12, (rowForward 36 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_36 : code 36 < code 37 := by
  decide +kernel

private theorem row_image_37 (p : Fin 12) :
    (rows 37).val p = rowForward 37 p := by
  calc
    (rows 37).val p = rowPoint 37 p := (rowPoint_eq 37 p).symm
    _ = rowForward 37 p := by fin_cases p <;> decide +kernel

private theorem transition_check_37 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 37) (generatorPermutation s p) =
      generatorPermutation s (rowForward 37 p) := by
  decide +kernel

private theorem code_encoding_37 :
    code 37 = ∑ p : Fin 12, (rowForward 37 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_37 : code 37 < code 38 := by
  decide +kernel

private theorem row_image_38 (p : Fin 12) :
    (rows 38).val p = rowForward 38 p := by
  calc
    (rows 38).val p = rowPoint 38 p := (rowPoint_eq 38 p).symm
    _ = rowForward 38 p := by fin_cases p <;> decide +kernel

private theorem transition_check_38 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 38) (generatorPermutation s p) =
      generatorPermutation s (rowForward 38 p) := by
  decide +kernel

private theorem code_encoding_38 :
    code 38 = ∑ p : Fin 12, (rowForward 38 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_38 : code 38 < code 39 := by
  decide +kernel

private theorem row_image_39 (p : Fin 12) :
    (rows 39).val p = rowForward 39 p := by
  calc
    (rows 39).val p = rowPoint 39 p := (rowPoint_eq 39 p).symm
    _ = rowForward 39 p := by fin_cases p <;> decide +kernel

private theorem transition_check_39 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 39) (generatorPermutation s p) =
      generatorPermutation s (rowForward 39 p) := by
  decide +kernel

private theorem code_encoding_39 :
    code 39 = ∑ p : Fin 12, (rowForward 39 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_39 : code 39 < code 40 := by
  decide +kernel

private theorem row_image_40 (p : Fin 12) :
    (rows 40).val p = rowForward 40 p := by
  calc
    (rows 40).val p = rowPoint 40 p := (rowPoint_eq 40 p).symm
    _ = rowForward 40 p := by fin_cases p <;> decide +kernel

private theorem transition_check_40 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 40) (generatorPermutation s p) =
      generatorPermutation s (rowForward 40 p) := by
  decide +kernel

private theorem code_encoding_40 :
    code 40 = ∑ p : Fin 12, (rowForward 40 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_40 : code 40 < code 41 := by
  decide +kernel

private theorem row_image_41 (p : Fin 12) :
    (rows 41).val p = rowForward 41 p := by
  calc
    (rows 41).val p = rowPoint 41 p := (rowPoint_eq 41 p).symm
    _ = rowForward 41 p := by fin_cases p <;> decide +kernel

private theorem transition_check_41 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 41) (generatorPermutation s p) =
      generatorPermutation s (rowForward 41 p) := by
  decide +kernel

private theorem code_encoding_41 :
    code 41 = ∑ p : Fin 12, (rowForward 41 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_41 : code 41 < code 42 := by
  decide +kernel

private theorem row_image_42 (p : Fin 12) :
    (rows 42).val p = rowForward 42 p := by
  calc
    (rows 42).val p = rowPoint 42 p := (rowPoint_eq 42 p).symm
    _ = rowForward 42 p := by fin_cases p <;> decide +kernel

private theorem transition_check_42 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 42) (generatorPermutation s p) =
      generatorPermutation s (rowForward 42 p) := by
  decide +kernel

private theorem code_encoding_42 :
    code 42 = ∑ p : Fin 12, (rowForward 42 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_42 : code 42 < code 43 := by
  decide +kernel

private theorem row_image_43 (p : Fin 12) :
    (rows 43).val p = rowForward 43 p := by
  calc
    (rows 43).val p = rowPoint 43 p := (rowPoint_eq 43 p).symm
    _ = rowForward 43 p := by fin_cases p <;> decide +kernel

private theorem transition_check_43 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 43) (generatorPermutation s p) =
      generatorPermutation s (rowForward 43 p) := by
  decide +kernel

private theorem code_encoding_43 :
    code 43 = ∑ p : Fin 12, (rowForward 43 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_43 : code 43 < code 44 := by
  decide +kernel

private theorem row_image_44 (p : Fin 12) :
    (rows 44).val p = rowForward 44 p := by
  calc
    (rows 44).val p = rowPoint 44 p := (rowPoint_eq 44 p).symm
    _ = rowForward 44 p := by fin_cases p <;> decide +kernel

private theorem transition_check_44 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 44) (generatorPermutation s p) =
      generatorPermutation s (rowForward 44 p) := by
  decide +kernel

private theorem code_encoding_44 :
    code 44 = ∑ p : Fin 12, (rowForward 44 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_44 : code 44 < code 45 := by
  decide +kernel

private theorem row_image_45 (p : Fin 12) :
    (rows 45).val p = rowForward 45 p := by
  calc
    (rows 45).val p = rowPoint 45 p := (rowPoint_eq 45 p).symm
    _ = rowForward 45 p := by fin_cases p <;> decide +kernel

private theorem transition_check_45 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 45) (generatorPermutation s p) =
      generatorPermutation s (rowForward 45 p) := by
  decide +kernel

private theorem code_encoding_45 :
    code 45 = ∑ p : Fin 12, (rowForward 45 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_45 : code 45 < code 46 := by
  decide +kernel

private theorem row_image_46 (p : Fin 12) :
    (rows 46).val p = rowForward 46 p := by
  calc
    (rows 46).val p = rowPoint 46 p := (rowPoint_eq 46 p).symm
    _ = rowForward 46 p := by fin_cases p <;> decide +kernel

private theorem transition_check_46 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 46) (generatorPermutation s p) =
      generatorPermutation s (rowForward 46 p) := by
  decide +kernel

private theorem code_encoding_46 :
    code 46 = ∑ p : Fin 12, (rowForward 46 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_46 : code 46 < code 47 := by
  decide +kernel

private theorem row_image_47 (p : Fin 12) :
    (rows 47).val p = rowForward 47 p := by
  calc
    (rows 47).val p = rowPoint 47 p := (rowPoint_eq 47 p).symm
    _ = rowForward 47 p := by fin_cases p <;> decide +kernel

private theorem transition_check_47 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 47) (generatorPermutation s p) =
      generatorPermutation s (rowForward 47 p) := by
  decide +kernel

private theorem code_encoding_47 :
    code 47 = ∑ p : Fin 12, (rowForward 47 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_47 : code 47 < code 48 := by
  decide +kernel

private theorem row_image_48 (p : Fin 12) :
    (rows 48).val p = rowForward 48 p := by
  calc
    (rows 48).val p = rowPoint 48 p := (rowPoint_eq 48 p).symm
    _ = rowForward 48 p := by fin_cases p <;> decide +kernel

private theorem transition_check_48 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 48) (generatorPermutation s p) =
      generatorPermutation s (rowForward 48 p) := by
  decide +kernel

private theorem code_encoding_48 :
    code 48 = ∑ p : Fin 12, (rowForward 48 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_48 : code 48 < code 49 := by
  decide +kernel

private theorem row_image_49 (p : Fin 12) :
    (rows 49).val p = rowForward 49 p := by
  calc
    (rows 49).val p = rowPoint 49 p := (rowPoint_eq 49 p).symm
    _ = rowForward 49 p := by fin_cases p <;> decide +kernel

private theorem transition_check_49 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 49) (generatorPermutation s p) =
      generatorPermutation s (rowForward 49 p) := by
  decide +kernel

private theorem code_encoding_49 :
    code 49 = ∑ p : Fin 12, (rowForward 49 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_49 : code 49 < code 50 := by
  decide +kernel

private theorem row_image_50 (p : Fin 12) :
    (rows 50).val p = rowForward 50 p := by
  calc
    (rows 50).val p = rowPoint 50 p := (rowPoint_eq 50 p).symm
    _ = rowForward 50 p := by fin_cases p <;> decide +kernel

private theorem transition_check_50 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 50) (generatorPermutation s p) =
      generatorPermutation s (rowForward 50 p) := by
  decide +kernel

private theorem code_encoding_50 :
    code 50 = ∑ p : Fin 12, (rowForward 50 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_50 : code 50 < code 51 := by
  decide +kernel

private theorem row_image_51 (p : Fin 12) :
    (rows 51).val p = rowForward 51 p := by
  calc
    (rows 51).val p = rowPoint 51 p := (rowPoint_eq 51 p).symm
    _ = rowForward 51 p := by fin_cases p <;> decide +kernel

private theorem transition_check_51 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 51) (generatorPermutation s p) =
      generatorPermutation s (rowForward 51 p) := by
  decide +kernel

private theorem code_encoding_51 :
    code 51 = ∑ p : Fin 12, (rowForward 51 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_51 : code 51 < code 52 := by
  decide +kernel

private theorem row_image_52 (p : Fin 12) :
    (rows 52).val p = rowForward 52 p := by
  calc
    (rows 52).val p = rowPoint 52 p := (rowPoint_eq 52 p).symm
    _ = rowForward 52 p := by fin_cases p <;> decide +kernel

private theorem transition_check_52 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 52) (generatorPermutation s p) =
      generatorPermutation s (rowForward 52 p) := by
  decide +kernel

private theorem code_encoding_52 :
    code 52 = ∑ p : Fin 12, (rowForward 52 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_52 : code 52 < code 53 := by
  decide +kernel

private theorem row_image_53 (p : Fin 12) :
    (rows 53).val p = rowForward 53 p := by
  calc
    (rows 53).val p = rowPoint 53 p := (rowPoint_eq 53 p).symm
    _ = rowForward 53 p := by fin_cases p <;> decide +kernel

private theorem transition_check_53 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 53) (generatorPermutation s p) =
      generatorPermutation s (rowForward 53 p) := by
  decide +kernel

private theorem code_encoding_53 :
    code 53 = ∑ p : Fin 12, (rowForward 53 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_53 : code 53 < code 54 := by
  decide +kernel

private theorem row_image_54 (p : Fin 12) :
    (rows 54).val p = rowForward 54 p := by
  calc
    (rows 54).val p = rowPoint 54 p := (rowPoint_eq 54 p).symm
    _ = rowForward 54 p := by fin_cases p <;> decide +kernel

private theorem transition_check_54 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 54) (generatorPermutation s p) =
      generatorPermutation s (rowForward 54 p) := by
  decide +kernel

private theorem code_encoding_54 :
    code 54 = ∑ p : Fin 12, (rowForward 54 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_54 : code 54 < code 55 := by
  decide +kernel

private theorem row_image_55 (p : Fin 12) :
    (rows 55).val p = rowForward 55 p := by
  calc
    (rows 55).val p = rowPoint 55 p := (rowPoint_eq 55 p).symm
    _ = rowForward 55 p := by fin_cases p <;> decide +kernel

private theorem transition_check_55 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 55) (generatorPermutation s p) =
      generatorPermutation s (rowForward 55 p) := by
  decide +kernel

private theorem code_encoding_55 :
    code 55 = ∑ p : Fin 12, (rowForward 55 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_55 : code 55 < code 56 := by
  decide +kernel

private theorem row_image_56 (p : Fin 12) :
    (rows 56).val p = rowForward 56 p := by
  calc
    (rows 56).val p = rowPoint 56 p := (rowPoint_eq 56 p).symm
    _ = rowForward 56 p := by fin_cases p <;> decide +kernel

private theorem transition_check_56 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 56) (generatorPermutation s p) =
      generatorPermutation s (rowForward 56 p) := by
  decide +kernel

private theorem code_encoding_56 :
    code 56 = ∑ p : Fin 12, (rowForward 56 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_56 : code 56 < code 57 := by
  decide +kernel

private theorem row_image_57 (p : Fin 12) :
    (rows 57).val p = rowForward 57 p := by
  calc
    (rows 57).val p = rowPoint 57 p := (rowPoint_eq 57 p).symm
    _ = rowForward 57 p := by fin_cases p <;> decide +kernel

private theorem transition_check_57 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 57) (generatorPermutation s p) =
      generatorPermutation s (rowForward 57 p) := by
  decide +kernel

private theorem code_encoding_57 :
    code 57 = ∑ p : Fin 12, (rowForward 57 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_57 : code 57 < code 58 := by
  decide +kernel

private theorem row_image_58 (p : Fin 12) :
    (rows 58).val p = rowForward 58 p := by
  calc
    (rows 58).val p = rowPoint 58 p := (rowPoint_eq 58 p).symm
    _ = rowForward 58 p := by fin_cases p <;> decide +kernel

private theorem transition_check_58 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 58) (generatorPermutation s p) =
      generatorPermutation s (rowForward 58 p) := by
  decide +kernel

private theorem code_encoding_58 :
    code 58 = ∑ p : Fin 12, (rowForward 58 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_58 : code 58 < code 59 := by
  decide +kernel

private theorem row_image_59 (p : Fin 12) :
    (rows 59).val p = rowForward 59 p := by
  calc
    (rows 59).val p = rowPoint 59 p := (rowPoint_eq 59 p).symm
    _ = rowForward 59 p := by fin_cases p <;> decide +kernel

private theorem transition_check_59 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 59) (generatorPermutation s p) =
      generatorPermutation s (rowForward 59 p) := by
  decide +kernel

private theorem code_encoding_59 :
    code 59 = ∑ p : Fin 12, (rowForward 59 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_59 : code 59 < code 60 := by
  decide +kernel

private theorem row_image_60 (p : Fin 12) :
    (rows 60).val p = rowForward 60 p := by
  calc
    (rows 60).val p = rowPoint 60 p := (rowPoint_eq 60 p).symm
    _ = rowForward 60 p := by fin_cases p <;> decide +kernel

private theorem transition_check_60 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 60) (generatorPermutation s p) =
      generatorPermutation s (rowForward 60 p) := by
  decide +kernel

private theorem code_encoding_60 :
    code 60 = ∑ p : Fin 12, (rowForward 60 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_60 : code 60 < code 61 := by
  decide +kernel

private theorem row_image_61 (p : Fin 12) :
    (rows 61).val p = rowForward 61 p := by
  calc
    (rows 61).val p = rowPoint 61 p := (rowPoint_eq 61 p).symm
    _ = rowForward 61 p := by fin_cases p <;> decide +kernel

private theorem transition_check_61 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 61) (generatorPermutation s p) =
      generatorPermutation s (rowForward 61 p) := by
  decide +kernel

private theorem code_encoding_61 :
    code 61 = ∑ p : Fin 12, (rowForward 61 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_61 : code 61 < code 62 := by
  decide +kernel

private theorem row_image_62 (p : Fin 12) :
    (rows 62).val p = rowForward 62 p := by
  calc
    (rows 62).val p = rowPoint 62 p := (rowPoint_eq 62 p).symm
    _ = rowForward 62 p := by fin_cases p <;> decide +kernel

private theorem transition_check_62 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 62) (generatorPermutation s p) =
      generatorPermutation s (rowForward 62 p) := by
  decide +kernel

private theorem code_encoding_62 :
    code 62 = ∑ p : Fin 12, (rowForward 62 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_62 : code 62 < code 63 := by
  decide +kernel

private theorem row_image_63 (p : Fin 12) :
    (rows 63).val p = rowForward 63 p := by
  calc
    (rows 63).val p = rowPoint 63 p := (rowPoint_eq 63 p).symm
    _ = rowForward 63 p := by fin_cases p <;> decide +kernel

private theorem transition_check_63 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 63) (generatorPermutation s p) =
      generatorPermutation s (rowForward 63 p) := by
  decide +kernel

private theorem code_encoding_63 :
    code 63 = ∑ p : Fin 12, (rowForward 63 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_63 : code 63 < code 64 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (32 : Fin 495) from rfl))
      (row_image_32 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (33 : Fin 495) from rfl))
      (row_image_33 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (34 : Fin 495) from rfl))
      (row_image_34 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (35 : Fin 495) from rfl))
      (row_image_35 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (36 : Fin 495) from rfl))
      (row_image_36 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (37 : Fin 495) from rfl))
      (row_image_37 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (38 : Fin 495) from rfl))
      (row_image_38 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (39 : Fin 495) from rfl))
      (row_image_39 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (40 : Fin 495) from rfl))
      (row_image_40 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (41 : Fin 495) from rfl))
      (row_image_41 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (42 : Fin 495) from rfl))
      (row_image_42 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (43 : Fin 495) from rfl))
      (row_image_43 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (44 : Fin 495) from rfl))
      (row_image_44 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (45 : Fin 495) from rfl))
      (row_image_45 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (46 : Fin 495) from rfl))
      (row_image_46 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (47 : Fin 495) from rfl))
      (row_image_47 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (48 : Fin 495) from rfl))
      (row_image_48 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (49 : Fin 495) from rfl))
      (row_image_49 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (50 : Fin 495) from rfl))
      (row_image_50 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (51 : Fin 495) from rfl))
      (row_image_51 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (52 : Fin 495) from rfl))
      (row_image_52 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (53 : Fin 495) from rfl))
      (row_image_53 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (54 : Fin 495) from rfl))
      (row_image_54 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (55 : Fin 495) from rfl))
      (row_image_55 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (56 : Fin 495) from rfl))
      (row_image_56 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (57 : Fin 495) from rfl))
      (row_image_57 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (58 : Fin 495) from rfl))
      (row_image_58 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (59 : Fin 495) from rfl))
      (row_image_59 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (60 : Fin 495) from rfl))
      (row_image_60 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (61 : Fin 495) from rfl))
      (row_image_61 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (62 : Fin 495) from rfl))
      (row_image_62 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (63 : Fin 495) from rfl))
      (row_image_63 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (32 : Fin 495) from rfl))
      (transition_check_32 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (33 : Fin 495) from rfl))
      (transition_check_33 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (34 : Fin 495) from rfl))
      (transition_check_34 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (35 : Fin 495) from rfl))
      (transition_check_35 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (36 : Fin 495) from rfl))
      (transition_check_36 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (37 : Fin 495) from rfl))
      (transition_check_37 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (38 : Fin 495) from rfl))
      (transition_check_38 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (39 : Fin 495) from rfl))
      (transition_check_39 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (40 : Fin 495) from rfl))
      (transition_check_40 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (41 : Fin 495) from rfl))
      (transition_check_41 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (42 : Fin 495) from rfl))
      (transition_check_42 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (43 : Fin 495) from rfl))
      (transition_check_43 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (44 : Fin 495) from rfl))
      (transition_check_44 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (45 : Fin 495) from rfl))
      (transition_check_45 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (46 : Fin 495) from rfl))
      (transition_check_46 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (47 : Fin 495) from rfl))
      (transition_check_47 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (48 : Fin 495) from rfl))
      (transition_check_48 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (49 : Fin 495) from rfl))
      (transition_check_49 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (50 : Fin 495) from rfl))
      (transition_check_50 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (51 : Fin 495) from rfl))
      (transition_check_51 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (52 : Fin 495) from rfl))
      (transition_check_52 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (53 : Fin 495) from rfl))
      (transition_check_53 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (54 : Fin 495) from rfl))
      (transition_check_54 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (55 : Fin 495) from rfl))
      (transition_check_55 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (56 : Fin 495) from rfl))
      (transition_check_56 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (57 : Fin 495) from rfl))
      (transition_check_57 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (58 : Fin 495) from rfl))
      (transition_check_58 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (59 : Fin 495) from rfl))
      (transition_check_59 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (60 : Fin 495) from rfl))
      (transition_check_60 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (61 : Fin 495) from rfl))
      (transition_check_61 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (62 : Fin 495) from rfl))
      (transition_check_62 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (63 : Fin 495) from rfl))
      (transition_check_63 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (32 : Fin 495) from rfl))
      code_encoding_32
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (33 : Fin 495) from rfl))
      code_encoding_33
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (34 : Fin 495) from rfl))
      code_encoding_34
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (35 : Fin 495) from rfl))
      code_encoding_35
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (36 : Fin 495) from rfl))
      code_encoding_36
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (37 : Fin 495) from rfl))
      code_encoding_37
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (38 : Fin 495) from rfl))
      code_encoding_38
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (39 : Fin 495) from rfl))
      code_encoding_39
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (40 : Fin 495) from rfl))
      code_encoding_40
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (41 : Fin 495) from rfl))
      code_encoding_41
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (42 : Fin 495) from rfl))
      code_encoding_42
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (43 : Fin 495) from rfl))
      code_encoding_43
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (44 : Fin 495) from rfl))
      code_encoding_44
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (45 : Fin 495) from rfl))
      code_encoding_45
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (46 : Fin 495) from rfl))
      code_encoding_46
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (47 : Fin 495) from rfl))
      code_encoding_47
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (48 : Fin 495) from rfl))
      code_encoding_48
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (49 : Fin 495) from rfl))
      code_encoding_49
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (50 : Fin 495) from rfl))
      code_encoding_50
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (51 : Fin 495) from rfl))
      code_encoding_51
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (52 : Fin 495) from rfl))
      code_encoding_52
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (53 : Fin 495) from rfl))
      code_encoding_53
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (54 : Fin 495) from rfl))
      code_encoding_54
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (55 : Fin 495) from rfl))
      code_encoding_55
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (56 : Fin 495) from rfl))
      code_encoding_56
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (57 : Fin 495) from rfl))
      code_encoding_57
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (58 : Fin 495) from rfl))
      code_encoding_58
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (59 : Fin 495) from rfl))
      code_encoding_59
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (60 : Fin 495) from rfl))
      code_encoding_60
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (61 : Fin 495) from rfl))
      code_encoding_61
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (62 : Fin 495) from rfl))
      code_encoding_62
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (63 : Fin 495) from rfl))
      code_encoding_63

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (32 : Fin 495) from rfl))
    intro h
    exact code_adjacent_32
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (33 : Fin 495) from rfl))
    intro h
    exact code_adjacent_33
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (34 : Fin 495) from rfl))
    intro h
    exact code_adjacent_34
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (35 : Fin 495) from rfl))
    intro h
    exact code_adjacent_35
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (36 : Fin 495) from rfl))
    intro h
    exact code_adjacent_36
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (37 : Fin 495) from rfl))
    intro h
    exact code_adjacent_37
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (38 : Fin 495) from rfl))
    intro h
    exact code_adjacent_38
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (39 : Fin 495) from rfl))
    intro h
    exact code_adjacent_39
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (40 : Fin 495) from rfl))
    intro h
    exact code_adjacent_40
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (41 : Fin 495) from rfl))
    intro h
    exact code_adjacent_41
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (42 : Fin 495) from rfl))
    intro h
    exact code_adjacent_42
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (43 : Fin 495) from rfl))
    intro h
    exact code_adjacent_43
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (44 : Fin 495) from rfl))
    intro h
    exact code_adjacent_44
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (45 : Fin 495) from rfl))
    intro h
    exact code_adjacent_45
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (46 : Fin 495) from rfl))
    intro h
    exact code_adjacent_46
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (47 : Fin 495) from rfl))
    intro h
    exact code_adjacent_47
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (48 : Fin 495) from rfl))
    intro h
    exact code_adjacent_48
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (49 : Fin 495) from rfl))
    intro h
    exact code_adjacent_49
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (50 : Fin 495) from rfl))
    intro h
    exact code_adjacent_50
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (51 : Fin 495) from rfl))
    intro h
    exact code_adjacent_51
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (52 : Fin 495) from rfl))
    intro h
    exact code_adjacent_52
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (53 : Fin 495) from rfl))
    intro h
    exact code_adjacent_53
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (54 : Fin 495) from rfl))
    intro h
    exact code_adjacent_54
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (55 : Fin 495) from rfl))
    intro h
    exact code_adjacent_55
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (56 : Fin 495) from rfl))
    intro h
    exact code_adjacent_56
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (57 : Fin 495) from rfl))
    intro h
    exact code_adjacent_57
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (58 : Fin 495) from rfl))
    intro h
    exact code_adjacent_58
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (59 : Fin 495) from rfl))
    intro h
    exact code_adjacent_59
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (60 : Fin 495) from rfl))
    intro h
    exact code_adjacent_60
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (61 : Fin 495) from rfl))
    intro h
    exact code_adjacent_61
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (62 : Fin 495) from rfl))
    intro h
    exact code_adjacent_62
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (63 : Fin 495) from rfl))
    intro h
    exact code_adjacent_63

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock01

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows64..95.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock02
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨64+i.val,by omega⟩

private theorem row_image_64 (p : Fin 12) :
    (rows 64).val p = rowForward 64 p := by
  calc
    (rows 64).val p = rowPoint 64 p := (rowPoint_eq 64 p).symm
    _ = rowForward 64 p := by fin_cases p <;> decide +kernel

private theorem transition_check_64 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 64) (generatorPermutation s p) =
      generatorPermutation s (rowForward 64 p) := by
  decide +kernel

private theorem code_encoding_64 :
    code 64 = ∑ p : Fin 12, (rowForward 64 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_64 : code 64 < code 65 := by
  decide +kernel

private theorem row_image_65 (p : Fin 12) :
    (rows 65).val p = rowForward 65 p := by
  calc
    (rows 65).val p = rowPoint 65 p := (rowPoint_eq 65 p).symm
    _ = rowForward 65 p := by fin_cases p <;> decide +kernel

private theorem transition_check_65 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 65) (generatorPermutation s p) =
      generatorPermutation s (rowForward 65 p) := by
  decide +kernel

private theorem code_encoding_65 :
    code 65 = ∑ p : Fin 12, (rowForward 65 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_65 : code 65 < code 66 := by
  decide +kernel

private theorem row_image_66 (p : Fin 12) :
    (rows 66).val p = rowForward 66 p := by
  calc
    (rows 66).val p = rowPoint 66 p := (rowPoint_eq 66 p).symm
    _ = rowForward 66 p := by fin_cases p <;> decide +kernel

private theorem transition_check_66 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 66) (generatorPermutation s p) =
      generatorPermutation s (rowForward 66 p) := by
  decide +kernel

private theorem code_encoding_66 :
    code 66 = ∑ p : Fin 12, (rowForward 66 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_66 : code 66 < code 67 := by
  decide +kernel

private theorem row_image_67 (p : Fin 12) :
    (rows 67).val p = rowForward 67 p := by
  calc
    (rows 67).val p = rowPoint 67 p := (rowPoint_eq 67 p).symm
    _ = rowForward 67 p := by fin_cases p <;> decide +kernel

private theorem transition_check_67 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 67) (generatorPermutation s p) =
      generatorPermutation s (rowForward 67 p) := by
  decide +kernel

private theorem code_encoding_67 :
    code 67 = ∑ p : Fin 12, (rowForward 67 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_67 : code 67 < code 68 := by
  decide +kernel

private theorem row_image_68 (p : Fin 12) :
    (rows 68).val p = rowForward 68 p := by
  calc
    (rows 68).val p = rowPoint 68 p := (rowPoint_eq 68 p).symm
    _ = rowForward 68 p := by fin_cases p <;> decide +kernel

private theorem transition_check_68 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 68) (generatorPermutation s p) =
      generatorPermutation s (rowForward 68 p) := by
  decide +kernel

private theorem code_encoding_68 :
    code 68 = ∑ p : Fin 12, (rowForward 68 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_68 : code 68 < code 69 := by
  decide +kernel

private theorem row_image_69 (p : Fin 12) :
    (rows 69).val p = rowForward 69 p := by
  calc
    (rows 69).val p = rowPoint 69 p := (rowPoint_eq 69 p).symm
    _ = rowForward 69 p := by fin_cases p <;> decide +kernel

private theorem transition_check_69 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 69) (generatorPermutation s p) =
      generatorPermutation s (rowForward 69 p) := by
  decide +kernel

private theorem code_encoding_69 :
    code 69 = ∑ p : Fin 12, (rowForward 69 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_69 : code 69 < code 70 := by
  decide +kernel

private theorem row_image_70 (p : Fin 12) :
    (rows 70).val p = rowForward 70 p := by
  calc
    (rows 70).val p = rowPoint 70 p := (rowPoint_eq 70 p).symm
    _ = rowForward 70 p := by fin_cases p <;> decide +kernel

private theorem transition_check_70 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 70) (generatorPermutation s p) =
      generatorPermutation s (rowForward 70 p) := by
  decide +kernel

private theorem code_encoding_70 :
    code 70 = ∑ p : Fin 12, (rowForward 70 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_70 : code 70 < code 71 := by
  decide +kernel

private theorem row_image_71 (p : Fin 12) :
    (rows 71).val p = rowForward 71 p := by
  calc
    (rows 71).val p = rowPoint 71 p := (rowPoint_eq 71 p).symm
    _ = rowForward 71 p := by fin_cases p <;> decide +kernel

private theorem transition_check_71 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 71) (generatorPermutation s p) =
      generatorPermutation s (rowForward 71 p) := by
  decide +kernel

private theorem code_encoding_71 :
    code 71 = ∑ p : Fin 12, (rowForward 71 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_71 : code 71 < code 72 := by
  decide +kernel

private theorem row_image_72 (p : Fin 12) :
    (rows 72).val p = rowForward 72 p := by
  calc
    (rows 72).val p = rowPoint 72 p := (rowPoint_eq 72 p).symm
    _ = rowForward 72 p := by fin_cases p <;> decide +kernel

private theorem transition_check_72 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 72) (generatorPermutation s p) =
      generatorPermutation s (rowForward 72 p) := by
  decide +kernel

private theorem code_encoding_72 :
    code 72 = ∑ p : Fin 12, (rowForward 72 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_72 : code 72 < code 73 := by
  decide +kernel

private theorem row_image_73 (p : Fin 12) :
    (rows 73).val p = rowForward 73 p := by
  calc
    (rows 73).val p = rowPoint 73 p := (rowPoint_eq 73 p).symm
    _ = rowForward 73 p := by fin_cases p <;> decide +kernel

private theorem transition_check_73 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 73) (generatorPermutation s p) =
      generatorPermutation s (rowForward 73 p) := by
  decide +kernel

private theorem code_encoding_73 :
    code 73 = ∑ p : Fin 12, (rowForward 73 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_73 : code 73 < code 74 := by
  decide +kernel

private theorem row_image_74 (p : Fin 12) :
    (rows 74).val p = rowForward 74 p := by
  calc
    (rows 74).val p = rowPoint 74 p := (rowPoint_eq 74 p).symm
    _ = rowForward 74 p := by fin_cases p <;> decide +kernel

private theorem transition_check_74 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 74) (generatorPermutation s p) =
      generatorPermutation s (rowForward 74 p) := by
  decide +kernel

private theorem code_encoding_74 :
    code 74 = ∑ p : Fin 12, (rowForward 74 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_74 : code 74 < code 75 := by
  decide +kernel

private theorem row_image_75 (p : Fin 12) :
    (rows 75).val p = rowForward 75 p := by
  calc
    (rows 75).val p = rowPoint 75 p := (rowPoint_eq 75 p).symm
    _ = rowForward 75 p := by fin_cases p <;> decide +kernel

private theorem transition_check_75 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 75) (generatorPermutation s p) =
      generatorPermutation s (rowForward 75 p) := by
  decide +kernel

private theorem code_encoding_75 :
    code 75 = ∑ p : Fin 12, (rowForward 75 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_75 : code 75 < code 76 := by
  decide +kernel

private theorem row_image_76 (p : Fin 12) :
    (rows 76).val p = rowForward 76 p := by
  calc
    (rows 76).val p = rowPoint 76 p := (rowPoint_eq 76 p).symm
    _ = rowForward 76 p := by fin_cases p <;> decide +kernel

private theorem transition_check_76 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 76) (generatorPermutation s p) =
      generatorPermutation s (rowForward 76 p) := by
  decide +kernel

private theorem code_encoding_76 :
    code 76 = ∑ p : Fin 12, (rowForward 76 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_76 : code 76 < code 77 := by
  decide +kernel

private theorem row_image_77 (p : Fin 12) :
    (rows 77).val p = rowForward 77 p := by
  calc
    (rows 77).val p = rowPoint 77 p := (rowPoint_eq 77 p).symm
    _ = rowForward 77 p := by fin_cases p <;> decide +kernel

private theorem transition_check_77 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 77) (generatorPermutation s p) =
      generatorPermutation s (rowForward 77 p) := by
  decide +kernel

private theorem code_encoding_77 :
    code 77 = ∑ p : Fin 12, (rowForward 77 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_77 : code 77 < code 78 := by
  decide +kernel

private theorem row_image_78 (p : Fin 12) :
    (rows 78).val p = rowForward 78 p := by
  calc
    (rows 78).val p = rowPoint 78 p := (rowPoint_eq 78 p).symm
    _ = rowForward 78 p := by fin_cases p <;> decide +kernel

private theorem transition_check_78 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 78) (generatorPermutation s p) =
      generatorPermutation s (rowForward 78 p) := by
  decide +kernel

private theorem code_encoding_78 :
    code 78 = ∑ p : Fin 12, (rowForward 78 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_78 : code 78 < code 79 := by
  decide +kernel

private theorem row_image_79 (p : Fin 12) :
    (rows 79).val p = rowForward 79 p := by
  calc
    (rows 79).val p = rowPoint 79 p := (rowPoint_eq 79 p).symm
    _ = rowForward 79 p := by fin_cases p <;> decide +kernel

private theorem transition_check_79 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 79) (generatorPermutation s p) =
      generatorPermutation s (rowForward 79 p) := by
  decide +kernel

private theorem code_encoding_79 :
    code 79 = ∑ p : Fin 12, (rowForward 79 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_79 : code 79 < code 80 := by
  decide +kernel

private theorem row_image_80 (p : Fin 12) :
    (rows 80).val p = rowForward 80 p := by
  calc
    (rows 80).val p = rowPoint 80 p := (rowPoint_eq 80 p).symm
    _ = rowForward 80 p := by fin_cases p <;> decide +kernel

private theorem transition_check_80 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 80) (generatorPermutation s p) =
      generatorPermutation s (rowForward 80 p) := by
  decide +kernel

private theorem code_encoding_80 :
    code 80 = ∑ p : Fin 12, (rowForward 80 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_80 : code 80 < code 81 := by
  decide +kernel

private theorem row_image_81 (p : Fin 12) :
    (rows 81).val p = rowForward 81 p := by
  calc
    (rows 81).val p = rowPoint 81 p := (rowPoint_eq 81 p).symm
    _ = rowForward 81 p := by fin_cases p <;> decide +kernel

private theorem transition_check_81 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 81) (generatorPermutation s p) =
      generatorPermutation s (rowForward 81 p) := by
  decide +kernel

private theorem code_encoding_81 :
    code 81 = ∑ p : Fin 12, (rowForward 81 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_81 : code 81 < code 82 := by
  decide +kernel

private theorem row_image_82 (p : Fin 12) :
    (rows 82).val p = rowForward 82 p := by
  calc
    (rows 82).val p = rowPoint 82 p := (rowPoint_eq 82 p).symm
    _ = rowForward 82 p := by fin_cases p <;> decide +kernel

private theorem transition_check_82 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 82) (generatorPermutation s p) =
      generatorPermutation s (rowForward 82 p) := by
  decide +kernel

private theorem code_encoding_82 :
    code 82 = ∑ p : Fin 12, (rowForward 82 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_82 : code 82 < code 83 := by
  decide +kernel

private theorem row_image_83 (p : Fin 12) :
    (rows 83).val p = rowForward 83 p := by
  calc
    (rows 83).val p = rowPoint 83 p := (rowPoint_eq 83 p).symm
    _ = rowForward 83 p := by fin_cases p <;> decide +kernel

private theorem transition_check_83 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 83) (generatorPermutation s p) =
      generatorPermutation s (rowForward 83 p) := by
  decide +kernel

private theorem code_encoding_83 :
    code 83 = ∑ p : Fin 12, (rowForward 83 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_83 : code 83 < code 84 := by
  decide +kernel

private theorem row_image_84 (p : Fin 12) :
    (rows 84).val p = rowForward 84 p := by
  calc
    (rows 84).val p = rowPoint 84 p := (rowPoint_eq 84 p).symm
    _ = rowForward 84 p := by fin_cases p <;> decide +kernel

private theorem transition_check_84 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 84) (generatorPermutation s p) =
      generatorPermutation s (rowForward 84 p) := by
  decide +kernel

private theorem code_encoding_84 :
    code 84 = ∑ p : Fin 12, (rowForward 84 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_84 : code 84 < code 85 := by
  decide +kernel

private theorem row_image_85 (p : Fin 12) :
    (rows 85).val p = rowForward 85 p := by
  calc
    (rows 85).val p = rowPoint 85 p := (rowPoint_eq 85 p).symm
    _ = rowForward 85 p := by fin_cases p <;> decide +kernel

private theorem transition_check_85 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 85) (generatorPermutation s p) =
      generatorPermutation s (rowForward 85 p) := by
  decide +kernel

private theorem code_encoding_85 :
    code 85 = ∑ p : Fin 12, (rowForward 85 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_85 : code 85 < code 86 := by
  decide +kernel

private theorem row_image_86 (p : Fin 12) :
    (rows 86).val p = rowForward 86 p := by
  calc
    (rows 86).val p = rowPoint 86 p := (rowPoint_eq 86 p).symm
    _ = rowForward 86 p := by fin_cases p <;> decide +kernel

private theorem transition_check_86 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 86) (generatorPermutation s p) =
      generatorPermutation s (rowForward 86 p) := by
  decide +kernel

private theorem code_encoding_86 :
    code 86 = ∑ p : Fin 12, (rowForward 86 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_86 : code 86 < code 87 := by
  decide +kernel

private theorem row_image_87 (p : Fin 12) :
    (rows 87).val p = rowForward 87 p := by
  calc
    (rows 87).val p = rowPoint 87 p := (rowPoint_eq 87 p).symm
    _ = rowForward 87 p := by fin_cases p <;> decide +kernel

private theorem transition_check_87 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 87) (generatorPermutation s p) =
      generatorPermutation s (rowForward 87 p) := by
  decide +kernel

private theorem code_encoding_87 :
    code 87 = ∑ p : Fin 12, (rowForward 87 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_87 : code 87 < code 88 := by
  decide +kernel

private theorem row_image_88 (p : Fin 12) :
    (rows 88).val p = rowForward 88 p := by
  calc
    (rows 88).val p = rowPoint 88 p := (rowPoint_eq 88 p).symm
    _ = rowForward 88 p := by fin_cases p <;> decide +kernel

private theorem transition_check_88 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 88) (generatorPermutation s p) =
      generatorPermutation s (rowForward 88 p) := by
  decide +kernel

private theorem code_encoding_88 :
    code 88 = ∑ p : Fin 12, (rowForward 88 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_88 : code 88 < code 89 := by
  decide +kernel

private theorem row_image_89 (p : Fin 12) :
    (rows 89).val p = rowForward 89 p := by
  calc
    (rows 89).val p = rowPoint 89 p := (rowPoint_eq 89 p).symm
    _ = rowForward 89 p := by fin_cases p <;> decide +kernel

private theorem transition_check_89 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 89) (generatorPermutation s p) =
      generatorPermutation s (rowForward 89 p) := by
  decide +kernel

private theorem code_encoding_89 :
    code 89 = ∑ p : Fin 12, (rowForward 89 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_89 : code 89 < code 90 := by
  decide +kernel

private theorem row_image_90 (p : Fin 12) :
    (rows 90).val p = rowForward 90 p := by
  calc
    (rows 90).val p = rowPoint 90 p := (rowPoint_eq 90 p).symm
    _ = rowForward 90 p := by fin_cases p <;> decide +kernel

private theorem transition_check_90 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 90) (generatorPermutation s p) =
      generatorPermutation s (rowForward 90 p) := by
  decide +kernel

private theorem code_encoding_90 :
    code 90 = ∑ p : Fin 12, (rowForward 90 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_90 : code 90 < code 91 := by
  decide +kernel

private theorem row_image_91 (p : Fin 12) :
    (rows 91).val p = rowForward 91 p := by
  calc
    (rows 91).val p = rowPoint 91 p := (rowPoint_eq 91 p).symm
    _ = rowForward 91 p := by fin_cases p <;> decide +kernel

private theorem transition_check_91 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 91) (generatorPermutation s p) =
      generatorPermutation s (rowForward 91 p) := by
  decide +kernel

private theorem code_encoding_91 :
    code 91 = ∑ p : Fin 12, (rowForward 91 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_91 : code 91 < code 92 := by
  decide +kernel

private theorem row_image_92 (p : Fin 12) :
    (rows 92).val p = rowForward 92 p := by
  calc
    (rows 92).val p = rowPoint 92 p := (rowPoint_eq 92 p).symm
    _ = rowForward 92 p := by fin_cases p <;> decide +kernel

private theorem transition_check_92 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 92) (generatorPermutation s p) =
      generatorPermutation s (rowForward 92 p) := by
  decide +kernel

private theorem code_encoding_92 :
    code 92 = ∑ p : Fin 12, (rowForward 92 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_92 : code 92 < code 93 := by
  decide +kernel

private theorem row_image_93 (p : Fin 12) :
    (rows 93).val p = rowForward 93 p := by
  calc
    (rows 93).val p = rowPoint 93 p := (rowPoint_eq 93 p).symm
    _ = rowForward 93 p := by fin_cases p <;> decide +kernel

private theorem transition_check_93 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 93) (generatorPermutation s p) =
      generatorPermutation s (rowForward 93 p) := by
  decide +kernel

private theorem code_encoding_93 :
    code 93 = ∑ p : Fin 12, (rowForward 93 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_93 : code 93 < code 94 := by
  decide +kernel

private theorem row_image_94 (p : Fin 12) :
    (rows 94).val p = rowForward 94 p := by
  calc
    (rows 94).val p = rowPoint 94 p := (rowPoint_eq 94 p).symm
    _ = rowForward 94 p := by fin_cases p <;> decide +kernel

private theorem transition_check_94 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 94) (generatorPermutation s p) =
      generatorPermutation s (rowForward 94 p) := by
  decide +kernel

private theorem code_encoding_94 :
    code 94 = ∑ p : Fin 12, (rowForward 94 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_94 : code 94 < code 95 := by
  decide +kernel

private theorem row_image_95 (p : Fin 12) :
    (rows 95).val p = rowForward 95 p := by
  calc
    (rows 95).val p = rowPoint 95 p := (rowPoint_eq 95 p).symm
    _ = rowForward 95 p := by fin_cases p <;> decide +kernel

private theorem transition_check_95 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 95) (generatorPermutation s p) =
      generatorPermutation s (rowForward 95 p) := by
  decide +kernel

private theorem code_encoding_95 :
    code 95 = ∑ p : Fin 12, (rowForward 95 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_95 : code 95 < code 96 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (64 : Fin 495) from rfl))
      (row_image_64 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (65 : Fin 495) from rfl))
      (row_image_65 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (66 : Fin 495) from rfl))
      (row_image_66 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (67 : Fin 495) from rfl))
      (row_image_67 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (68 : Fin 495) from rfl))
      (row_image_68 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (69 : Fin 495) from rfl))
      (row_image_69 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (70 : Fin 495) from rfl))
      (row_image_70 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (71 : Fin 495) from rfl))
      (row_image_71 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (72 : Fin 495) from rfl))
      (row_image_72 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (73 : Fin 495) from rfl))
      (row_image_73 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (74 : Fin 495) from rfl))
      (row_image_74 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (75 : Fin 495) from rfl))
      (row_image_75 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (76 : Fin 495) from rfl))
      (row_image_76 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (77 : Fin 495) from rfl))
      (row_image_77 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (78 : Fin 495) from rfl))
      (row_image_78 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (79 : Fin 495) from rfl))
      (row_image_79 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (80 : Fin 495) from rfl))
      (row_image_80 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (81 : Fin 495) from rfl))
      (row_image_81 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (82 : Fin 495) from rfl))
      (row_image_82 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (83 : Fin 495) from rfl))
      (row_image_83 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (84 : Fin 495) from rfl))
      (row_image_84 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (85 : Fin 495) from rfl))
      (row_image_85 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (86 : Fin 495) from rfl))
      (row_image_86 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (87 : Fin 495) from rfl))
      (row_image_87 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (88 : Fin 495) from rfl))
      (row_image_88 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (89 : Fin 495) from rfl))
      (row_image_89 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (90 : Fin 495) from rfl))
      (row_image_90 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (91 : Fin 495) from rfl))
      (row_image_91 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (92 : Fin 495) from rfl))
      (row_image_92 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (93 : Fin 495) from rfl))
      (row_image_93 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (94 : Fin 495) from rfl))
      (row_image_94 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (95 : Fin 495) from rfl))
      (row_image_95 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (64 : Fin 495) from rfl))
      (transition_check_64 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (65 : Fin 495) from rfl))
      (transition_check_65 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (66 : Fin 495) from rfl))
      (transition_check_66 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (67 : Fin 495) from rfl))
      (transition_check_67 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (68 : Fin 495) from rfl))
      (transition_check_68 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (69 : Fin 495) from rfl))
      (transition_check_69 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (70 : Fin 495) from rfl))
      (transition_check_70 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (71 : Fin 495) from rfl))
      (transition_check_71 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (72 : Fin 495) from rfl))
      (transition_check_72 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (73 : Fin 495) from rfl))
      (transition_check_73 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (74 : Fin 495) from rfl))
      (transition_check_74 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (75 : Fin 495) from rfl))
      (transition_check_75 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (76 : Fin 495) from rfl))
      (transition_check_76 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (77 : Fin 495) from rfl))
      (transition_check_77 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (78 : Fin 495) from rfl))
      (transition_check_78 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (79 : Fin 495) from rfl))
      (transition_check_79 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (80 : Fin 495) from rfl))
      (transition_check_80 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (81 : Fin 495) from rfl))
      (transition_check_81 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (82 : Fin 495) from rfl))
      (transition_check_82 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (83 : Fin 495) from rfl))
      (transition_check_83 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (84 : Fin 495) from rfl))
      (transition_check_84 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (85 : Fin 495) from rfl))
      (transition_check_85 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (86 : Fin 495) from rfl))
      (transition_check_86 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (87 : Fin 495) from rfl))
      (transition_check_87 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (88 : Fin 495) from rfl))
      (transition_check_88 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (89 : Fin 495) from rfl))
      (transition_check_89 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (90 : Fin 495) from rfl))
      (transition_check_90 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (91 : Fin 495) from rfl))
      (transition_check_91 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (92 : Fin 495) from rfl))
      (transition_check_92 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (93 : Fin 495) from rfl))
      (transition_check_93 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (94 : Fin 495) from rfl))
      (transition_check_94 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (95 : Fin 495) from rfl))
      (transition_check_95 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (64 : Fin 495) from rfl))
      code_encoding_64
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (65 : Fin 495) from rfl))
      code_encoding_65
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (66 : Fin 495) from rfl))
      code_encoding_66
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (67 : Fin 495) from rfl))
      code_encoding_67
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (68 : Fin 495) from rfl))
      code_encoding_68
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (69 : Fin 495) from rfl))
      code_encoding_69
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (70 : Fin 495) from rfl))
      code_encoding_70
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (71 : Fin 495) from rfl))
      code_encoding_71
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (72 : Fin 495) from rfl))
      code_encoding_72
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (73 : Fin 495) from rfl))
      code_encoding_73
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (74 : Fin 495) from rfl))
      code_encoding_74
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (75 : Fin 495) from rfl))
      code_encoding_75
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (76 : Fin 495) from rfl))
      code_encoding_76
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (77 : Fin 495) from rfl))
      code_encoding_77
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (78 : Fin 495) from rfl))
      code_encoding_78
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (79 : Fin 495) from rfl))
      code_encoding_79
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (80 : Fin 495) from rfl))
      code_encoding_80
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (81 : Fin 495) from rfl))
      code_encoding_81
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (82 : Fin 495) from rfl))
      code_encoding_82
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (83 : Fin 495) from rfl))
      code_encoding_83
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (84 : Fin 495) from rfl))
      code_encoding_84
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (85 : Fin 495) from rfl))
      code_encoding_85
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (86 : Fin 495) from rfl))
      code_encoding_86
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (87 : Fin 495) from rfl))
      code_encoding_87
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (88 : Fin 495) from rfl))
      code_encoding_88
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (89 : Fin 495) from rfl))
      code_encoding_89
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (90 : Fin 495) from rfl))
      code_encoding_90
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (91 : Fin 495) from rfl))
      code_encoding_91
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (92 : Fin 495) from rfl))
      code_encoding_92
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (93 : Fin 495) from rfl))
      code_encoding_93
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (94 : Fin 495) from rfl))
      code_encoding_94
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (95 : Fin 495) from rfl))
      code_encoding_95

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (64 : Fin 495) from rfl))
    intro h
    exact code_adjacent_64
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (65 : Fin 495) from rfl))
    intro h
    exact code_adjacent_65
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (66 : Fin 495) from rfl))
    intro h
    exact code_adjacent_66
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (67 : Fin 495) from rfl))
    intro h
    exact code_adjacent_67
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (68 : Fin 495) from rfl))
    intro h
    exact code_adjacent_68
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (69 : Fin 495) from rfl))
    intro h
    exact code_adjacent_69
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (70 : Fin 495) from rfl))
    intro h
    exact code_adjacent_70
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (71 : Fin 495) from rfl))
    intro h
    exact code_adjacent_71
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (72 : Fin 495) from rfl))
    intro h
    exact code_adjacent_72
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (73 : Fin 495) from rfl))
    intro h
    exact code_adjacent_73
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (74 : Fin 495) from rfl))
    intro h
    exact code_adjacent_74
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (75 : Fin 495) from rfl))
    intro h
    exact code_adjacent_75
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (76 : Fin 495) from rfl))
    intro h
    exact code_adjacent_76
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (77 : Fin 495) from rfl))
    intro h
    exact code_adjacent_77
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (78 : Fin 495) from rfl))
    intro h
    exact code_adjacent_78
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (79 : Fin 495) from rfl))
    intro h
    exact code_adjacent_79
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (80 : Fin 495) from rfl))
    intro h
    exact code_adjacent_80
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (81 : Fin 495) from rfl))
    intro h
    exact code_adjacent_81
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (82 : Fin 495) from rfl))
    intro h
    exact code_adjacent_82
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (83 : Fin 495) from rfl))
    intro h
    exact code_adjacent_83
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (84 : Fin 495) from rfl))
    intro h
    exact code_adjacent_84
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (85 : Fin 495) from rfl))
    intro h
    exact code_adjacent_85
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (86 : Fin 495) from rfl))
    intro h
    exact code_adjacent_86
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (87 : Fin 495) from rfl))
    intro h
    exact code_adjacent_87
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (88 : Fin 495) from rfl))
    intro h
    exact code_adjacent_88
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (89 : Fin 495) from rfl))
    intro h
    exact code_adjacent_89
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (90 : Fin 495) from rfl))
    intro h
    exact code_adjacent_90
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (91 : Fin 495) from rfl))
    intro h
    exact code_adjacent_91
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (92 : Fin 495) from rfl))
    intro h
    exact code_adjacent_92
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (93 : Fin 495) from rfl))
    intro h
    exact code_adjacent_93
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (94 : Fin 495) from rfl))
    intro h
    exact code_adjacent_94
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (95 : Fin 495) from rfl))
    intro h
    exact code_adjacent_95

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock02

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows96..127.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock03
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨96+i.val,by omega⟩

private theorem row_image_96 (p : Fin 12) :
    (rows 96).val p = rowForward 96 p := by
  calc
    (rows 96).val p = rowPoint 96 p := (rowPoint_eq 96 p).symm
    _ = rowForward 96 p := by fin_cases p <;> decide +kernel

private theorem transition_check_96 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 96) (generatorPermutation s p) =
      generatorPermutation s (rowForward 96 p) := by
  decide +kernel

private theorem code_encoding_96 :
    code 96 = ∑ p : Fin 12, (rowForward 96 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_96 : code 96 < code 97 := by
  decide +kernel

private theorem row_image_97 (p : Fin 12) :
    (rows 97).val p = rowForward 97 p := by
  calc
    (rows 97).val p = rowPoint 97 p := (rowPoint_eq 97 p).symm
    _ = rowForward 97 p := by fin_cases p <;> decide +kernel

private theorem transition_check_97 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 97) (generatorPermutation s p) =
      generatorPermutation s (rowForward 97 p) := by
  decide +kernel

private theorem code_encoding_97 :
    code 97 = ∑ p : Fin 12, (rowForward 97 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_97 : code 97 < code 98 := by
  decide +kernel

private theorem row_image_98 (p : Fin 12) :
    (rows 98).val p = rowForward 98 p := by
  calc
    (rows 98).val p = rowPoint 98 p := (rowPoint_eq 98 p).symm
    _ = rowForward 98 p := by fin_cases p <;> decide +kernel

private theorem transition_check_98 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 98) (generatorPermutation s p) =
      generatorPermutation s (rowForward 98 p) := by
  decide +kernel

private theorem code_encoding_98 :
    code 98 = ∑ p : Fin 12, (rowForward 98 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_98 : code 98 < code 99 := by
  decide +kernel

private theorem row_image_99 (p : Fin 12) :
    (rows 99).val p = rowForward 99 p := by
  calc
    (rows 99).val p = rowPoint 99 p := (rowPoint_eq 99 p).symm
    _ = rowForward 99 p := by fin_cases p <;> decide +kernel

private theorem transition_check_99 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 99) (generatorPermutation s p) =
      generatorPermutation s (rowForward 99 p) := by
  decide +kernel

private theorem code_encoding_99 :
    code 99 = ∑ p : Fin 12, (rowForward 99 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_99 : code 99 < code 100 := by
  decide +kernel

private theorem row_image_100 (p : Fin 12) :
    (rows 100).val p = rowForward 100 p := by
  calc
    (rows 100).val p = rowPoint 100 p := (rowPoint_eq 100 p).symm
    _ = rowForward 100 p := by fin_cases p <;> decide +kernel

private theorem transition_check_100 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 100) (generatorPermutation s p) =
      generatorPermutation s (rowForward 100 p) := by
  decide +kernel

private theorem code_encoding_100 :
    code 100 = ∑ p : Fin 12, (rowForward 100 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_100 : code 100 < code 101 := by
  decide +kernel

private theorem row_image_101 (p : Fin 12) :
    (rows 101).val p = rowForward 101 p := by
  calc
    (rows 101).val p = rowPoint 101 p := (rowPoint_eq 101 p).symm
    _ = rowForward 101 p := by fin_cases p <;> decide +kernel

private theorem transition_check_101 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 101) (generatorPermutation s p) =
      generatorPermutation s (rowForward 101 p) := by
  decide +kernel

private theorem code_encoding_101 :
    code 101 = ∑ p : Fin 12, (rowForward 101 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_101 : code 101 < code 102 := by
  decide +kernel

private theorem row_image_102 (p : Fin 12) :
    (rows 102).val p = rowForward 102 p := by
  calc
    (rows 102).val p = rowPoint 102 p := (rowPoint_eq 102 p).symm
    _ = rowForward 102 p := by fin_cases p <;> decide +kernel

private theorem transition_check_102 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 102) (generatorPermutation s p) =
      generatorPermutation s (rowForward 102 p) := by
  decide +kernel

private theorem code_encoding_102 :
    code 102 = ∑ p : Fin 12, (rowForward 102 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_102 : code 102 < code 103 := by
  decide +kernel

private theorem row_image_103 (p : Fin 12) :
    (rows 103).val p = rowForward 103 p := by
  calc
    (rows 103).val p = rowPoint 103 p := (rowPoint_eq 103 p).symm
    _ = rowForward 103 p := by fin_cases p <;> decide +kernel

private theorem transition_check_103 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 103) (generatorPermutation s p) =
      generatorPermutation s (rowForward 103 p) := by
  decide +kernel

private theorem code_encoding_103 :
    code 103 = ∑ p : Fin 12, (rowForward 103 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_103 : code 103 < code 104 := by
  decide +kernel

private theorem row_image_104 (p : Fin 12) :
    (rows 104).val p = rowForward 104 p := by
  calc
    (rows 104).val p = rowPoint 104 p := (rowPoint_eq 104 p).symm
    _ = rowForward 104 p := by fin_cases p <;> decide +kernel

private theorem transition_check_104 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 104) (generatorPermutation s p) =
      generatorPermutation s (rowForward 104 p) := by
  decide +kernel

private theorem code_encoding_104 :
    code 104 = ∑ p : Fin 12, (rowForward 104 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_104 : code 104 < code 105 := by
  decide +kernel

private theorem row_image_105 (p : Fin 12) :
    (rows 105).val p = rowForward 105 p := by
  calc
    (rows 105).val p = rowPoint 105 p := (rowPoint_eq 105 p).symm
    _ = rowForward 105 p := by fin_cases p <;> decide +kernel

private theorem transition_check_105 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 105) (generatorPermutation s p) =
      generatorPermutation s (rowForward 105 p) := by
  decide +kernel

private theorem code_encoding_105 :
    code 105 = ∑ p : Fin 12, (rowForward 105 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_105 : code 105 < code 106 := by
  decide +kernel

private theorem row_image_106 (p : Fin 12) :
    (rows 106).val p = rowForward 106 p := by
  calc
    (rows 106).val p = rowPoint 106 p := (rowPoint_eq 106 p).symm
    _ = rowForward 106 p := by fin_cases p <;> decide +kernel

private theorem transition_check_106 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 106) (generatorPermutation s p) =
      generatorPermutation s (rowForward 106 p) := by
  decide +kernel

private theorem code_encoding_106 :
    code 106 = ∑ p : Fin 12, (rowForward 106 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_106 : code 106 < code 107 := by
  decide +kernel

private theorem row_image_107 (p : Fin 12) :
    (rows 107).val p = rowForward 107 p := by
  calc
    (rows 107).val p = rowPoint 107 p := (rowPoint_eq 107 p).symm
    _ = rowForward 107 p := by fin_cases p <;> decide +kernel

private theorem transition_check_107 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 107) (generatorPermutation s p) =
      generatorPermutation s (rowForward 107 p) := by
  decide +kernel

private theorem code_encoding_107 :
    code 107 = ∑ p : Fin 12, (rowForward 107 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_107 : code 107 < code 108 := by
  decide +kernel

private theorem row_image_108 (p : Fin 12) :
    (rows 108).val p = rowForward 108 p := by
  calc
    (rows 108).val p = rowPoint 108 p := (rowPoint_eq 108 p).symm
    _ = rowForward 108 p := by fin_cases p <;> decide +kernel

private theorem transition_check_108 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 108) (generatorPermutation s p) =
      generatorPermutation s (rowForward 108 p) := by
  decide +kernel

private theorem code_encoding_108 :
    code 108 = ∑ p : Fin 12, (rowForward 108 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_108 : code 108 < code 109 := by
  decide +kernel

private theorem row_image_109 (p : Fin 12) :
    (rows 109).val p = rowForward 109 p := by
  calc
    (rows 109).val p = rowPoint 109 p := (rowPoint_eq 109 p).symm
    _ = rowForward 109 p := by fin_cases p <;> decide +kernel

private theorem transition_check_109 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 109) (generatorPermutation s p) =
      generatorPermutation s (rowForward 109 p) := by
  decide +kernel

private theorem code_encoding_109 :
    code 109 = ∑ p : Fin 12, (rowForward 109 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_109 : code 109 < code 110 := by
  decide +kernel

private theorem row_image_110 (p : Fin 12) :
    (rows 110).val p = rowForward 110 p := by
  calc
    (rows 110).val p = rowPoint 110 p := (rowPoint_eq 110 p).symm
    _ = rowForward 110 p := by fin_cases p <;> decide +kernel

private theorem transition_check_110 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 110) (generatorPermutation s p) =
      generatorPermutation s (rowForward 110 p) := by
  decide +kernel

private theorem code_encoding_110 :
    code 110 = ∑ p : Fin 12, (rowForward 110 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_110 : code 110 < code 111 := by
  decide +kernel

private theorem row_image_111 (p : Fin 12) :
    (rows 111).val p = rowForward 111 p := by
  calc
    (rows 111).val p = rowPoint 111 p := (rowPoint_eq 111 p).symm
    _ = rowForward 111 p := by fin_cases p <;> decide +kernel

private theorem transition_check_111 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 111) (generatorPermutation s p) =
      generatorPermutation s (rowForward 111 p) := by
  decide +kernel

private theorem code_encoding_111 :
    code 111 = ∑ p : Fin 12, (rowForward 111 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_111 : code 111 < code 112 := by
  decide +kernel

private theorem row_image_112 (p : Fin 12) :
    (rows 112).val p = rowForward 112 p := by
  calc
    (rows 112).val p = rowPoint 112 p := (rowPoint_eq 112 p).symm
    _ = rowForward 112 p := by fin_cases p <;> decide +kernel

private theorem transition_check_112 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 112) (generatorPermutation s p) =
      generatorPermutation s (rowForward 112 p) := by
  decide +kernel

private theorem code_encoding_112 :
    code 112 = ∑ p : Fin 12, (rowForward 112 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_112 : code 112 < code 113 := by
  decide +kernel

private theorem row_image_113 (p : Fin 12) :
    (rows 113).val p = rowForward 113 p := by
  calc
    (rows 113).val p = rowPoint 113 p := (rowPoint_eq 113 p).symm
    _ = rowForward 113 p := by fin_cases p <;> decide +kernel

private theorem transition_check_113 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 113) (generatorPermutation s p) =
      generatorPermutation s (rowForward 113 p) := by
  decide +kernel

private theorem code_encoding_113 :
    code 113 = ∑ p : Fin 12, (rowForward 113 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_113 : code 113 < code 114 := by
  decide +kernel

private theorem row_image_114 (p : Fin 12) :
    (rows 114).val p = rowForward 114 p := by
  calc
    (rows 114).val p = rowPoint 114 p := (rowPoint_eq 114 p).symm
    _ = rowForward 114 p := by fin_cases p <;> decide +kernel

private theorem transition_check_114 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 114) (generatorPermutation s p) =
      generatorPermutation s (rowForward 114 p) := by
  decide +kernel

private theorem code_encoding_114 :
    code 114 = ∑ p : Fin 12, (rowForward 114 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_114 : code 114 < code 115 := by
  decide +kernel

private theorem row_image_115 (p : Fin 12) :
    (rows 115).val p = rowForward 115 p := by
  calc
    (rows 115).val p = rowPoint 115 p := (rowPoint_eq 115 p).symm
    _ = rowForward 115 p := by fin_cases p <;> decide +kernel

private theorem transition_check_115 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 115) (generatorPermutation s p) =
      generatorPermutation s (rowForward 115 p) := by
  decide +kernel

private theorem code_encoding_115 :
    code 115 = ∑ p : Fin 12, (rowForward 115 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_115 : code 115 < code 116 := by
  decide +kernel

private theorem row_image_116 (p : Fin 12) :
    (rows 116).val p = rowForward 116 p := by
  calc
    (rows 116).val p = rowPoint 116 p := (rowPoint_eq 116 p).symm
    _ = rowForward 116 p := by fin_cases p <;> decide +kernel

private theorem transition_check_116 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 116) (generatorPermutation s p) =
      generatorPermutation s (rowForward 116 p) := by
  decide +kernel

private theorem code_encoding_116 :
    code 116 = ∑ p : Fin 12, (rowForward 116 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_116 : code 116 < code 117 := by
  decide +kernel

private theorem row_image_117 (p : Fin 12) :
    (rows 117).val p = rowForward 117 p := by
  calc
    (rows 117).val p = rowPoint 117 p := (rowPoint_eq 117 p).symm
    _ = rowForward 117 p := by fin_cases p <;> decide +kernel

private theorem transition_check_117 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 117) (generatorPermutation s p) =
      generatorPermutation s (rowForward 117 p) := by
  decide +kernel

private theorem code_encoding_117 :
    code 117 = ∑ p : Fin 12, (rowForward 117 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_117 : code 117 < code 118 := by
  decide +kernel

private theorem row_image_118 (p : Fin 12) :
    (rows 118).val p = rowForward 118 p := by
  calc
    (rows 118).val p = rowPoint 118 p := (rowPoint_eq 118 p).symm
    _ = rowForward 118 p := by fin_cases p <;> decide +kernel

private theorem transition_check_118 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 118) (generatorPermutation s p) =
      generatorPermutation s (rowForward 118 p) := by
  decide +kernel

private theorem code_encoding_118 :
    code 118 = ∑ p : Fin 12, (rowForward 118 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_118 : code 118 < code 119 := by
  decide +kernel

private theorem row_image_119 (p : Fin 12) :
    (rows 119).val p = rowForward 119 p := by
  calc
    (rows 119).val p = rowPoint 119 p := (rowPoint_eq 119 p).symm
    _ = rowForward 119 p := by fin_cases p <;> decide +kernel

private theorem transition_check_119 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 119) (generatorPermutation s p) =
      generatorPermutation s (rowForward 119 p) := by
  decide +kernel

private theorem code_encoding_119 :
    code 119 = ∑ p : Fin 12, (rowForward 119 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_119 : code 119 < code 120 := by
  decide +kernel

private theorem row_image_120 (p : Fin 12) :
    (rows 120).val p = rowForward 120 p := by
  calc
    (rows 120).val p = rowPoint 120 p := (rowPoint_eq 120 p).symm
    _ = rowForward 120 p := by fin_cases p <;> decide +kernel

private theorem transition_check_120 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 120) (generatorPermutation s p) =
      generatorPermutation s (rowForward 120 p) := by
  decide +kernel

private theorem code_encoding_120 :
    code 120 = ∑ p : Fin 12, (rowForward 120 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_120 : code 120 < code 121 := by
  decide +kernel

private theorem row_image_121 (p : Fin 12) :
    (rows 121).val p = rowForward 121 p := by
  calc
    (rows 121).val p = rowPoint 121 p := (rowPoint_eq 121 p).symm
    _ = rowForward 121 p := by fin_cases p <;> decide +kernel

private theorem transition_check_121 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 121) (generatorPermutation s p) =
      generatorPermutation s (rowForward 121 p) := by
  decide +kernel

private theorem code_encoding_121 :
    code 121 = ∑ p : Fin 12, (rowForward 121 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_121 : code 121 < code 122 := by
  decide +kernel

private theorem row_image_122 (p : Fin 12) :
    (rows 122).val p = rowForward 122 p := by
  calc
    (rows 122).val p = rowPoint 122 p := (rowPoint_eq 122 p).symm
    _ = rowForward 122 p := by fin_cases p <;> decide +kernel

private theorem transition_check_122 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 122) (generatorPermutation s p) =
      generatorPermutation s (rowForward 122 p) := by
  decide +kernel

private theorem code_encoding_122 :
    code 122 = ∑ p : Fin 12, (rowForward 122 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_122 : code 122 < code 123 := by
  decide +kernel

private theorem row_image_123 (p : Fin 12) :
    (rows 123).val p = rowForward 123 p := by
  calc
    (rows 123).val p = rowPoint 123 p := (rowPoint_eq 123 p).symm
    _ = rowForward 123 p := by fin_cases p <;> decide +kernel

private theorem transition_check_123 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 123) (generatorPermutation s p) =
      generatorPermutation s (rowForward 123 p) := by
  decide +kernel

private theorem code_encoding_123 :
    code 123 = ∑ p : Fin 12, (rowForward 123 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_123 : code 123 < code 124 := by
  decide +kernel

private theorem row_image_124 (p : Fin 12) :
    (rows 124).val p = rowForward 124 p := by
  calc
    (rows 124).val p = rowPoint 124 p := (rowPoint_eq 124 p).symm
    _ = rowForward 124 p := by fin_cases p <;> decide +kernel

private theorem transition_check_124 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 124) (generatorPermutation s p) =
      generatorPermutation s (rowForward 124 p) := by
  decide +kernel

private theorem code_encoding_124 :
    code 124 = ∑ p : Fin 12, (rowForward 124 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_124 : code 124 < code 125 := by
  decide +kernel

private theorem row_image_125 (p : Fin 12) :
    (rows 125).val p = rowForward 125 p := by
  calc
    (rows 125).val p = rowPoint 125 p := (rowPoint_eq 125 p).symm
    _ = rowForward 125 p := by fin_cases p <;> decide +kernel

private theorem transition_check_125 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 125) (generatorPermutation s p) =
      generatorPermutation s (rowForward 125 p) := by
  decide +kernel

private theorem code_encoding_125 :
    code 125 = ∑ p : Fin 12, (rowForward 125 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_125 : code 125 < code 126 := by
  decide +kernel

private theorem row_image_126 (p : Fin 12) :
    (rows 126).val p = rowForward 126 p := by
  calc
    (rows 126).val p = rowPoint 126 p := (rowPoint_eq 126 p).symm
    _ = rowForward 126 p := by fin_cases p <;> decide +kernel

private theorem transition_check_126 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 126) (generatorPermutation s p) =
      generatorPermutation s (rowForward 126 p) := by
  decide +kernel

private theorem code_encoding_126 :
    code 126 = ∑ p : Fin 12, (rowForward 126 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_126 : code 126 < code 127 := by
  decide +kernel

private theorem row_image_127 (p : Fin 12) :
    (rows 127).val p = rowForward 127 p := by
  calc
    (rows 127).val p = rowPoint 127 p := (rowPoint_eq 127 p).symm
    _ = rowForward 127 p := by fin_cases p <;> decide +kernel

private theorem transition_check_127 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 127) (generatorPermutation s p) =
      generatorPermutation s (rowForward 127 p) := by
  decide +kernel

private theorem code_encoding_127 :
    code 127 = ∑ p : Fin 12, (rowForward 127 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_127 : code 127 < code 128 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (96 : Fin 495) from rfl))
      (row_image_96 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (97 : Fin 495) from rfl))
      (row_image_97 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (98 : Fin 495) from rfl))
      (row_image_98 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (99 : Fin 495) from rfl))
      (row_image_99 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (100 : Fin 495) from rfl))
      (row_image_100 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (101 : Fin 495) from rfl))
      (row_image_101 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (102 : Fin 495) from rfl))
      (row_image_102 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (103 : Fin 495) from rfl))
      (row_image_103 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (104 : Fin 495) from rfl))
      (row_image_104 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (105 : Fin 495) from rfl))
      (row_image_105 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (106 : Fin 495) from rfl))
      (row_image_106 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (107 : Fin 495) from rfl))
      (row_image_107 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (108 : Fin 495) from rfl))
      (row_image_108 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (109 : Fin 495) from rfl))
      (row_image_109 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (110 : Fin 495) from rfl))
      (row_image_110 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (111 : Fin 495) from rfl))
      (row_image_111 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (112 : Fin 495) from rfl))
      (row_image_112 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (113 : Fin 495) from rfl))
      (row_image_113 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (114 : Fin 495) from rfl))
      (row_image_114 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (115 : Fin 495) from rfl))
      (row_image_115 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (116 : Fin 495) from rfl))
      (row_image_116 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (117 : Fin 495) from rfl))
      (row_image_117 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (118 : Fin 495) from rfl))
      (row_image_118 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (119 : Fin 495) from rfl))
      (row_image_119 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (120 : Fin 495) from rfl))
      (row_image_120 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (121 : Fin 495) from rfl))
      (row_image_121 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (122 : Fin 495) from rfl))
      (row_image_122 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (123 : Fin 495) from rfl))
      (row_image_123 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (124 : Fin 495) from rfl))
      (row_image_124 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (125 : Fin 495) from rfl))
      (row_image_125 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (126 : Fin 495) from rfl))
      (row_image_126 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (127 : Fin 495) from rfl))
      (row_image_127 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (96 : Fin 495) from rfl))
      (transition_check_96 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (97 : Fin 495) from rfl))
      (transition_check_97 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (98 : Fin 495) from rfl))
      (transition_check_98 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (99 : Fin 495) from rfl))
      (transition_check_99 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (100 : Fin 495) from rfl))
      (transition_check_100 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (101 : Fin 495) from rfl))
      (transition_check_101 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (102 : Fin 495) from rfl))
      (transition_check_102 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (103 : Fin 495) from rfl))
      (transition_check_103 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (104 : Fin 495) from rfl))
      (transition_check_104 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (105 : Fin 495) from rfl))
      (transition_check_105 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (106 : Fin 495) from rfl))
      (transition_check_106 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (107 : Fin 495) from rfl))
      (transition_check_107 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (108 : Fin 495) from rfl))
      (transition_check_108 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (109 : Fin 495) from rfl))
      (transition_check_109 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (110 : Fin 495) from rfl))
      (transition_check_110 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (111 : Fin 495) from rfl))
      (transition_check_111 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (112 : Fin 495) from rfl))
      (transition_check_112 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (113 : Fin 495) from rfl))
      (transition_check_113 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (114 : Fin 495) from rfl))
      (transition_check_114 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (115 : Fin 495) from rfl))
      (transition_check_115 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (116 : Fin 495) from rfl))
      (transition_check_116 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (117 : Fin 495) from rfl))
      (transition_check_117 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (118 : Fin 495) from rfl))
      (transition_check_118 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (119 : Fin 495) from rfl))
      (transition_check_119 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (120 : Fin 495) from rfl))
      (transition_check_120 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (121 : Fin 495) from rfl))
      (transition_check_121 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (122 : Fin 495) from rfl))
      (transition_check_122 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (123 : Fin 495) from rfl))
      (transition_check_123 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (124 : Fin 495) from rfl))
      (transition_check_124 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (125 : Fin 495) from rfl))
      (transition_check_125 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (126 : Fin 495) from rfl))
      (transition_check_126 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (127 : Fin 495) from rfl))
      (transition_check_127 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (96 : Fin 495) from rfl))
      code_encoding_96
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (97 : Fin 495) from rfl))
      code_encoding_97
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (98 : Fin 495) from rfl))
      code_encoding_98
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (99 : Fin 495) from rfl))
      code_encoding_99
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (100 : Fin 495) from rfl))
      code_encoding_100
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (101 : Fin 495) from rfl))
      code_encoding_101
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (102 : Fin 495) from rfl))
      code_encoding_102
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (103 : Fin 495) from rfl))
      code_encoding_103
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (104 : Fin 495) from rfl))
      code_encoding_104
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (105 : Fin 495) from rfl))
      code_encoding_105
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (106 : Fin 495) from rfl))
      code_encoding_106
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (107 : Fin 495) from rfl))
      code_encoding_107
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (108 : Fin 495) from rfl))
      code_encoding_108
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (109 : Fin 495) from rfl))
      code_encoding_109
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (110 : Fin 495) from rfl))
      code_encoding_110
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (111 : Fin 495) from rfl))
      code_encoding_111
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (112 : Fin 495) from rfl))
      code_encoding_112
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (113 : Fin 495) from rfl))
      code_encoding_113
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (114 : Fin 495) from rfl))
      code_encoding_114
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (115 : Fin 495) from rfl))
      code_encoding_115
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (116 : Fin 495) from rfl))
      code_encoding_116
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (117 : Fin 495) from rfl))
      code_encoding_117
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (118 : Fin 495) from rfl))
      code_encoding_118
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (119 : Fin 495) from rfl))
      code_encoding_119
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (120 : Fin 495) from rfl))
      code_encoding_120
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (121 : Fin 495) from rfl))
      code_encoding_121
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (122 : Fin 495) from rfl))
      code_encoding_122
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (123 : Fin 495) from rfl))
      code_encoding_123
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (124 : Fin 495) from rfl))
      code_encoding_124
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (125 : Fin 495) from rfl))
      code_encoding_125
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (126 : Fin 495) from rfl))
      code_encoding_126
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (127 : Fin 495) from rfl))
      code_encoding_127

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (96 : Fin 495) from rfl))
    intro h
    exact code_adjacent_96
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (97 : Fin 495) from rfl))
    intro h
    exact code_adjacent_97
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (98 : Fin 495) from rfl))
    intro h
    exact code_adjacent_98
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (99 : Fin 495) from rfl))
    intro h
    exact code_adjacent_99
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (100 : Fin 495) from rfl))
    intro h
    exact code_adjacent_100
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (101 : Fin 495) from rfl))
    intro h
    exact code_adjacent_101
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (102 : Fin 495) from rfl))
    intro h
    exact code_adjacent_102
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (103 : Fin 495) from rfl))
    intro h
    exact code_adjacent_103
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (104 : Fin 495) from rfl))
    intro h
    exact code_adjacent_104
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (105 : Fin 495) from rfl))
    intro h
    exact code_adjacent_105
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (106 : Fin 495) from rfl))
    intro h
    exact code_adjacent_106
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (107 : Fin 495) from rfl))
    intro h
    exact code_adjacent_107
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (108 : Fin 495) from rfl))
    intro h
    exact code_adjacent_108
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (109 : Fin 495) from rfl))
    intro h
    exact code_adjacent_109
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (110 : Fin 495) from rfl))
    intro h
    exact code_adjacent_110
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (111 : Fin 495) from rfl))
    intro h
    exact code_adjacent_111
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (112 : Fin 495) from rfl))
    intro h
    exact code_adjacent_112
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (113 : Fin 495) from rfl))
    intro h
    exact code_adjacent_113
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (114 : Fin 495) from rfl))
    intro h
    exact code_adjacent_114
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (115 : Fin 495) from rfl))
    intro h
    exact code_adjacent_115
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (116 : Fin 495) from rfl))
    intro h
    exact code_adjacent_116
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (117 : Fin 495) from rfl))
    intro h
    exact code_adjacent_117
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (118 : Fin 495) from rfl))
    intro h
    exact code_adjacent_118
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (119 : Fin 495) from rfl))
    intro h
    exact code_adjacent_119
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (120 : Fin 495) from rfl))
    intro h
    exact code_adjacent_120
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (121 : Fin 495) from rfl))
    intro h
    exact code_adjacent_121
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (122 : Fin 495) from rfl))
    intro h
    exact code_adjacent_122
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (123 : Fin 495) from rfl))
    intro h
    exact code_adjacent_123
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (124 : Fin 495) from rfl))
    intro h
    exact code_adjacent_124
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (125 : Fin 495) from rfl))
    intro h
    exact code_adjacent_125
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (126 : Fin 495) from rfl))
    intro h
    exact code_adjacent_126
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (127 : Fin 495) from rfl))
    intro h
    exact code_adjacent_127

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock03

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows128..159.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock04
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨128+i.val,by omega⟩

private theorem row_image_128 (p : Fin 12) :
    (rows 128).val p = rowForward 128 p := by
  calc
    (rows 128).val p = rowPoint 128 p := (rowPoint_eq 128 p).symm
    _ = rowForward 128 p := by fin_cases p <;> decide +kernel

private theorem transition_check_128 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 128) (generatorPermutation s p) =
      generatorPermutation s (rowForward 128 p) := by
  decide +kernel

private theorem code_encoding_128 :
    code 128 = ∑ p : Fin 12, (rowForward 128 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_128 : code 128 < code 129 := by
  decide +kernel

private theorem row_image_129 (p : Fin 12) :
    (rows 129).val p = rowForward 129 p := by
  calc
    (rows 129).val p = rowPoint 129 p := (rowPoint_eq 129 p).symm
    _ = rowForward 129 p := by fin_cases p <;> decide +kernel

private theorem transition_check_129 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 129) (generatorPermutation s p) =
      generatorPermutation s (rowForward 129 p) := by
  decide +kernel

private theorem code_encoding_129 :
    code 129 = ∑ p : Fin 12, (rowForward 129 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_129 : code 129 < code 130 := by
  decide +kernel

private theorem row_image_130 (p : Fin 12) :
    (rows 130).val p = rowForward 130 p := by
  calc
    (rows 130).val p = rowPoint 130 p := (rowPoint_eq 130 p).symm
    _ = rowForward 130 p := by fin_cases p <;> decide +kernel

private theorem transition_check_130 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 130) (generatorPermutation s p) =
      generatorPermutation s (rowForward 130 p) := by
  decide +kernel

private theorem code_encoding_130 :
    code 130 = ∑ p : Fin 12, (rowForward 130 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_130 : code 130 < code 131 := by
  decide +kernel

private theorem row_image_131 (p : Fin 12) :
    (rows 131).val p = rowForward 131 p := by
  calc
    (rows 131).val p = rowPoint 131 p := (rowPoint_eq 131 p).symm
    _ = rowForward 131 p := by fin_cases p <;> decide +kernel

private theorem transition_check_131 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 131) (generatorPermutation s p) =
      generatorPermutation s (rowForward 131 p) := by
  decide +kernel

private theorem code_encoding_131 :
    code 131 = ∑ p : Fin 12, (rowForward 131 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_131 : code 131 < code 132 := by
  decide +kernel

private theorem row_image_132 (p : Fin 12) :
    (rows 132).val p = rowForward 132 p := by
  calc
    (rows 132).val p = rowPoint 132 p := (rowPoint_eq 132 p).symm
    _ = rowForward 132 p := by fin_cases p <;> decide +kernel

private theorem transition_check_132 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 132) (generatorPermutation s p) =
      generatorPermutation s (rowForward 132 p) := by
  decide +kernel

private theorem code_encoding_132 :
    code 132 = ∑ p : Fin 12, (rowForward 132 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_132 : code 132 < code 133 := by
  decide +kernel

private theorem row_image_133 (p : Fin 12) :
    (rows 133).val p = rowForward 133 p := by
  calc
    (rows 133).val p = rowPoint 133 p := (rowPoint_eq 133 p).symm
    _ = rowForward 133 p := by fin_cases p <;> decide +kernel

private theorem transition_check_133 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 133) (generatorPermutation s p) =
      generatorPermutation s (rowForward 133 p) := by
  decide +kernel

private theorem code_encoding_133 :
    code 133 = ∑ p : Fin 12, (rowForward 133 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_133 : code 133 < code 134 := by
  decide +kernel

private theorem row_image_134 (p : Fin 12) :
    (rows 134).val p = rowForward 134 p := by
  calc
    (rows 134).val p = rowPoint 134 p := (rowPoint_eq 134 p).symm
    _ = rowForward 134 p := by fin_cases p <;> decide +kernel

private theorem transition_check_134 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 134) (generatorPermutation s p) =
      generatorPermutation s (rowForward 134 p) := by
  decide +kernel

private theorem code_encoding_134 :
    code 134 = ∑ p : Fin 12, (rowForward 134 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_134 : code 134 < code 135 := by
  decide +kernel

private theorem row_image_135 (p : Fin 12) :
    (rows 135).val p = rowForward 135 p := by
  calc
    (rows 135).val p = rowPoint 135 p := (rowPoint_eq 135 p).symm
    _ = rowForward 135 p := by fin_cases p <;> decide +kernel

private theorem transition_check_135 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 135) (generatorPermutation s p) =
      generatorPermutation s (rowForward 135 p) := by
  decide +kernel

private theorem code_encoding_135 :
    code 135 = ∑ p : Fin 12, (rowForward 135 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_135 : code 135 < code 136 := by
  decide +kernel

private theorem row_image_136 (p : Fin 12) :
    (rows 136).val p = rowForward 136 p := by
  calc
    (rows 136).val p = rowPoint 136 p := (rowPoint_eq 136 p).symm
    _ = rowForward 136 p := by fin_cases p <;> decide +kernel

private theorem transition_check_136 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 136) (generatorPermutation s p) =
      generatorPermutation s (rowForward 136 p) := by
  decide +kernel

private theorem code_encoding_136 :
    code 136 = ∑ p : Fin 12, (rowForward 136 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_136 : code 136 < code 137 := by
  decide +kernel

private theorem row_image_137 (p : Fin 12) :
    (rows 137).val p = rowForward 137 p := by
  calc
    (rows 137).val p = rowPoint 137 p := (rowPoint_eq 137 p).symm
    _ = rowForward 137 p := by fin_cases p <;> decide +kernel

private theorem transition_check_137 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 137) (generatorPermutation s p) =
      generatorPermutation s (rowForward 137 p) := by
  decide +kernel

private theorem code_encoding_137 :
    code 137 = ∑ p : Fin 12, (rowForward 137 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_137 : code 137 < code 138 := by
  decide +kernel

private theorem row_image_138 (p : Fin 12) :
    (rows 138).val p = rowForward 138 p := by
  calc
    (rows 138).val p = rowPoint 138 p := (rowPoint_eq 138 p).symm
    _ = rowForward 138 p := by fin_cases p <;> decide +kernel

private theorem transition_check_138 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 138) (generatorPermutation s p) =
      generatorPermutation s (rowForward 138 p) := by
  decide +kernel

private theorem code_encoding_138 :
    code 138 = ∑ p : Fin 12, (rowForward 138 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_138 : code 138 < code 139 := by
  decide +kernel

private theorem row_image_139 (p : Fin 12) :
    (rows 139).val p = rowForward 139 p := by
  calc
    (rows 139).val p = rowPoint 139 p := (rowPoint_eq 139 p).symm
    _ = rowForward 139 p := by fin_cases p <;> decide +kernel

private theorem transition_check_139 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 139) (generatorPermutation s p) =
      generatorPermutation s (rowForward 139 p) := by
  decide +kernel

private theorem code_encoding_139 :
    code 139 = ∑ p : Fin 12, (rowForward 139 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_139 : code 139 < code 140 := by
  decide +kernel

private theorem row_image_140 (p : Fin 12) :
    (rows 140).val p = rowForward 140 p := by
  calc
    (rows 140).val p = rowPoint 140 p := (rowPoint_eq 140 p).symm
    _ = rowForward 140 p := by fin_cases p <;> decide +kernel

private theorem transition_check_140 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 140) (generatorPermutation s p) =
      generatorPermutation s (rowForward 140 p) := by
  decide +kernel

private theorem code_encoding_140 :
    code 140 = ∑ p : Fin 12, (rowForward 140 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_140 : code 140 < code 141 := by
  decide +kernel

private theorem row_image_141 (p : Fin 12) :
    (rows 141).val p = rowForward 141 p := by
  calc
    (rows 141).val p = rowPoint 141 p := (rowPoint_eq 141 p).symm
    _ = rowForward 141 p := by fin_cases p <;> decide +kernel

private theorem transition_check_141 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 141) (generatorPermutation s p) =
      generatorPermutation s (rowForward 141 p) := by
  decide +kernel

private theorem code_encoding_141 :
    code 141 = ∑ p : Fin 12, (rowForward 141 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_141 : code 141 < code 142 := by
  decide +kernel

private theorem row_image_142 (p : Fin 12) :
    (rows 142).val p = rowForward 142 p := by
  calc
    (rows 142).val p = rowPoint 142 p := (rowPoint_eq 142 p).symm
    _ = rowForward 142 p := by fin_cases p <;> decide +kernel

private theorem transition_check_142 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 142) (generatorPermutation s p) =
      generatorPermutation s (rowForward 142 p) := by
  decide +kernel

private theorem code_encoding_142 :
    code 142 = ∑ p : Fin 12, (rowForward 142 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_142 : code 142 < code 143 := by
  decide +kernel

private theorem row_image_143 (p : Fin 12) :
    (rows 143).val p = rowForward 143 p := by
  calc
    (rows 143).val p = rowPoint 143 p := (rowPoint_eq 143 p).symm
    _ = rowForward 143 p := by fin_cases p <;> decide +kernel

private theorem transition_check_143 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 143) (generatorPermutation s p) =
      generatorPermutation s (rowForward 143 p) := by
  decide +kernel

private theorem code_encoding_143 :
    code 143 = ∑ p : Fin 12, (rowForward 143 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_143 : code 143 < code 144 := by
  decide +kernel

private theorem row_image_144 (p : Fin 12) :
    (rows 144).val p = rowForward 144 p := by
  calc
    (rows 144).val p = rowPoint 144 p := (rowPoint_eq 144 p).symm
    _ = rowForward 144 p := by fin_cases p <;> decide +kernel

private theorem transition_check_144 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 144) (generatorPermutation s p) =
      generatorPermutation s (rowForward 144 p) := by
  decide +kernel

private theorem code_encoding_144 :
    code 144 = ∑ p : Fin 12, (rowForward 144 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_144 : code 144 < code 145 := by
  decide +kernel

private theorem row_image_145 (p : Fin 12) :
    (rows 145).val p = rowForward 145 p := by
  calc
    (rows 145).val p = rowPoint 145 p := (rowPoint_eq 145 p).symm
    _ = rowForward 145 p := by fin_cases p <;> decide +kernel

private theorem transition_check_145 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 145) (generatorPermutation s p) =
      generatorPermutation s (rowForward 145 p) := by
  decide +kernel

private theorem code_encoding_145 :
    code 145 = ∑ p : Fin 12, (rowForward 145 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_145 : code 145 < code 146 := by
  decide +kernel

private theorem row_image_146 (p : Fin 12) :
    (rows 146).val p = rowForward 146 p := by
  calc
    (rows 146).val p = rowPoint 146 p := (rowPoint_eq 146 p).symm
    _ = rowForward 146 p := by fin_cases p <;> decide +kernel

private theorem transition_check_146 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 146) (generatorPermutation s p) =
      generatorPermutation s (rowForward 146 p) := by
  decide +kernel

private theorem code_encoding_146 :
    code 146 = ∑ p : Fin 12, (rowForward 146 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_146 : code 146 < code 147 := by
  decide +kernel

private theorem row_image_147 (p : Fin 12) :
    (rows 147).val p = rowForward 147 p := by
  calc
    (rows 147).val p = rowPoint 147 p := (rowPoint_eq 147 p).symm
    _ = rowForward 147 p := by fin_cases p <;> decide +kernel

private theorem transition_check_147 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 147) (generatorPermutation s p) =
      generatorPermutation s (rowForward 147 p) := by
  decide +kernel

private theorem code_encoding_147 :
    code 147 = ∑ p : Fin 12, (rowForward 147 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_147 : code 147 < code 148 := by
  decide +kernel

private theorem row_image_148 (p : Fin 12) :
    (rows 148).val p = rowForward 148 p := by
  calc
    (rows 148).val p = rowPoint 148 p := (rowPoint_eq 148 p).symm
    _ = rowForward 148 p := by fin_cases p <;> decide +kernel

private theorem transition_check_148 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 148) (generatorPermutation s p) =
      generatorPermutation s (rowForward 148 p) := by
  decide +kernel

private theorem code_encoding_148 :
    code 148 = ∑ p : Fin 12, (rowForward 148 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_148 : code 148 < code 149 := by
  decide +kernel

private theorem row_image_149 (p : Fin 12) :
    (rows 149).val p = rowForward 149 p := by
  calc
    (rows 149).val p = rowPoint 149 p := (rowPoint_eq 149 p).symm
    _ = rowForward 149 p := by fin_cases p <;> decide +kernel

private theorem transition_check_149 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 149) (generatorPermutation s p) =
      generatorPermutation s (rowForward 149 p) := by
  decide +kernel

private theorem code_encoding_149 :
    code 149 = ∑ p : Fin 12, (rowForward 149 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_149 : code 149 < code 150 := by
  decide +kernel

private theorem row_image_150 (p : Fin 12) :
    (rows 150).val p = rowForward 150 p := by
  calc
    (rows 150).val p = rowPoint 150 p := (rowPoint_eq 150 p).symm
    _ = rowForward 150 p := by fin_cases p <;> decide +kernel

private theorem transition_check_150 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 150) (generatorPermutation s p) =
      generatorPermutation s (rowForward 150 p) := by
  decide +kernel

private theorem code_encoding_150 :
    code 150 = ∑ p : Fin 12, (rowForward 150 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_150 : code 150 < code 151 := by
  decide +kernel

private theorem row_image_151 (p : Fin 12) :
    (rows 151).val p = rowForward 151 p := by
  calc
    (rows 151).val p = rowPoint 151 p := (rowPoint_eq 151 p).symm
    _ = rowForward 151 p := by fin_cases p <;> decide +kernel

private theorem transition_check_151 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 151) (generatorPermutation s p) =
      generatorPermutation s (rowForward 151 p) := by
  decide +kernel

private theorem code_encoding_151 :
    code 151 = ∑ p : Fin 12, (rowForward 151 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_151 : code 151 < code 152 := by
  decide +kernel

private theorem row_image_152 (p : Fin 12) :
    (rows 152).val p = rowForward 152 p := by
  calc
    (rows 152).val p = rowPoint 152 p := (rowPoint_eq 152 p).symm
    _ = rowForward 152 p := by fin_cases p <;> decide +kernel

private theorem transition_check_152 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 152) (generatorPermutation s p) =
      generatorPermutation s (rowForward 152 p) := by
  decide +kernel

private theorem code_encoding_152 :
    code 152 = ∑ p : Fin 12, (rowForward 152 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_152 : code 152 < code 153 := by
  decide +kernel

private theorem row_image_153 (p : Fin 12) :
    (rows 153).val p = rowForward 153 p := by
  calc
    (rows 153).val p = rowPoint 153 p := (rowPoint_eq 153 p).symm
    _ = rowForward 153 p := by fin_cases p <;> decide +kernel

private theorem transition_check_153 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 153) (generatorPermutation s p) =
      generatorPermutation s (rowForward 153 p) := by
  decide +kernel

private theorem code_encoding_153 :
    code 153 = ∑ p : Fin 12, (rowForward 153 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_153 : code 153 < code 154 := by
  decide +kernel

private theorem row_image_154 (p : Fin 12) :
    (rows 154).val p = rowForward 154 p := by
  calc
    (rows 154).val p = rowPoint 154 p := (rowPoint_eq 154 p).symm
    _ = rowForward 154 p := by fin_cases p <;> decide +kernel

private theorem transition_check_154 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 154) (generatorPermutation s p) =
      generatorPermutation s (rowForward 154 p) := by
  decide +kernel

private theorem code_encoding_154 :
    code 154 = ∑ p : Fin 12, (rowForward 154 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_154 : code 154 < code 155 := by
  decide +kernel

private theorem row_image_155 (p : Fin 12) :
    (rows 155).val p = rowForward 155 p := by
  calc
    (rows 155).val p = rowPoint 155 p := (rowPoint_eq 155 p).symm
    _ = rowForward 155 p := by fin_cases p <;> decide +kernel

private theorem transition_check_155 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 155) (generatorPermutation s p) =
      generatorPermutation s (rowForward 155 p) := by
  decide +kernel

private theorem code_encoding_155 :
    code 155 = ∑ p : Fin 12, (rowForward 155 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_155 : code 155 < code 156 := by
  decide +kernel

private theorem row_image_156 (p : Fin 12) :
    (rows 156).val p = rowForward 156 p := by
  calc
    (rows 156).val p = rowPoint 156 p := (rowPoint_eq 156 p).symm
    _ = rowForward 156 p := by fin_cases p <;> decide +kernel

private theorem transition_check_156 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 156) (generatorPermutation s p) =
      generatorPermutation s (rowForward 156 p) := by
  decide +kernel

private theorem code_encoding_156 :
    code 156 = ∑ p : Fin 12, (rowForward 156 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_156 : code 156 < code 157 := by
  decide +kernel

private theorem row_image_157 (p : Fin 12) :
    (rows 157).val p = rowForward 157 p := by
  calc
    (rows 157).val p = rowPoint 157 p := (rowPoint_eq 157 p).symm
    _ = rowForward 157 p := by fin_cases p <;> decide +kernel

private theorem transition_check_157 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 157) (generatorPermutation s p) =
      generatorPermutation s (rowForward 157 p) := by
  decide +kernel

private theorem code_encoding_157 :
    code 157 = ∑ p : Fin 12, (rowForward 157 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_157 : code 157 < code 158 := by
  decide +kernel

private theorem row_image_158 (p : Fin 12) :
    (rows 158).val p = rowForward 158 p := by
  calc
    (rows 158).val p = rowPoint 158 p := (rowPoint_eq 158 p).symm
    _ = rowForward 158 p := by fin_cases p <;> decide +kernel

private theorem transition_check_158 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 158) (generatorPermutation s p) =
      generatorPermutation s (rowForward 158 p) := by
  decide +kernel

private theorem code_encoding_158 :
    code 158 = ∑ p : Fin 12, (rowForward 158 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_158 : code 158 < code 159 := by
  decide +kernel

private theorem row_image_159 (p : Fin 12) :
    (rows 159).val p = rowForward 159 p := by
  calc
    (rows 159).val p = rowPoint 159 p := (rowPoint_eq 159 p).symm
    _ = rowForward 159 p := by fin_cases p <;> decide +kernel

private theorem transition_check_159 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 159) (generatorPermutation s p) =
      generatorPermutation s (rowForward 159 p) := by
  decide +kernel

private theorem code_encoding_159 :
    code 159 = ∑ p : Fin 12, (rowForward 159 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_159 : code 159 < code 160 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (128 : Fin 495) from rfl))
      (row_image_128 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (129 : Fin 495) from rfl))
      (row_image_129 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (130 : Fin 495) from rfl))
      (row_image_130 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (131 : Fin 495) from rfl))
      (row_image_131 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (132 : Fin 495) from rfl))
      (row_image_132 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (133 : Fin 495) from rfl))
      (row_image_133 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (134 : Fin 495) from rfl))
      (row_image_134 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (135 : Fin 495) from rfl))
      (row_image_135 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (136 : Fin 495) from rfl))
      (row_image_136 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (137 : Fin 495) from rfl))
      (row_image_137 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (138 : Fin 495) from rfl))
      (row_image_138 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (139 : Fin 495) from rfl))
      (row_image_139 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (140 : Fin 495) from rfl))
      (row_image_140 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (141 : Fin 495) from rfl))
      (row_image_141 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (142 : Fin 495) from rfl))
      (row_image_142 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (143 : Fin 495) from rfl))
      (row_image_143 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (144 : Fin 495) from rfl))
      (row_image_144 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (145 : Fin 495) from rfl))
      (row_image_145 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (146 : Fin 495) from rfl))
      (row_image_146 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (147 : Fin 495) from rfl))
      (row_image_147 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (148 : Fin 495) from rfl))
      (row_image_148 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (149 : Fin 495) from rfl))
      (row_image_149 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (150 : Fin 495) from rfl))
      (row_image_150 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (151 : Fin 495) from rfl))
      (row_image_151 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (152 : Fin 495) from rfl))
      (row_image_152 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (153 : Fin 495) from rfl))
      (row_image_153 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (154 : Fin 495) from rfl))
      (row_image_154 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (155 : Fin 495) from rfl))
      (row_image_155 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (156 : Fin 495) from rfl))
      (row_image_156 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (157 : Fin 495) from rfl))
      (row_image_157 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (158 : Fin 495) from rfl))
      (row_image_158 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (159 : Fin 495) from rfl))
      (row_image_159 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (128 : Fin 495) from rfl))
      (transition_check_128 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (129 : Fin 495) from rfl))
      (transition_check_129 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (130 : Fin 495) from rfl))
      (transition_check_130 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (131 : Fin 495) from rfl))
      (transition_check_131 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (132 : Fin 495) from rfl))
      (transition_check_132 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (133 : Fin 495) from rfl))
      (transition_check_133 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (134 : Fin 495) from rfl))
      (transition_check_134 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (135 : Fin 495) from rfl))
      (transition_check_135 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (136 : Fin 495) from rfl))
      (transition_check_136 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (137 : Fin 495) from rfl))
      (transition_check_137 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (138 : Fin 495) from rfl))
      (transition_check_138 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (139 : Fin 495) from rfl))
      (transition_check_139 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (140 : Fin 495) from rfl))
      (transition_check_140 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (141 : Fin 495) from rfl))
      (transition_check_141 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (142 : Fin 495) from rfl))
      (transition_check_142 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (143 : Fin 495) from rfl))
      (transition_check_143 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (144 : Fin 495) from rfl))
      (transition_check_144 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (145 : Fin 495) from rfl))
      (transition_check_145 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (146 : Fin 495) from rfl))
      (transition_check_146 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (147 : Fin 495) from rfl))
      (transition_check_147 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (148 : Fin 495) from rfl))
      (transition_check_148 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (149 : Fin 495) from rfl))
      (transition_check_149 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (150 : Fin 495) from rfl))
      (transition_check_150 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (151 : Fin 495) from rfl))
      (transition_check_151 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (152 : Fin 495) from rfl))
      (transition_check_152 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (153 : Fin 495) from rfl))
      (transition_check_153 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (154 : Fin 495) from rfl))
      (transition_check_154 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (155 : Fin 495) from rfl))
      (transition_check_155 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (156 : Fin 495) from rfl))
      (transition_check_156 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (157 : Fin 495) from rfl))
      (transition_check_157 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (158 : Fin 495) from rfl))
      (transition_check_158 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (159 : Fin 495) from rfl))
      (transition_check_159 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (128 : Fin 495) from rfl))
      code_encoding_128
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (129 : Fin 495) from rfl))
      code_encoding_129
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (130 : Fin 495) from rfl))
      code_encoding_130
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (131 : Fin 495) from rfl))
      code_encoding_131
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (132 : Fin 495) from rfl))
      code_encoding_132
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (133 : Fin 495) from rfl))
      code_encoding_133
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (134 : Fin 495) from rfl))
      code_encoding_134
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (135 : Fin 495) from rfl))
      code_encoding_135
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (136 : Fin 495) from rfl))
      code_encoding_136
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (137 : Fin 495) from rfl))
      code_encoding_137
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (138 : Fin 495) from rfl))
      code_encoding_138
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (139 : Fin 495) from rfl))
      code_encoding_139
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (140 : Fin 495) from rfl))
      code_encoding_140
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (141 : Fin 495) from rfl))
      code_encoding_141
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (142 : Fin 495) from rfl))
      code_encoding_142
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (143 : Fin 495) from rfl))
      code_encoding_143
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (144 : Fin 495) from rfl))
      code_encoding_144
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (145 : Fin 495) from rfl))
      code_encoding_145
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (146 : Fin 495) from rfl))
      code_encoding_146
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (147 : Fin 495) from rfl))
      code_encoding_147
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (148 : Fin 495) from rfl))
      code_encoding_148
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (149 : Fin 495) from rfl))
      code_encoding_149
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (150 : Fin 495) from rfl))
      code_encoding_150
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (151 : Fin 495) from rfl))
      code_encoding_151
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (152 : Fin 495) from rfl))
      code_encoding_152
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (153 : Fin 495) from rfl))
      code_encoding_153
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (154 : Fin 495) from rfl))
      code_encoding_154
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (155 : Fin 495) from rfl))
      code_encoding_155
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (156 : Fin 495) from rfl))
      code_encoding_156
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (157 : Fin 495) from rfl))
      code_encoding_157
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (158 : Fin 495) from rfl))
      code_encoding_158
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (159 : Fin 495) from rfl))
      code_encoding_159

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (128 : Fin 495) from rfl))
    intro h
    exact code_adjacent_128
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (129 : Fin 495) from rfl))
    intro h
    exact code_adjacent_129
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (130 : Fin 495) from rfl))
    intro h
    exact code_adjacent_130
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (131 : Fin 495) from rfl))
    intro h
    exact code_adjacent_131
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (132 : Fin 495) from rfl))
    intro h
    exact code_adjacent_132
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (133 : Fin 495) from rfl))
    intro h
    exact code_adjacent_133
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (134 : Fin 495) from rfl))
    intro h
    exact code_adjacent_134
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (135 : Fin 495) from rfl))
    intro h
    exact code_adjacent_135
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (136 : Fin 495) from rfl))
    intro h
    exact code_adjacent_136
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (137 : Fin 495) from rfl))
    intro h
    exact code_adjacent_137
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (138 : Fin 495) from rfl))
    intro h
    exact code_adjacent_138
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (139 : Fin 495) from rfl))
    intro h
    exact code_adjacent_139
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (140 : Fin 495) from rfl))
    intro h
    exact code_adjacent_140
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (141 : Fin 495) from rfl))
    intro h
    exact code_adjacent_141
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (142 : Fin 495) from rfl))
    intro h
    exact code_adjacent_142
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (143 : Fin 495) from rfl))
    intro h
    exact code_adjacent_143
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (144 : Fin 495) from rfl))
    intro h
    exact code_adjacent_144
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (145 : Fin 495) from rfl))
    intro h
    exact code_adjacent_145
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (146 : Fin 495) from rfl))
    intro h
    exact code_adjacent_146
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (147 : Fin 495) from rfl))
    intro h
    exact code_adjacent_147
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (148 : Fin 495) from rfl))
    intro h
    exact code_adjacent_148
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (149 : Fin 495) from rfl))
    intro h
    exact code_adjacent_149
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (150 : Fin 495) from rfl))
    intro h
    exact code_adjacent_150
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (151 : Fin 495) from rfl))
    intro h
    exact code_adjacent_151
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (152 : Fin 495) from rfl))
    intro h
    exact code_adjacent_152
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (153 : Fin 495) from rfl))
    intro h
    exact code_adjacent_153
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (154 : Fin 495) from rfl))
    intro h
    exact code_adjacent_154
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (155 : Fin 495) from rfl))
    intro h
    exact code_adjacent_155
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (156 : Fin 495) from rfl))
    intro h
    exact code_adjacent_156
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (157 : Fin 495) from rfl))
    intro h
    exact code_adjacent_157
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (158 : Fin 495) from rfl))
    intro h
    exact code_adjacent_158
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (159 : Fin 495) from rfl))
    intro h
    exact code_adjacent_159

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock04

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows160..191.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock05
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨160+i.val,by omega⟩

private theorem row_image_160 (p : Fin 12) :
    (rows 160).val p = rowForward 160 p := by
  calc
    (rows 160).val p = rowPoint 160 p := (rowPoint_eq 160 p).symm
    _ = rowForward 160 p := by fin_cases p <;> decide +kernel

private theorem transition_check_160 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 160) (generatorPermutation s p) =
      generatorPermutation s (rowForward 160 p) := by
  decide +kernel

private theorem code_encoding_160 :
    code 160 = ∑ p : Fin 12, (rowForward 160 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_160 : code 160 < code 161 := by
  decide +kernel

private theorem row_image_161 (p : Fin 12) :
    (rows 161).val p = rowForward 161 p := by
  calc
    (rows 161).val p = rowPoint 161 p := (rowPoint_eq 161 p).symm
    _ = rowForward 161 p := by fin_cases p <;> decide +kernel

private theorem transition_check_161 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 161) (generatorPermutation s p) =
      generatorPermutation s (rowForward 161 p) := by
  decide +kernel

private theorem code_encoding_161 :
    code 161 = ∑ p : Fin 12, (rowForward 161 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_161 : code 161 < code 162 := by
  decide +kernel

private theorem row_image_162 (p : Fin 12) :
    (rows 162).val p = rowForward 162 p := by
  calc
    (rows 162).val p = rowPoint 162 p := (rowPoint_eq 162 p).symm
    _ = rowForward 162 p := by fin_cases p <;> decide +kernel

private theorem transition_check_162 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 162) (generatorPermutation s p) =
      generatorPermutation s (rowForward 162 p) := by
  decide +kernel

private theorem code_encoding_162 :
    code 162 = ∑ p : Fin 12, (rowForward 162 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_162 : code 162 < code 163 := by
  decide +kernel

private theorem row_image_163 (p : Fin 12) :
    (rows 163).val p = rowForward 163 p := by
  calc
    (rows 163).val p = rowPoint 163 p := (rowPoint_eq 163 p).symm
    _ = rowForward 163 p := by fin_cases p <;> decide +kernel

private theorem transition_check_163 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 163) (generatorPermutation s p) =
      generatorPermutation s (rowForward 163 p) := by
  decide +kernel

private theorem code_encoding_163 :
    code 163 = ∑ p : Fin 12, (rowForward 163 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_163 : code 163 < code 164 := by
  decide +kernel

private theorem row_image_164 (p : Fin 12) :
    (rows 164).val p = rowForward 164 p := by
  calc
    (rows 164).val p = rowPoint 164 p := (rowPoint_eq 164 p).symm
    _ = rowForward 164 p := by fin_cases p <;> decide +kernel

private theorem transition_check_164 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 164) (generatorPermutation s p) =
      generatorPermutation s (rowForward 164 p) := by
  decide +kernel

private theorem code_encoding_164 :
    code 164 = ∑ p : Fin 12, (rowForward 164 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_164 : code 164 < code 165 := by
  decide +kernel

private theorem row_image_165 (p : Fin 12) :
    (rows 165).val p = rowForward 165 p := by
  calc
    (rows 165).val p = rowPoint 165 p := (rowPoint_eq 165 p).symm
    _ = rowForward 165 p := by fin_cases p <;> decide +kernel

private theorem transition_check_165 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 165) (generatorPermutation s p) =
      generatorPermutation s (rowForward 165 p) := by
  decide +kernel

private theorem code_encoding_165 :
    code 165 = ∑ p : Fin 12, (rowForward 165 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_165 : code 165 < code 166 := by
  decide +kernel

private theorem row_image_166 (p : Fin 12) :
    (rows 166).val p = rowForward 166 p := by
  calc
    (rows 166).val p = rowPoint 166 p := (rowPoint_eq 166 p).symm
    _ = rowForward 166 p := by fin_cases p <;> decide +kernel

private theorem transition_check_166 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 166) (generatorPermutation s p) =
      generatorPermutation s (rowForward 166 p) := by
  decide +kernel

private theorem code_encoding_166 :
    code 166 = ∑ p : Fin 12, (rowForward 166 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_166 : code 166 < code 167 := by
  decide +kernel

private theorem row_image_167 (p : Fin 12) :
    (rows 167).val p = rowForward 167 p := by
  calc
    (rows 167).val p = rowPoint 167 p := (rowPoint_eq 167 p).symm
    _ = rowForward 167 p := by fin_cases p <;> decide +kernel

private theorem transition_check_167 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 167) (generatorPermutation s p) =
      generatorPermutation s (rowForward 167 p) := by
  decide +kernel

private theorem code_encoding_167 :
    code 167 = ∑ p : Fin 12, (rowForward 167 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_167 : code 167 < code 168 := by
  decide +kernel

private theorem row_image_168 (p : Fin 12) :
    (rows 168).val p = rowForward 168 p := by
  calc
    (rows 168).val p = rowPoint 168 p := (rowPoint_eq 168 p).symm
    _ = rowForward 168 p := by fin_cases p <;> decide +kernel

private theorem transition_check_168 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 168) (generatorPermutation s p) =
      generatorPermutation s (rowForward 168 p) := by
  decide +kernel

private theorem code_encoding_168 :
    code 168 = ∑ p : Fin 12, (rowForward 168 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_168 : code 168 < code 169 := by
  decide +kernel

private theorem row_image_169 (p : Fin 12) :
    (rows 169).val p = rowForward 169 p := by
  calc
    (rows 169).val p = rowPoint 169 p := (rowPoint_eq 169 p).symm
    _ = rowForward 169 p := by fin_cases p <;> decide +kernel

private theorem transition_check_169 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 169) (generatorPermutation s p) =
      generatorPermutation s (rowForward 169 p) := by
  decide +kernel

private theorem code_encoding_169 :
    code 169 = ∑ p : Fin 12, (rowForward 169 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_169 : code 169 < code 170 := by
  decide +kernel

private theorem row_image_170 (p : Fin 12) :
    (rows 170).val p = rowForward 170 p := by
  calc
    (rows 170).val p = rowPoint 170 p := (rowPoint_eq 170 p).symm
    _ = rowForward 170 p := by fin_cases p <;> decide +kernel

private theorem transition_check_170 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 170) (generatorPermutation s p) =
      generatorPermutation s (rowForward 170 p) := by
  decide +kernel

private theorem code_encoding_170 :
    code 170 = ∑ p : Fin 12, (rowForward 170 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_170 : code 170 < code 171 := by
  decide +kernel

private theorem row_image_171 (p : Fin 12) :
    (rows 171).val p = rowForward 171 p := by
  calc
    (rows 171).val p = rowPoint 171 p := (rowPoint_eq 171 p).symm
    _ = rowForward 171 p := by fin_cases p <;> decide +kernel

private theorem transition_check_171 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 171) (generatorPermutation s p) =
      generatorPermutation s (rowForward 171 p) := by
  decide +kernel

private theorem code_encoding_171 :
    code 171 = ∑ p : Fin 12, (rowForward 171 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_171 : code 171 < code 172 := by
  decide +kernel

private theorem row_image_172 (p : Fin 12) :
    (rows 172).val p = rowForward 172 p := by
  calc
    (rows 172).val p = rowPoint 172 p := (rowPoint_eq 172 p).symm
    _ = rowForward 172 p := by fin_cases p <;> decide +kernel

private theorem transition_check_172 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 172) (generatorPermutation s p) =
      generatorPermutation s (rowForward 172 p) := by
  decide +kernel

private theorem code_encoding_172 :
    code 172 = ∑ p : Fin 12, (rowForward 172 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_172 : code 172 < code 173 := by
  decide +kernel

private theorem row_image_173 (p : Fin 12) :
    (rows 173).val p = rowForward 173 p := by
  calc
    (rows 173).val p = rowPoint 173 p := (rowPoint_eq 173 p).symm
    _ = rowForward 173 p := by fin_cases p <;> decide +kernel

private theorem transition_check_173 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 173) (generatorPermutation s p) =
      generatorPermutation s (rowForward 173 p) := by
  decide +kernel

private theorem code_encoding_173 :
    code 173 = ∑ p : Fin 12, (rowForward 173 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_173 : code 173 < code 174 := by
  decide +kernel

private theorem row_image_174 (p : Fin 12) :
    (rows 174).val p = rowForward 174 p := by
  calc
    (rows 174).val p = rowPoint 174 p := (rowPoint_eq 174 p).symm
    _ = rowForward 174 p := by fin_cases p <;> decide +kernel

private theorem transition_check_174 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 174) (generatorPermutation s p) =
      generatorPermutation s (rowForward 174 p) := by
  decide +kernel

private theorem code_encoding_174 :
    code 174 = ∑ p : Fin 12, (rowForward 174 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_174 : code 174 < code 175 := by
  decide +kernel

private theorem row_image_175 (p : Fin 12) :
    (rows 175).val p = rowForward 175 p := by
  calc
    (rows 175).val p = rowPoint 175 p := (rowPoint_eq 175 p).symm
    _ = rowForward 175 p := by fin_cases p <;> decide +kernel

private theorem transition_check_175 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 175) (generatorPermutation s p) =
      generatorPermutation s (rowForward 175 p) := by
  decide +kernel

private theorem code_encoding_175 :
    code 175 = ∑ p : Fin 12, (rowForward 175 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_175 : code 175 < code 176 := by
  decide +kernel

private theorem row_image_176 (p : Fin 12) :
    (rows 176).val p = rowForward 176 p := by
  calc
    (rows 176).val p = rowPoint 176 p := (rowPoint_eq 176 p).symm
    _ = rowForward 176 p := by fin_cases p <;> decide +kernel

private theorem transition_check_176 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 176) (generatorPermutation s p) =
      generatorPermutation s (rowForward 176 p) := by
  decide +kernel

private theorem code_encoding_176 :
    code 176 = ∑ p : Fin 12, (rowForward 176 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_176 : code 176 < code 177 := by
  decide +kernel

private theorem row_image_177 (p : Fin 12) :
    (rows 177).val p = rowForward 177 p := by
  calc
    (rows 177).val p = rowPoint 177 p := (rowPoint_eq 177 p).symm
    _ = rowForward 177 p := by fin_cases p <;> decide +kernel

private theorem transition_check_177 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 177) (generatorPermutation s p) =
      generatorPermutation s (rowForward 177 p) := by
  decide +kernel

private theorem code_encoding_177 :
    code 177 = ∑ p : Fin 12, (rowForward 177 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_177 : code 177 < code 178 := by
  decide +kernel

private theorem row_image_178 (p : Fin 12) :
    (rows 178).val p = rowForward 178 p := by
  calc
    (rows 178).val p = rowPoint 178 p := (rowPoint_eq 178 p).symm
    _ = rowForward 178 p := by fin_cases p <;> decide +kernel

private theorem transition_check_178 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 178) (generatorPermutation s p) =
      generatorPermutation s (rowForward 178 p) := by
  decide +kernel

private theorem code_encoding_178 :
    code 178 = ∑ p : Fin 12, (rowForward 178 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_178 : code 178 < code 179 := by
  decide +kernel

private theorem row_image_179 (p : Fin 12) :
    (rows 179).val p = rowForward 179 p := by
  calc
    (rows 179).val p = rowPoint 179 p := (rowPoint_eq 179 p).symm
    _ = rowForward 179 p := by fin_cases p <;> decide +kernel

private theorem transition_check_179 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 179) (generatorPermutation s p) =
      generatorPermutation s (rowForward 179 p) := by
  decide +kernel

private theorem code_encoding_179 :
    code 179 = ∑ p : Fin 12, (rowForward 179 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_179 : code 179 < code 180 := by
  decide +kernel

private theorem row_image_180 (p : Fin 12) :
    (rows 180).val p = rowForward 180 p := by
  calc
    (rows 180).val p = rowPoint 180 p := (rowPoint_eq 180 p).symm
    _ = rowForward 180 p := by fin_cases p <;> decide +kernel

private theorem transition_check_180 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 180) (generatorPermutation s p) =
      generatorPermutation s (rowForward 180 p) := by
  decide +kernel

private theorem code_encoding_180 :
    code 180 = ∑ p : Fin 12, (rowForward 180 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_180 : code 180 < code 181 := by
  decide +kernel

private theorem row_image_181 (p : Fin 12) :
    (rows 181).val p = rowForward 181 p := by
  calc
    (rows 181).val p = rowPoint 181 p := (rowPoint_eq 181 p).symm
    _ = rowForward 181 p := by fin_cases p <;> decide +kernel

private theorem transition_check_181 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 181) (generatorPermutation s p) =
      generatorPermutation s (rowForward 181 p) := by
  decide +kernel

private theorem code_encoding_181 :
    code 181 = ∑ p : Fin 12, (rowForward 181 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_181 : code 181 < code 182 := by
  decide +kernel

private theorem row_image_182 (p : Fin 12) :
    (rows 182).val p = rowForward 182 p := by
  calc
    (rows 182).val p = rowPoint 182 p := (rowPoint_eq 182 p).symm
    _ = rowForward 182 p := by fin_cases p <;> decide +kernel

private theorem transition_check_182 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 182) (generatorPermutation s p) =
      generatorPermutation s (rowForward 182 p) := by
  decide +kernel

private theorem code_encoding_182 :
    code 182 = ∑ p : Fin 12, (rowForward 182 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_182 : code 182 < code 183 := by
  decide +kernel

private theorem row_image_183 (p : Fin 12) :
    (rows 183).val p = rowForward 183 p := by
  calc
    (rows 183).val p = rowPoint 183 p := (rowPoint_eq 183 p).symm
    _ = rowForward 183 p := by fin_cases p <;> decide +kernel

private theorem transition_check_183 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 183) (generatorPermutation s p) =
      generatorPermutation s (rowForward 183 p) := by
  decide +kernel

private theorem code_encoding_183 :
    code 183 = ∑ p : Fin 12, (rowForward 183 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_183 : code 183 < code 184 := by
  decide +kernel

private theorem row_image_184 (p : Fin 12) :
    (rows 184).val p = rowForward 184 p := by
  calc
    (rows 184).val p = rowPoint 184 p := (rowPoint_eq 184 p).symm
    _ = rowForward 184 p := by fin_cases p <;> decide +kernel

private theorem transition_check_184 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 184) (generatorPermutation s p) =
      generatorPermutation s (rowForward 184 p) := by
  decide +kernel

private theorem code_encoding_184 :
    code 184 = ∑ p : Fin 12, (rowForward 184 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_184 : code 184 < code 185 := by
  decide +kernel

private theorem row_image_185 (p : Fin 12) :
    (rows 185).val p = rowForward 185 p := by
  calc
    (rows 185).val p = rowPoint 185 p := (rowPoint_eq 185 p).symm
    _ = rowForward 185 p := by fin_cases p <;> decide +kernel

private theorem transition_check_185 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 185) (generatorPermutation s p) =
      generatorPermutation s (rowForward 185 p) := by
  decide +kernel

private theorem code_encoding_185 :
    code 185 = ∑ p : Fin 12, (rowForward 185 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_185 : code 185 < code 186 := by
  decide +kernel

private theorem row_image_186 (p : Fin 12) :
    (rows 186).val p = rowForward 186 p := by
  calc
    (rows 186).val p = rowPoint 186 p := (rowPoint_eq 186 p).symm
    _ = rowForward 186 p := by fin_cases p <;> decide +kernel

private theorem transition_check_186 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 186) (generatorPermutation s p) =
      generatorPermutation s (rowForward 186 p) := by
  decide +kernel

private theorem code_encoding_186 :
    code 186 = ∑ p : Fin 12, (rowForward 186 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_186 : code 186 < code 187 := by
  decide +kernel

private theorem row_image_187 (p : Fin 12) :
    (rows 187).val p = rowForward 187 p := by
  calc
    (rows 187).val p = rowPoint 187 p := (rowPoint_eq 187 p).symm
    _ = rowForward 187 p := by fin_cases p <;> decide +kernel

private theorem transition_check_187 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 187) (generatorPermutation s p) =
      generatorPermutation s (rowForward 187 p) := by
  decide +kernel

private theorem code_encoding_187 :
    code 187 = ∑ p : Fin 12, (rowForward 187 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_187 : code 187 < code 188 := by
  decide +kernel

private theorem row_image_188 (p : Fin 12) :
    (rows 188).val p = rowForward 188 p := by
  calc
    (rows 188).val p = rowPoint 188 p := (rowPoint_eq 188 p).symm
    _ = rowForward 188 p := by fin_cases p <;> decide +kernel

private theorem transition_check_188 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 188) (generatorPermutation s p) =
      generatorPermutation s (rowForward 188 p) := by
  decide +kernel

private theorem code_encoding_188 :
    code 188 = ∑ p : Fin 12, (rowForward 188 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_188 : code 188 < code 189 := by
  decide +kernel

private theorem row_image_189 (p : Fin 12) :
    (rows 189).val p = rowForward 189 p := by
  calc
    (rows 189).val p = rowPoint 189 p := (rowPoint_eq 189 p).symm
    _ = rowForward 189 p := by fin_cases p <;> decide +kernel

private theorem transition_check_189 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 189) (generatorPermutation s p) =
      generatorPermutation s (rowForward 189 p) := by
  decide +kernel

private theorem code_encoding_189 :
    code 189 = ∑ p : Fin 12, (rowForward 189 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_189 : code 189 < code 190 := by
  decide +kernel

private theorem row_image_190 (p : Fin 12) :
    (rows 190).val p = rowForward 190 p := by
  calc
    (rows 190).val p = rowPoint 190 p := (rowPoint_eq 190 p).symm
    _ = rowForward 190 p := by fin_cases p <;> decide +kernel

private theorem transition_check_190 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 190) (generatorPermutation s p) =
      generatorPermutation s (rowForward 190 p) := by
  decide +kernel

private theorem code_encoding_190 :
    code 190 = ∑ p : Fin 12, (rowForward 190 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_190 : code 190 < code 191 := by
  decide +kernel

private theorem row_image_191 (p : Fin 12) :
    (rows 191).val p = rowForward 191 p := by
  calc
    (rows 191).val p = rowPoint 191 p := (rowPoint_eq 191 p).symm
    _ = rowForward 191 p := by fin_cases p <;> decide +kernel

private theorem transition_check_191 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 191) (generatorPermutation s p) =
      generatorPermutation s (rowForward 191 p) := by
  decide +kernel

private theorem code_encoding_191 :
    code 191 = ∑ p : Fin 12, (rowForward 191 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_191 : code 191 < code 192 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (160 : Fin 495) from rfl))
      (row_image_160 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (161 : Fin 495) from rfl))
      (row_image_161 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (162 : Fin 495) from rfl))
      (row_image_162 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (163 : Fin 495) from rfl))
      (row_image_163 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (164 : Fin 495) from rfl))
      (row_image_164 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (165 : Fin 495) from rfl))
      (row_image_165 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (166 : Fin 495) from rfl))
      (row_image_166 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (167 : Fin 495) from rfl))
      (row_image_167 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (168 : Fin 495) from rfl))
      (row_image_168 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (169 : Fin 495) from rfl))
      (row_image_169 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (170 : Fin 495) from rfl))
      (row_image_170 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (171 : Fin 495) from rfl))
      (row_image_171 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (172 : Fin 495) from rfl))
      (row_image_172 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (173 : Fin 495) from rfl))
      (row_image_173 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (174 : Fin 495) from rfl))
      (row_image_174 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (175 : Fin 495) from rfl))
      (row_image_175 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (176 : Fin 495) from rfl))
      (row_image_176 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (177 : Fin 495) from rfl))
      (row_image_177 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (178 : Fin 495) from rfl))
      (row_image_178 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (179 : Fin 495) from rfl))
      (row_image_179 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (180 : Fin 495) from rfl))
      (row_image_180 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (181 : Fin 495) from rfl))
      (row_image_181 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (182 : Fin 495) from rfl))
      (row_image_182 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (183 : Fin 495) from rfl))
      (row_image_183 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (184 : Fin 495) from rfl))
      (row_image_184 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (185 : Fin 495) from rfl))
      (row_image_185 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (186 : Fin 495) from rfl))
      (row_image_186 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (187 : Fin 495) from rfl))
      (row_image_187 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (188 : Fin 495) from rfl))
      (row_image_188 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (189 : Fin 495) from rfl))
      (row_image_189 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (190 : Fin 495) from rfl))
      (row_image_190 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (191 : Fin 495) from rfl))
      (row_image_191 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (160 : Fin 495) from rfl))
      (transition_check_160 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (161 : Fin 495) from rfl))
      (transition_check_161 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (162 : Fin 495) from rfl))
      (transition_check_162 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (163 : Fin 495) from rfl))
      (transition_check_163 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (164 : Fin 495) from rfl))
      (transition_check_164 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (165 : Fin 495) from rfl))
      (transition_check_165 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (166 : Fin 495) from rfl))
      (transition_check_166 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (167 : Fin 495) from rfl))
      (transition_check_167 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (168 : Fin 495) from rfl))
      (transition_check_168 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (169 : Fin 495) from rfl))
      (transition_check_169 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (170 : Fin 495) from rfl))
      (transition_check_170 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (171 : Fin 495) from rfl))
      (transition_check_171 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (172 : Fin 495) from rfl))
      (transition_check_172 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (173 : Fin 495) from rfl))
      (transition_check_173 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (174 : Fin 495) from rfl))
      (transition_check_174 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (175 : Fin 495) from rfl))
      (transition_check_175 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (176 : Fin 495) from rfl))
      (transition_check_176 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (177 : Fin 495) from rfl))
      (transition_check_177 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (178 : Fin 495) from rfl))
      (transition_check_178 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (179 : Fin 495) from rfl))
      (transition_check_179 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (180 : Fin 495) from rfl))
      (transition_check_180 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (181 : Fin 495) from rfl))
      (transition_check_181 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (182 : Fin 495) from rfl))
      (transition_check_182 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (183 : Fin 495) from rfl))
      (transition_check_183 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (184 : Fin 495) from rfl))
      (transition_check_184 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (185 : Fin 495) from rfl))
      (transition_check_185 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (186 : Fin 495) from rfl))
      (transition_check_186 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (187 : Fin 495) from rfl))
      (transition_check_187 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (188 : Fin 495) from rfl))
      (transition_check_188 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (189 : Fin 495) from rfl))
      (transition_check_189 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (190 : Fin 495) from rfl))
      (transition_check_190 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (191 : Fin 495) from rfl))
      (transition_check_191 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (160 : Fin 495) from rfl))
      code_encoding_160
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (161 : Fin 495) from rfl))
      code_encoding_161
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (162 : Fin 495) from rfl))
      code_encoding_162
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (163 : Fin 495) from rfl))
      code_encoding_163
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (164 : Fin 495) from rfl))
      code_encoding_164
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (165 : Fin 495) from rfl))
      code_encoding_165
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (166 : Fin 495) from rfl))
      code_encoding_166
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (167 : Fin 495) from rfl))
      code_encoding_167
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (168 : Fin 495) from rfl))
      code_encoding_168
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (169 : Fin 495) from rfl))
      code_encoding_169
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (170 : Fin 495) from rfl))
      code_encoding_170
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (171 : Fin 495) from rfl))
      code_encoding_171
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (172 : Fin 495) from rfl))
      code_encoding_172
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (173 : Fin 495) from rfl))
      code_encoding_173
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (174 : Fin 495) from rfl))
      code_encoding_174
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (175 : Fin 495) from rfl))
      code_encoding_175
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (176 : Fin 495) from rfl))
      code_encoding_176
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (177 : Fin 495) from rfl))
      code_encoding_177
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (178 : Fin 495) from rfl))
      code_encoding_178
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (179 : Fin 495) from rfl))
      code_encoding_179
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (180 : Fin 495) from rfl))
      code_encoding_180
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (181 : Fin 495) from rfl))
      code_encoding_181
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (182 : Fin 495) from rfl))
      code_encoding_182
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (183 : Fin 495) from rfl))
      code_encoding_183
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (184 : Fin 495) from rfl))
      code_encoding_184
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (185 : Fin 495) from rfl))
      code_encoding_185
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (186 : Fin 495) from rfl))
      code_encoding_186
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (187 : Fin 495) from rfl))
      code_encoding_187
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (188 : Fin 495) from rfl))
      code_encoding_188
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (189 : Fin 495) from rfl))
      code_encoding_189
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (190 : Fin 495) from rfl))
      code_encoding_190
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (191 : Fin 495) from rfl))
      code_encoding_191

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (160 : Fin 495) from rfl))
    intro h
    exact code_adjacent_160
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (161 : Fin 495) from rfl))
    intro h
    exact code_adjacent_161
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (162 : Fin 495) from rfl))
    intro h
    exact code_adjacent_162
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (163 : Fin 495) from rfl))
    intro h
    exact code_adjacent_163
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (164 : Fin 495) from rfl))
    intro h
    exact code_adjacent_164
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (165 : Fin 495) from rfl))
    intro h
    exact code_adjacent_165
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (166 : Fin 495) from rfl))
    intro h
    exact code_adjacent_166
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (167 : Fin 495) from rfl))
    intro h
    exact code_adjacent_167
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (168 : Fin 495) from rfl))
    intro h
    exact code_adjacent_168
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (169 : Fin 495) from rfl))
    intro h
    exact code_adjacent_169
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (170 : Fin 495) from rfl))
    intro h
    exact code_adjacent_170
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (171 : Fin 495) from rfl))
    intro h
    exact code_adjacent_171
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (172 : Fin 495) from rfl))
    intro h
    exact code_adjacent_172
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (173 : Fin 495) from rfl))
    intro h
    exact code_adjacent_173
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (174 : Fin 495) from rfl))
    intro h
    exact code_adjacent_174
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (175 : Fin 495) from rfl))
    intro h
    exact code_adjacent_175
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (176 : Fin 495) from rfl))
    intro h
    exact code_adjacent_176
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (177 : Fin 495) from rfl))
    intro h
    exact code_adjacent_177
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (178 : Fin 495) from rfl))
    intro h
    exact code_adjacent_178
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (179 : Fin 495) from rfl))
    intro h
    exact code_adjacent_179
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (180 : Fin 495) from rfl))
    intro h
    exact code_adjacent_180
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (181 : Fin 495) from rfl))
    intro h
    exact code_adjacent_181
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (182 : Fin 495) from rfl))
    intro h
    exact code_adjacent_182
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (183 : Fin 495) from rfl))
    intro h
    exact code_adjacent_183
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (184 : Fin 495) from rfl))
    intro h
    exact code_adjacent_184
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (185 : Fin 495) from rfl))
    intro h
    exact code_adjacent_185
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (186 : Fin 495) from rfl))
    intro h
    exact code_adjacent_186
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (187 : Fin 495) from rfl))
    intro h
    exact code_adjacent_187
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (188 : Fin 495) from rfl))
    intro h
    exact code_adjacent_188
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (189 : Fin 495) from rfl))
    intro h
    exact code_adjacent_189
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (190 : Fin 495) from rfl))
    intro h
    exact code_adjacent_190
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (191 : Fin 495) from rfl))
    intro h
    exact code_adjacent_191

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock05

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows192..223.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock06
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨192+i.val,by omega⟩

private theorem row_image_192 (p : Fin 12) :
    (rows 192).val p = rowForward 192 p := by
  calc
    (rows 192).val p = rowPoint 192 p := (rowPoint_eq 192 p).symm
    _ = rowForward 192 p := by fin_cases p <;> decide +kernel

private theorem transition_check_192 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 192) (generatorPermutation s p) =
      generatorPermutation s (rowForward 192 p) := by
  decide +kernel

private theorem code_encoding_192 :
    code 192 = ∑ p : Fin 12, (rowForward 192 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_192 : code 192 < code 193 := by
  decide +kernel

private theorem row_image_193 (p : Fin 12) :
    (rows 193).val p = rowForward 193 p := by
  calc
    (rows 193).val p = rowPoint 193 p := (rowPoint_eq 193 p).symm
    _ = rowForward 193 p := by fin_cases p <;> decide +kernel

private theorem transition_check_193 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 193) (generatorPermutation s p) =
      generatorPermutation s (rowForward 193 p) := by
  decide +kernel

private theorem code_encoding_193 :
    code 193 = ∑ p : Fin 12, (rowForward 193 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_193 : code 193 < code 194 := by
  decide +kernel

private theorem row_image_194 (p : Fin 12) :
    (rows 194).val p = rowForward 194 p := by
  calc
    (rows 194).val p = rowPoint 194 p := (rowPoint_eq 194 p).symm
    _ = rowForward 194 p := by fin_cases p <;> decide +kernel

private theorem transition_check_194 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 194) (generatorPermutation s p) =
      generatorPermutation s (rowForward 194 p) := by
  decide +kernel

private theorem code_encoding_194 :
    code 194 = ∑ p : Fin 12, (rowForward 194 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_194 : code 194 < code 195 := by
  decide +kernel

private theorem row_image_195 (p : Fin 12) :
    (rows 195).val p = rowForward 195 p := by
  calc
    (rows 195).val p = rowPoint 195 p := (rowPoint_eq 195 p).symm
    _ = rowForward 195 p := by fin_cases p <;> decide +kernel

private theorem transition_check_195 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 195) (generatorPermutation s p) =
      generatorPermutation s (rowForward 195 p) := by
  decide +kernel

private theorem code_encoding_195 :
    code 195 = ∑ p : Fin 12, (rowForward 195 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_195 : code 195 < code 196 := by
  decide +kernel

private theorem row_image_196 (p : Fin 12) :
    (rows 196).val p = rowForward 196 p := by
  calc
    (rows 196).val p = rowPoint 196 p := (rowPoint_eq 196 p).symm
    _ = rowForward 196 p := by fin_cases p <;> decide +kernel

private theorem transition_check_196 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 196) (generatorPermutation s p) =
      generatorPermutation s (rowForward 196 p) := by
  decide +kernel

private theorem code_encoding_196 :
    code 196 = ∑ p : Fin 12, (rowForward 196 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_196 : code 196 < code 197 := by
  decide +kernel

private theorem row_image_197 (p : Fin 12) :
    (rows 197).val p = rowForward 197 p := by
  calc
    (rows 197).val p = rowPoint 197 p := (rowPoint_eq 197 p).symm
    _ = rowForward 197 p := by fin_cases p <;> decide +kernel

private theorem transition_check_197 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 197) (generatorPermutation s p) =
      generatorPermutation s (rowForward 197 p) := by
  decide +kernel

private theorem code_encoding_197 :
    code 197 = ∑ p : Fin 12, (rowForward 197 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_197 : code 197 < code 198 := by
  decide +kernel

private theorem row_image_198 (p : Fin 12) :
    (rows 198).val p = rowForward 198 p := by
  calc
    (rows 198).val p = rowPoint 198 p := (rowPoint_eq 198 p).symm
    _ = rowForward 198 p := by fin_cases p <;> decide +kernel

private theorem transition_check_198 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 198) (generatorPermutation s p) =
      generatorPermutation s (rowForward 198 p) := by
  decide +kernel

private theorem code_encoding_198 :
    code 198 = ∑ p : Fin 12, (rowForward 198 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_198 : code 198 < code 199 := by
  decide +kernel

private theorem row_image_199 (p : Fin 12) :
    (rows 199).val p = rowForward 199 p := by
  calc
    (rows 199).val p = rowPoint 199 p := (rowPoint_eq 199 p).symm
    _ = rowForward 199 p := by fin_cases p <;> decide +kernel

private theorem transition_check_199 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 199) (generatorPermutation s p) =
      generatorPermutation s (rowForward 199 p) := by
  decide +kernel

private theorem code_encoding_199 :
    code 199 = ∑ p : Fin 12, (rowForward 199 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_199 : code 199 < code 200 := by
  decide +kernel

private theorem row_image_200 (p : Fin 12) :
    (rows 200).val p = rowForward 200 p := by
  calc
    (rows 200).val p = rowPoint 200 p := (rowPoint_eq 200 p).symm
    _ = rowForward 200 p := by fin_cases p <;> decide +kernel

private theorem transition_check_200 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 200) (generatorPermutation s p) =
      generatorPermutation s (rowForward 200 p) := by
  decide +kernel

private theorem code_encoding_200 :
    code 200 = ∑ p : Fin 12, (rowForward 200 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_200 : code 200 < code 201 := by
  decide +kernel

private theorem row_image_201 (p : Fin 12) :
    (rows 201).val p = rowForward 201 p := by
  calc
    (rows 201).val p = rowPoint 201 p := (rowPoint_eq 201 p).symm
    _ = rowForward 201 p := by fin_cases p <;> decide +kernel

private theorem transition_check_201 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 201) (generatorPermutation s p) =
      generatorPermutation s (rowForward 201 p) := by
  decide +kernel

private theorem code_encoding_201 :
    code 201 = ∑ p : Fin 12, (rowForward 201 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_201 : code 201 < code 202 := by
  decide +kernel

private theorem row_image_202 (p : Fin 12) :
    (rows 202).val p = rowForward 202 p := by
  calc
    (rows 202).val p = rowPoint 202 p := (rowPoint_eq 202 p).symm
    _ = rowForward 202 p := by fin_cases p <;> decide +kernel

private theorem transition_check_202 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 202) (generatorPermutation s p) =
      generatorPermutation s (rowForward 202 p) := by
  decide +kernel

private theorem code_encoding_202 :
    code 202 = ∑ p : Fin 12, (rowForward 202 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_202 : code 202 < code 203 := by
  decide +kernel

private theorem row_image_203 (p : Fin 12) :
    (rows 203).val p = rowForward 203 p := by
  calc
    (rows 203).val p = rowPoint 203 p := (rowPoint_eq 203 p).symm
    _ = rowForward 203 p := by fin_cases p <;> decide +kernel

private theorem transition_check_203 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 203) (generatorPermutation s p) =
      generatorPermutation s (rowForward 203 p) := by
  decide +kernel

private theorem code_encoding_203 :
    code 203 = ∑ p : Fin 12, (rowForward 203 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_203 : code 203 < code 204 := by
  decide +kernel

private theorem row_image_204 (p : Fin 12) :
    (rows 204).val p = rowForward 204 p := by
  calc
    (rows 204).val p = rowPoint 204 p := (rowPoint_eq 204 p).symm
    _ = rowForward 204 p := by fin_cases p <;> decide +kernel

private theorem transition_check_204 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 204) (generatorPermutation s p) =
      generatorPermutation s (rowForward 204 p) := by
  decide +kernel

private theorem code_encoding_204 :
    code 204 = ∑ p : Fin 12, (rowForward 204 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_204 : code 204 < code 205 := by
  decide +kernel

private theorem row_image_205 (p : Fin 12) :
    (rows 205).val p = rowForward 205 p := by
  calc
    (rows 205).val p = rowPoint 205 p := (rowPoint_eq 205 p).symm
    _ = rowForward 205 p := by fin_cases p <;> decide +kernel

private theorem transition_check_205 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 205) (generatorPermutation s p) =
      generatorPermutation s (rowForward 205 p) := by
  decide +kernel

private theorem code_encoding_205 :
    code 205 = ∑ p : Fin 12, (rowForward 205 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_205 : code 205 < code 206 := by
  decide +kernel

private theorem row_image_206 (p : Fin 12) :
    (rows 206).val p = rowForward 206 p := by
  calc
    (rows 206).val p = rowPoint 206 p := (rowPoint_eq 206 p).symm
    _ = rowForward 206 p := by fin_cases p <;> decide +kernel

private theorem transition_check_206 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 206) (generatorPermutation s p) =
      generatorPermutation s (rowForward 206 p) := by
  decide +kernel

private theorem code_encoding_206 :
    code 206 = ∑ p : Fin 12, (rowForward 206 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_206 : code 206 < code 207 := by
  decide +kernel

private theorem row_image_207 (p : Fin 12) :
    (rows 207).val p = rowForward 207 p := by
  calc
    (rows 207).val p = rowPoint 207 p := (rowPoint_eq 207 p).symm
    _ = rowForward 207 p := by fin_cases p <;> decide +kernel

private theorem transition_check_207 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 207) (generatorPermutation s p) =
      generatorPermutation s (rowForward 207 p) := by
  decide +kernel

private theorem code_encoding_207 :
    code 207 = ∑ p : Fin 12, (rowForward 207 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_207 : code 207 < code 208 := by
  decide +kernel

private theorem row_image_208 (p : Fin 12) :
    (rows 208).val p = rowForward 208 p := by
  calc
    (rows 208).val p = rowPoint 208 p := (rowPoint_eq 208 p).symm
    _ = rowForward 208 p := by fin_cases p <;> decide +kernel

private theorem transition_check_208 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 208) (generatorPermutation s p) =
      generatorPermutation s (rowForward 208 p) := by
  decide +kernel

private theorem code_encoding_208 :
    code 208 = ∑ p : Fin 12, (rowForward 208 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_208 : code 208 < code 209 := by
  decide +kernel

private theorem row_image_209 (p : Fin 12) :
    (rows 209).val p = rowForward 209 p := by
  calc
    (rows 209).val p = rowPoint 209 p := (rowPoint_eq 209 p).symm
    _ = rowForward 209 p := by fin_cases p <;> decide +kernel

private theorem transition_check_209 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 209) (generatorPermutation s p) =
      generatorPermutation s (rowForward 209 p) := by
  decide +kernel

private theorem code_encoding_209 :
    code 209 = ∑ p : Fin 12, (rowForward 209 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_209 : code 209 < code 210 := by
  decide +kernel

private theorem row_image_210 (p : Fin 12) :
    (rows 210).val p = rowForward 210 p := by
  calc
    (rows 210).val p = rowPoint 210 p := (rowPoint_eq 210 p).symm
    _ = rowForward 210 p := by fin_cases p <;> decide +kernel

private theorem transition_check_210 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 210) (generatorPermutation s p) =
      generatorPermutation s (rowForward 210 p) := by
  decide +kernel

private theorem code_encoding_210 :
    code 210 = ∑ p : Fin 12, (rowForward 210 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_210 : code 210 < code 211 := by
  decide +kernel

private theorem row_image_211 (p : Fin 12) :
    (rows 211).val p = rowForward 211 p := by
  calc
    (rows 211).val p = rowPoint 211 p := (rowPoint_eq 211 p).symm
    _ = rowForward 211 p := by fin_cases p <;> decide +kernel

private theorem transition_check_211 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 211) (generatorPermutation s p) =
      generatorPermutation s (rowForward 211 p) := by
  decide +kernel

private theorem code_encoding_211 :
    code 211 = ∑ p : Fin 12, (rowForward 211 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_211 : code 211 < code 212 := by
  decide +kernel

private theorem row_image_212 (p : Fin 12) :
    (rows 212).val p = rowForward 212 p := by
  calc
    (rows 212).val p = rowPoint 212 p := (rowPoint_eq 212 p).symm
    _ = rowForward 212 p := by fin_cases p <;> decide +kernel

private theorem transition_check_212 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 212) (generatorPermutation s p) =
      generatorPermutation s (rowForward 212 p) := by
  decide +kernel

private theorem code_encoding_212 :
    code 212 = ∑ p : Fin 12, (rowForward 212 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_212 : code 212 < code 213 := by
  decide +kernel

private theorem row_image_213 (p : Fin 12) :
    (rows 213).val p = rowForward 213 p := by
  calc
    (rows 213).val p = rowPoint 213 p := (rowPoint_eq 213 p).symm
    _ = rowForward 213 p := by fin_cases p <;> decide +kernel

private theorem transition_check_213 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 213) (generatorPermutation s p) =
      generatorPermutation s (rowForward 213 p) := by
  decide +kernel

private theorem code_encoding_213 :
    code 213 = ∑ p : Fin 12, (rowForward 213 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_213 : code 213 < code 214 := by
  decide +kernel

private theorem row_image_214 (p : Fin 12) :
    (rows 214).val p = rowForward 214 p := by
  calc
    (rows 214).val p = rowPoint 214 p := (rowPoint_eq 214 p).symm
    _ = rowForward 214 p := by fin_cases p <;> decide +kernel

private theorem transition_check_214 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 214) (generatorPermutation s p) =
      generatorPermutation s (rowForward 214 p) := by
  decide +kernel

private theorem code_encoding_214 :
    code 214 = ∑ p : Fin 12, (rowForward 214 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_214 : code 214 < code 215 := by
  decide +kernel

private theorem row_image_215 (p : Fin 12) :
    (rows 215).val p = rowForward 215 p := by
  calc
    (rows 215).val p = rowPoint 215 p := (rowPoint_eq 215 p).symm
    _ = rowForward 215 p := by fin_cases p <;> decide +kernel

private theorem transition_check_215 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 215) (generatorPermutation s p) =
      generatorPermutation s (rowForward 215 p) := by
  decide +kernel

private theorem code_encoding_215 :
    code 215 = ∑ p : Fin 12, (rowForward 215 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_215 : code 215 < code 216 := by
  decide +kernel

private theorem row_image_216 (p : Fin 12) :
    (rows 216).val p = rowForward 216 p := by
  calc
    (rows 216).val p = rowPoint 216 p := (rowPoint_eq 216 p).symm
    _ = rowForward 216 p := by fin_cases p <;> decide +kernel

private theorem transition_check_216 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 216) (generatorPermutation s p) =
      generatorPermutation s (rowForward 216 p) := by
  decide +kernel

private theorem code_encoding_216 :
    code 216 = ∑ p : Fin 12, (rowForward 216 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_216 : code 216 < code 217 := by
  decide +kernel

private theorem row_image_217 (p : Fin 12) :
    (rows 217).val p = rowForward 217 p := by
  calc
    (rows 217).val p = rowPoint 217 p := (rowPoint_eq 217 p).symm
    _ = rowForward 217 p := by fin_cases p <;> decide +kernel

private theorem transition_check_217 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 217) (generatorPermutation s p) =
      generatorPermutation s (rowForward 217 p) := by
  decide +kernel

private theorem code_encoding_217 :
    code 217 = ∑ p : Fin 12, (rowForward 217 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_217 : code 217 < code 218 := by
  decide +kernel

private theorem row_image_218 (p : Fin 12) :
    (rows 218).val p = rowForward 218 p := by
  calc
    (rows 218).val p = rowPoint 218 p := (rowPoint_eq 218 p).symm
    _ = rowForward 218 p := by fin_cases p <;> decide +kernel

private theorem transition_check_218 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 218) (generatorPermutation s p) =
      generatorPermutation s (rowForward 218 p) := by
  decide +kernel

private theorem code_encoding_218 :
    code 218 = ∑ p : Fin 12, (rowForward 218 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_218 : code 218 < code 219 := by
  decide +kernel

private theorem row_image_219 (p : Fin 12) :
    (rows 219).val p = rowForward 219 p := by
  calc
    (rows 219).val p = rowPoint 219 p := (rowPoint_eq 219 p).symm
    _ = rowForward 219 p := by fin_cases p <;> decide +kernel

private theorem transition_check_219 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 219) (generatorPermutation s p) =
      generatorPermutation s (rowForward 219 p) := by
  decide +kernel

private theorem code_encoding_219 :
    code 219 = ∑ p : Fin 12, (rowForward 219 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_219 : code 219 < code 220 := by
  decide +kernel

private theorem row_image_220 (p : Fin 12) :
    (rows 220).val p = rowForward 220 p := by
  calc
    (rows 220).val p = rowPoint 220 p := (rowPoint_eq 220 p).symm
    _ = rowForward 220 p := by fin_cases p <;> decide +kernel

private theorem transition_check_220 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 220) (generatorPermutation s p) =
      generatorPermutation s (rowForward 220 p) := by
  decide +kernel

private theorem code_encoding_220 :
    code 220 = ∑ p : Fin 12, (rowForward 220 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_220 : code 220 < code 221 := by
  decide +kernel

private theorem row_image_221 (p : Fin 12) :
    (rows 221).val p = rowForward 221 p := by
  calc
    (rows 221).val p = rowPoint 221 p := (rowPoint_eq 221 p).symm
    _ = rowForward 221 p := by fin_cases p <;> decide +kernel

private theorem transition_check_221 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 221) (generatorPermutation s p) =
      generatorPermutation s (rowForward 221 p) := by
  decide +kernel

private theorem code_encoding_221 :
    code 221 = ∑ p : Fin 12, (rowForward 221 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_221 : code 221 < code 222 := by
  decide +kernel

private theorem row_image_222 (p : Fin 12) :
    (rows 222).val p = rowForward 222 p := by
  calc
    (rows 222).val p = rowPoint 222 p := (rowPoint_eq 222 p).symm
    _ = rowForward 222 p := by fin_cases p <;> decide +kernel

private theorem transition_check_222 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 222) (generatorPermutation s p) =
      generatorPermutation s (rowForward 222 p) := by
  decide +kernel

private theorem code_encoding_222 :
    code 222 = ∑ p : Fin 12, (rowForward 222 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_222 : code 222 < code 223 := by
  decide +kernel

private theorem row_image_223 (p : Fin 12) :
    (rows 223).val p = rowForward 223 p := by
  calc
    (rows 223).val p = rowPoint 223 p := (rowPoint_eq 223 p).symm
    _ = rowForward 223 p := by fin_cases p <;> decide +kernel

private theorem transition_check_223 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 223) (generatorPermutation s p) =
      generatorPermutation s (rowForward 223 p) := by
  decide +kernel

private theorem code_encoding_223 :
    code 223 = ∑ p : Fin 12, (rowForward 223 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_223 : code 223 < code 224 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (192 : Fin 495) from rfl))
      (row_image_192 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (193 : Fin 495) from rfl))
      (row_image_193 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (194 : Fin 495) from rfl))
      (row_image_194 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (195 : Fin 495) from rfl))
      (row_image_195 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (196 : Fin 495) from rfl))
      (row_image_196 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (197 : Fin 495) from rfl))
      (row_image_197 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (198 : Fin 495) from rfl))
      (row_image_198 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (199 : Fin 495) from rfl))
      (row_image_199 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (200 : Fin 495) from rfl))
      (row_image_200 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (201 : Fin 495) from rfl))
      (row_image_201 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (202 : Fin 495) from rfl))
      (row_image_202 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (203 : Fin 495) from rfl))
      (row_image_203 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (204 : Fin 495) from rfl))
      (row_image_204 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (205 : Fin 495) from rfl))
      (row_image_205 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (206 : Fin 495) from rfl))
      (row_image_206 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (207 : Fin 495) from rfl))
      (row_image_207 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (208 : Fin 495) from rfl))
      (row_image_208 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (209 : Fin 495) from rfl))
      (row_image_209 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (210 : Fin 495) from rfl))
      (row_image_210 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (211 : Fin 495) from rfl))
      (row_image_211 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (212 : Fin 495) from rfl))
      (row_image_212 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (213 : Fin 495) from rfl))
      (row_image_213 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (214 : Fin 495) from rfl))
      (row_image_214 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (215 : Fin 495) from rfl))
      (row_image_215 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (216 : Fin 495) from rfl))
      (row_image_216 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (217 : Fin 495) from rfl))
      (row_image_217 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (218 : Fin 495) from rfl))
      (row_image_218 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (219 : Fin 495) from rfl))
      (row_image_219 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (220 : Fin 495) from rfl))
      (row_image_220 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (221 : Fin 495) from rfl))
      (row_image_221 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (222 : Fin 495) from rfl))
      (row_image_222 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (223 : Fin 495) from rfl))
      (row_image_223 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (192 : Fin 495) from rfl))
      (transition_check_192 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (193 : Fin 495) from rfl))
      (transition_check_193 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (194 : Fin 495) from rfl))
      (transition_check_194 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (195 : Fin 495) from rfl))
      (transition_check_195 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (196 : Fin 495) from rfl))
      (transition_check_196 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (197 : Fin 495) from rfl))
      (transition_check_197 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (198 : Fin 495) from rfl))
      (transition_check_198 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (199 : Fin 495) from rfl))
      (transition_check_199 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (200 : Fin 495) from rfl))
      (transition_check_200 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (201 : Fin 495) from rfl))
      (transition_check_201 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (202 : Fin 495) from rfl))
      (transition_check_202 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (203 : Fin 495) from rfl))
      (transition_check_203 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (204 : Fin 495) from rfl))
      (transition_check_204 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (205 : Fin 495) from rfl))
      (transition_check_205 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (206 : Fin 495) from rfl))
      (transition_check_206 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (207 : Fin 495) from rfl))
      (transition_check_207 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (208 : Fin 495) from rfl))
      (transition_check_208 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (209 : Fin 495) from rfl))
      (transition_check_209 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (210 : Fin 495) from rfl))
      (transition_check_210 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (211 : Fin 495) from rfl))
      (transition_check_211 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (212 : Fin 495) from rfl))
      (transition_check_212 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (213 : Fin 495) from rfl))
      (transition_check_213 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (214 : Fin 495) from rfl))
      (transition_check_214 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (215 : Fin 495) from rfl))
      (transition_check_215 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (216 : Fin 495) from rfl))
      (transition_check_216 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (217 : Fin 495) from rfl))
      (transition_check_217 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (218 : Fin 495) from rfl))
      (transition_check_218 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (219 : Fin 495) from rfl))
      (transition_check_219 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (220 : Fin 495) from rfl))
      (transition_check_220 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (221 : Fin 495) from rfl))
      (transition_check_221 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (222 : Fin 495) from rfl))
      (transition_check_222 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (223 : Fin 495) from rfl))
      (transition_check_223 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (192 : Fin 495) from rfl))
      code_encoding_192
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (193 : Fin 495) from rfl))
      code_encoding_193
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (194 : Fin 495) from rfl))
      code_encoding_194
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (195 : Fin 495) from rfl))
      code_encoding_195
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (196 : Fin 495) from rfl))
      code_encoding_196
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (197 : Fin 495) from rfl))
      code_encoding_197
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (198 : Fin 495) from rfl))
      code_encoding_198
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (199 : Fin 495) from rfl))
      code_encoding_199
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (200 : Fin 495) from rfl))
      code_encoding_200
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (201 : Fin 495) from rfl))
      code_encoding_201
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (202 : Fin 495) from rfl))
      code_encoding_202
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (203 : Fin 495) from rfl))
      code_encoding_203
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (204 : Fin 495) from rfl))
      code_encoding_204
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (205 : Fin 495) from rfl))
      code_encoding_205
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (206 : Fin 495) from rfl))
      code_encoding_206
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (207 : Fin 495) from rfl))
      code_encoding_207
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (208 : Fin 495) from rfl))
      code_encoding_208
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (209 : Fin 495) from rfl))
      code_encoding_209
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (210 : Fin 495) from rfl))
      code_encoding_210
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (211 : Fin 495) from rfl))
      code_encoding_211
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (212 : Fin 495) from rfl))
      code_encoding_212
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (213 : Fin 495) from rfl))
      code_encoding_213
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (214 : Fin 495) from rfl))
      code_encoding_214
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (215 : Fin 495) from rfl))
      code_encoding_215
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (216 : Fin 495) from rfl))
      code_encoding_216
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (217 : Fin 495) from rfl))
      code_encoding_217
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (218 : Fin 495) from rfl))
      code_encoding_218
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (219 : Fin 495) from rfl))
      code_encoding_219
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (220 : Fin 495) from rfl))
      code_encoding_220
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (221 : Fin 495) from rfl))
      code_encoding_221
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (222 : Fin 495) from rfl))
      code_encoding_222
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (223 : Fin 495) from rfl))
      code_encoding_223

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (192 : Fin 495) from rfl))
    intro h
    exact code_adjacent_192
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (193 : Fin 495) from rfl))
    intro h
    exact code_adjacent_193
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (194 : Fin 495) from rfl))
    intro h
    exact code_adjacent_194
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (195 : Fin 495) from rfl))
    intro h
    exact code_adjacent_195
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (196 : Fin 495) from rfl))
    intro h
    exact code_adjacent_196
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (197 : Fin 495) from rfl))
    intro h
    exact code_adjacent_197
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (198 : Fin 495) from rfl))
    intro h
    exact code_adjacent_198
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (199 : Fin 495) from rfl))
    intro h
    exact code_adjacent_199
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (200 : Fin 495) from rfl))
    intro h
    exact code_adjacent_200
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (201 : Fin 495) from rfl))
    intro h
    exact code_adjacent_201
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (202 : Fin 495) from rfl))
    intro h
    exact code_adjacent_202
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (203 : Fin 495) from rfl))
    intro h
    exact code_adjacent_203
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (204 : Fin 495) from rfl))
    intro h
    exact code_adjacent_204
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (205 : Fin 495) from rfl))
    intro h
    exact code_adjacent_205
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (206 : Fin 495) from rfl))
    intro h
    exact code_adjacent_206
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (207 : Fin 495) from rfl))
    intro h
    exact code_adjacent_207
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (208 : Fin 495) from rfl))
    intro h
    exact code_adjacent_208
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (209 : Fin 495) from rfl))
    intro h
    exact code_adjacent_209
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (210 : Fin 495) from rfl))
    intro h
    exact code_adjacent_210
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (211 : Fin 495) from rfl))
    intro h
    exact code_adjacent_211
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (212 : Fin 495) from rfl))
    intro h
    exact code_adjacent_212
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (213 : Fin 495) from rfl))
    intro h
    exact code_adjacent_213
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (214 : Fin 495) from rfl))
    intro h
    exact code_adjacent_214
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (215 : Fin 495) from rfl))
    intro h
    exact code_adjacent_215
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (216 : Fin 495) from rfl))
    intro h
    exact code_adjacent_216
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (217 : Fin 495) from rfl))
    intro h
    exact code_adjacent_217
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (218 : Fin 495) from rfl))
    intro h
    exact code_adjacent_218
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (219 : Fin 495) from rfl))
    intro h
    exact code_adjacent_219
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (220 : Fin 495) from rfl))
    intro h
    exact code_adjacent_220
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (221 : Fin 495) from rfl))
    intro h
    exact code_adjacent_221
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (222 : Fin 495) from rfl))
    intro h
    exact code_adjacent_222
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (223 : Fin 495) from rfl))
    intro h
    exact code_adjacent_223

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock06

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows224..255.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock07
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨224+i.val,by omega⟩

private theorem row_image_224 (p : Fin 12) :
    (rows 224).val p = rowForward 224 p := by
  calc
    (rows 224).val p = rowPoint 224 p := (rowPoint_eq 224 p).symm
    _ = rowForward 224 p := by fin_cases p <;> decide +kernel

private theorem transition_check_224 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 224) (generatorPermutation s p) =
      generatorPermutation s (rowForward 224 p) := by
  decide +kernel

private theorem code_encoding_224 :
    code 224 = ∑ p : Fin 12, (rowForward 224 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_224 : code 224 < code 225 := by
  decide +kernel

private theorem row_image_225 (p : Fin 12) :
    (rows 225).val p = rowForward 225 p := by
  calc
    (rows 225).val p = rowPoint 225 p := (rowPoint_eq 225 p).symm
    _ = rowForward 225 p := by fin_cases p <;> decide +kernel

private theorem transition_check_225 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 225) (generatorPermutation s p) =
      generatorPermutation s (rowForward 225 p) := by
  decide +kernel

private theorem code_encoding_225 :
    code 225 = ∑ p : Fin 12, (rowForward 225 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_225 : code 225 < code 226 := by
  decide +kernel

private theorem row_image_226 (p : Fin 12) :
    (rows 226).val p = rowForward 226 p := by
  calc
    (rows 226).val p = rowPoint 226 p := (rowPoint_eq 226 p).symm
    _ = rowForward 226 p := by fin_cases p <;> decide +kernel

private theorem transition_check_226 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 226) (generatorPermutation s p) =
      generatorPermutation s (rowForward 226 p) := by
  decide +kernel

private theorem code_encoding_226 :
    code 226 = ∑ p : Fin 12, (rowForward 226 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_226 : code 226 < code 227 := by
  decide +kernel

private theorem row_image_227 (p : Fin 12) :
    (rows 227).val p = rowForward 227 p := by
  calc
    (rows 227).val p = rowPoint 227 p := (rowPoint_eq 227 p).symm
    _ = rowForward 227 p := by fin_cases p <;> decide +kernel

private theorem transition_check_227 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 227) (generatorPermutation s p) =
      generatorPermutation s (rowForward 227 p) := by
  decide +kernel

private theorem code_encoding_227 :
    code 227 = ∑ p : Fin 12, (rowForward 227 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_227 : code 227 < code 228 := by
  decide +kernel

private theorem row_image_228 (p : Fin 12) :
    (rows 228).val p = rowForward 228 p := by
  calc
    (rows 228).val p = rowPoint 228 p := (rowPoint_eq 228 p).symm
    _ = rowForward 228 p := by fin_cases p <;> decide +kernel

private theorem transition_check_228 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 228) (generatorPermutation s p) =
      generatorPermutation s (rowForward 228 p) := by
  decide +kernel

private theorem code_encoding_228 :
    code 228 = ∑ p : Fin 12, (rowForward 228 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_228 : code 228 < code 229 := by
  decide +kernel

private theorem row_image_229 (p : Fin 12) :
    (rows 229).val p = rowForward 229 p := by
  calc
    (rows 229).val p = rowPoint 229 p := (rowPoint_eq 229 p).symm
    _ = rowForward 229 p := by fin_cases p <;> decide +kernel

private theorem transition_check_229 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 229) (generatorPermutation s p) =
      generatorPermutation s (rowForward 229 p) := by
  decide +kernel

private theorem code_encoding_229 :
    code 229 = ∑ p : Fin 12, (rowForward 229 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_229 : code 229 < code 230 := by
  decide +kernel

private theorem row_image_230 (p : Fin 12) :
    (rows 230).val p = rowForward 230 p := by
  calc
    (rows 230).val p = rowPoint 230 p := (rowPoint_eq 230 p).symm
    _ = rowForward 230 p := by fin_cases p <;> decide +kernel

private theorem transition_check_230 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 230) (generatorPermutation s p) =
      generatorPermutation s (rowForward 230 p) := by
  decide +kernel

private theorem code_encoding_230 :
    code 230 = ∑ p : Fin 12, (rowForward 230 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_230 : code 230 < code 231 := by
  decide +kernel

private theorem row_image_231 (p : Fin 12) :
    (rows 231).val p = rowForward 231 p := by
  calc
    (rows 231).val p = rowPoint 231 p := (rowPoint_eq 231 p).symm
    _ = rowForward 231 p := by fin_cases p <;> decide +kernel

private theorem transition_check_231 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 231) (generatorPermutation s p) =
      generatorPermutation s (rowForward 231 p) := by
  decide +kernel

private theorem code_encoding_231 :
    code 231 = ∑ p : Fin 12, (rowForward 231 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_231 : code 231 < code 232 := by
  decide +kernel

private theorem row_image_232 (p : Fin 12) :
    (rows 232).val p = rowForward 232 p := by
  calc
    (rows 232).val p = rowPoint 232 p := (rowPoint_eq 232 p).symm
    _ = rowForward 232 p := by fin_cases p <;> decide +kernel

private theorem transition_check_232 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 232) (generatorPermutation s p) =
      generatorPermutation s (rowForward 232 p) := by
  decide +kernel

private theorem code_encoding_232 :
    code 232 = ∑ p : Fin 12, (rowForward 232 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_232 : code 232 < code 233 := by
  decide +kernel

private theorem row_image_233 (p : Fin 12) :
    (rows 233).val p = rowForward 233 p := by
  calc
    (rows 233).val p = rowPoint 233 p := (rowPoint_eq 233 p).symm
    _ = rowForward 233 p := by fin_cases p <;> decide +kernel

private theorem transition_check_233 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 233) (generatorPermutation s p) =
      generatorPermutation s (rowForward 233 p) := by
  decide +kernel

private theorem code_encoding_233 :
    code 233 = ∑ p : Fin 12, (rowForward 233 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_233 : code 233 < code 234 := by
  decide +kernel

private theorem row_image_234 (p : Fin 12) :
    (rows 234).val p = rowForward 234 p := by
  calc
    (rows 234).val p = rowPoint 234 p := (rowPoint_eq 234 p).symm
    _ = rowForward 234 p := by fin_cases p <;> decide +kernel

private theorem transition_check_234 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 234) (generatorPermutation s p) =
      generatorPermutation s (rowForward 234 p) := by
  decide +kernel

private theorem code_encoding_234 :
    code 234 = ∑ p : Fin 12, (rowForward 234 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_234 : code 234 < code 235 := by
  decide +kernel

private theorem row_image_235 (p : Fin 12) :
    (rows 235).val p = rowForward 235 p := by
  calc
    (rows 235).val p = rowPoint 235 p := (rowPoint_eq 235 p).symm
    _ = rowForward 235 p := by fin_cases p <;> decide +kernel

private theorem transition_check_235 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 235) (generatorPermutation s p) =
      generatorPermutation s (rowForward 235 p) := by
  decide +kernel

private theorem code_encoding_235 :
    code 235 = ∑ p : Fin 12, (rowForward 235 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_235 : code 235 < code 236 := by
  decide +kernel

private theorem row_image_236 (p : Fin 12) :
    (rows 236).val p = rowForward 236 p := by
  calc
    (rows 236).val p = rowPoint 236 p := (rowPoint_eq 236 p).symm
    _ = rowForward 236 p := by fin_cases p <;> decide +kernel

private theorem transition_check_236 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 236) (generatorPermutation s p) =
      generatorPermutation s (rowForward 236 p) := by
  decide +kernel

private theorem code_encoding_236 :
    code 236 = ∑ p : Fin 12, (rowForward 236 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_236 : code 236 < code 237 := by
  decide +kernel

private theorem row_image_237 (p : Fin 12) :
    (rows 237).val p = rowForward 237 p := by
  calc
    (rows 237).val p = rowPoint 237 p := (rowPoint_eq 237 p).symm
    _ = rowForward 237 p := by fin_cases p <;> decide +kernel

private theorem transition_check_237 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 237) (generatorPermutation s p) =
      generatorPermutation s (rowForward 237 p) := by
  decide +kernel

private theorem code_encoding_237 :
    code 237 = ∑ p : Fin 12, (rowForward 237 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_237 : code 237 < code 238 := by
  decide +kernel

private theorem row_image_238 (p : Fin 12) :
    (rows 238).val p = rowForward 238 p := by
  calc
    (rows 238).val p = rowPoint 238 p := (rowPoint_eq 238 p).symm
    _ = rowForward 238 p := by fin_cases p <;> decide +kernel

private theorem transition_check_238 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 238) (generatorPermutation s p) =
      generatorPermutation s (rowForward 238 p) := by
  decide +kernel

private theorem code_encoding_238 :
    code 238 = ∑ p : Fin 12, (rowForward 238 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_238 : code 238 < code 239 := by
  decide +kernel

private theorem row_image_239 (p : Fin 12) :
    (rows 239).val p = rowForward 239 p := by
  calc
    (rows 239).val p = rowPoint 239 p := (rowPoint_eq 239 p).symm
    _ = rowForward 239 p := by fin_cases p <;> decide +kernel

private theorem transition_check_239 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 239) (generatorPermutation s p) =
      generatorPermutation s (rowForward 239 p) := by
  decide +kernel

private theorem code_encoding_239 :
    code 239 = ∑ p : Fin 12, (rowForward 239 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_239 : code 239 < code 240 := by
  decide +kernel

private theorem row_image_240 (p : Fin 12) :
    (rows 240).val p = rowForward 240 p := by
  calc
    (rows 240).val p = rowPoint 240 p := (rowPoint_eq 240 p).symm
    _ = rowForward 240 p := by fin_cases p <;> decide +kernel

private theorem transition_check_240 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 240) (generatorPermutation s p) =
      generatorPermutation s (rowForward 240 p) := by
  decide +kernel

private theorem code_encoding_240 :
    code 240 = ∑ p : Fin 12, (rowForward 240 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_240 : code 240 < code 241 := by
  decide +kernel

private theorem row_image_241 (p : Fin 12) :
    (rows 241).val p = rowForward 241 p := by
  calc
    (rows 241).val p = rowPoint 241 p := (rowPoint_eq 241 p).symm
    _ = rowForward 241 p := by fin_cases p <;> decide +kernel

private theorem transition_check_241 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 241) (generatorPermutation s p) =
      generatorPermutation s (rowForward 241 p) := by
  decide +kernel

private theorem code_encoding_241 :
    code 241 = ∑ p : Fin 12, (rowForward 241 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_241 : code 241 < code 242 := by
  decide +kernel

private theorem row_image_242 (p : Fin 12) :
    (rows 242).val p = rowForward 242 p := by
  calc
    (rows 242).val p = rowPoint 242 p := (rowPoint_eq 242 p).symm
    _ = rowForward 242 p := by fin_cases p <;> decide +kernel

private theorem transition_check_242 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 242) (generatorPermutation s p) =
      generatorPermutation s (rowForward 242 p) := by
  decide +kernel

private theorem code_encoding_242 :
    code 242 = ∑ p : Fin 12, (rowForward 242 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_242 : code 242 < code 243 := by
  decide +kernel

private theorem row_image_243 (p : Fin 12) :
    (rows 243).val p = rowForward 243 p := by
  calc
    (rows 243).val p = rowPoint 243 p := (rowPoint_eq 243 p).symm
    _ = rowForward 243 p := by fin_cases p <;> decide +kernel

private theorem transition_check_243 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 243) (generatorPermutation s p) =
      generatorPermutation s (rowForward 243 p) := by
  decide +kernel

private theorem code_encoding_243 :
    code 243 = ∑ p : Fin 12, (rowForward 243 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_243 : code 243 < code 244 := by
  decide +kernel

private theorem row_image_244 (p : Fin 12) :
    (rows 244).val p = rowForward 244 p := by
  calc
    (rows 244).val p = rowPoint 244 p := (rowPoint_eq 244 p).symm
    _ = rowForward 244 p := by fin_cases p <;> decide +kernel

private theorem transition_check_244 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 244) (generatorPermutation s p) =
      generatorPermutation s (rowForward 244 p) := by
  decide +kernel

private theorem code_encoding_244 :
    code 244 = ∑ p : Fin 12, (rowForward 244 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_244 : code 244 < code 245 := by
  decide +kernel

private theorem row_image_245 (p : Fin 12) :
    (rows 245).val p = rowForward 245 p := by
  calc
    (rows 245).val p = rowPoint 245 p := (rowPoint_eq 245 p).symm
    _ = rowForward 245 p := by fin_cases p <;> decide +kernel

private theorem transition_check_245 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 245) (generatorPermutation s p) =
      generatorPermutation s (rowForward 245 p) := by
  decide +kernel

private theorem code_encoding_245 :
    code 245 = ∑ p : Fin 12, (rowForward 245 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_245 : code 245 < code 246 := by
  decide +kernel

private theorem row_image_246 (p : Fin 12) :
    (rows 246).val p = rowForward 246 p := by
  calc
    (rows 246).val p = rowPoint 246 p := (rowPoint_eq 246 p).symm
    _ = rowForward 246 p := by fin_cases p <;> decide +kernel

private theorem transition_check_246 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 246) (generatorPermutation s p) =
      generatorPermutation s (rowForward 246 p) := by
  decide +kernel

private theorem code_encoding_246 :
    code 246 = ∑ p : Fin 12, (rowForward 246 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_246 : code 246 < code 247 := by
  decide +kernel

private theorem row_image_247 (p : Fin 12) :
    (rows 247).val p = rowForward 247 p := by
  calc
    (rows 247).val p = rowPoint 247 p := (rowPoint_eq 247 p).symm
    _ = rowForward 247 p := by fin_cases p <;> decide +kernel

private theorem transition_check_247 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 247) (generatorPermutation s p) =
      generatorPermutation s (rowForward 247 p) := by
  decide +kernel

private theorem code_encoding_247 :
    code 247 = ∑ p : Fin 12, (rowForward 247 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_247 : code 247 < code 248 := by
  decide +kernel

private theorem row_image_248 (p : Fin 12) :
    (rows 248).val p = rowForward 248 p := by
  calc
    (rows 248).val p = rowPoint 248 p := (rowPoint_eq 248 p).symm
    _ = rowForward 248 p := by fin_cases p <;> decide +kernel

private theorem transition_check_248 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 248) (generatorPermutation s p) =
      generatorPermutation s (rowForward 248 p) := by
  decide +kernel

private theorem code_encoding_248 :
    code 248 = ∑ p : Fin 12, (rowForward 248 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_248 : code 248 < code 249 := by
  decide +kernel

private theorem row_image_249 (p : Fin 12) :
    (rows 249).val p = rowForward 249 p := by
  calc
    (rows 249).val p = rowPoint 249 p := (rowPoint_eq 249 p).symm
    _ = rowForward 249 p := by fin_cases p <;> decide +kernel

private theorem transition_check_249 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 249) (generatorPermutation s p) =
      generatorPermutation s (rowForward 249 p) := by
  decide +kernel

private theorem code_encoding_249 :
    code 249 = ∑ p : Fin 12, (rowForward 249 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_249 : code 249 < code 250 := by
  decide +kernel

private theorem row_image_250 (p : Fin 12) :
    (rows 250).val p = rowForward 250 p := by
  calc
    (rows 250).val p = rowPoint 250 p := (rowPoint_eq 250 p).symm
    _ = rowForward 250 p := by fin_cases p <;> decide +kernel

private theorem transition_check_250 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 250) (generatorPermutation s p) =
      generatorPermutation s (rowForward 250 p) := by
  decide +kernel

private theorem code_encoding_250 :
    code 250 = ∑ p : Fin 12, (rowForward 250 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_250 : code 250 < code 251 := by
  decide +kernel

private theorem row_image_251 (p : Fin 12) :
    (rows 251).val p = rowForward 251 p := by
  calc
    (rows 251).val p = rowPoint 251 p := (rowPoint_eq 251 p).symm
    _ = rowForward 251 p := by fin_cases p <;> decide +kernel

private theorem transition_check_251 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 251) (generatorPermutation s p) =
      generatorPermutation s (rowForward 251 p) := by
  decide +kernel

private theorem code_encoding_251 :
    code 251 = ∑ p : Fin 12, (rowForward 251 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_251 : code 251 < code 252 := by
  decide +kernel

private theorem row_image_252 (p : Fin 12) :
    (rows 252).val p = rowForward 252 p := by
  calc
    (rows 252).val p = rowPoint 252 p := (rowPoint_eq 252 p).symm
    _ = rowForward 252 p := by fin_cases p <;> decide +kernel

private theorem transition_check_252 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 252) (generatorPermutation s p) =
      generatorPermutation s (rowForward 252 p) := by
  decide +kernel

private theorem code_encoding_252 :
    code 252 = ∑ p : Fin 12, (rowForward 252 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_252 : code 252 < code 253 := by
  decide +kernel

private theorem row_image_253 (p : Fin 12) :
    (rows 253).val p = rowForward 253 p := by
  calc
    (rows 253).val p = rowPoint 253 p := (rowPoint_eq 253 p).symm
    _ = rowForward 253 p := by fin_cases p <;> decide +kernel

private theorem transition_check_253 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 253) (generatorPermutation s p) =
      generatorPermutation s (rowForward 253 p) := by
  decide +kernel

private theorem code_encoding_253 :
    code 253 = ∑ p : Fin 12, (rowForward 253 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_253 : code 253 < code 254 := by
  decide +kernel

private theorem row_image_254 (p : Fin 12) :
    (rows 254).val p = rowForward 254 p := by
  calc
    (rows 254).val p = rowPoint 254 p := (rowPoint_eq 254 p).symm
    _ = rowForward 254 p := by fin_cases p <;> decide +kernel

private theorem transition_check_254 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 254) (generatorPermutation s p) =
      generatorPermutation s (rowForward 254 p) := by
  decide +kernel

private theorem code_encoding_254 :
    code 254 = ∑ p : Fin 12, (rowForward 254 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_254 : code 254 < code 255 := by
  decide +kernel

private theorem row_image_255 (p : Fin 12) :
    (rows 255).val p = rowForward 255 p := by
  calc
    (rows 255).val p = rowPoint 255 p := (rowPoint_eq 255 p).symm
    _ = rowForward 255 p := by fin_cases p <;> decide +kernel

private theorem transition_check_255 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 255) (generatorPermutation s p) =
      generatorPermutation s (rowForward 255 p) := by
  decide +kernel

private theorem code_encoding_255 :
    code 255 = ∑ p : Fin 12, (rowForward 255 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_255 : code 255 < code 256 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (224 : Fin 495) from rfl))
      (row_image_224 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (225 : Fin 495) from rfl))
      (row_image_225 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (226 : Fin 495) from rfl))
      (row_image_226 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (227 : Fin 495) from rfl))
      (row_image_227 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (228 : Fin 495) from rfl))
      (row_image_228 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (229 : Fin 495) from rfl))
      (row_image_229 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (230 : Fin 495) from rfl))
      (row_image_230 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (231 : Fin 495) from rfl))
      (row_image_231 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (232 : Fin 495) from rfl))
      (row_image_232 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (233 : Fin 495) from rfl))
      (row_image_233 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (234 : Fin 495) from rfl))
      (row_image_234 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (235 : Fin 495) from rfl))
      (row_image_235 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (236 : Fin 495) from rfl))
      (row_image_236 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (237 : Fin 495) from rfl))
      (row_image_237 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (238 : Fin 495) from rfl))
      (row_image_238 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (239 : Fin 495) from rfl))
      (row_image_239 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (240 : Fin 495) from rfl))
      (row_image_240 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (241 : Fin 495) from rfl))
      (row_image_241 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (242 : Fin 495) from rfl))
      (row_image_242 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (243 : Fin 495) from rfl))
      (row_image_243 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (244 : Fin 495) from rfl))
      (row_image_244 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (245 : Fin 495) from rfl))
      (row_image_245 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (246 : Fin 495) from rfl))
      (row_image_246 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (247 : Fin 495) from rfl))
      (row_image_247 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (248 : Fin 495) from rfl))
      (row_image_248 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (249 : Fin 495) from rfl))
      (row_image_249 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (250 : Fin 495) from rfl))
      (row_image_250 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (251 : Fin 495) from rfl))
      (row_image_251 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (252 : Fin 495) from rfl))
      (row_image_252 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (253 : Fin 495) from rfl))
      (row_image_253 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (254 : Fin 495) from rfl))
      (row_image_254 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (255 : Fin 495) from rfl))
      (row_image_255 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (224 : Fin 495) from rfl))
      (transition_check_224 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (225 : Fin 495) from rfl))
      (transition_check_225 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (226 : Fin 495) from rfl))
      (transition_check_226 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (227 : Fin 495) from rfl))
      (transition_check_227 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (228 : Fin 495) from rfl))
      (transition_check_228 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (229 : Fin 495) from rfl))
      (transition_check_229 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (230 : Fin 495) from rfl))
      (transition_check_230 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (231 : Fin 495) from rfl))
      (transition_check_231 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (232 : Fin 495) from rfl))
      (transition_check_232 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (233 : Fin 495) from rfl))
      (transition_check_233 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (234 : Fin 495) from rfl))
      (transition_check_234 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (235 : Fin 495) from rfl))
      (transition_check_235 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (236 : Fin 495) from rfl))
      (transition_check_236 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (237 : Fin 495) from rfl))
      (transition_check_237 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (238 : Fin 495) from rfl))
      (transition_check_238 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (239 : Fin 495) from rfl))
      (transition_check_239 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (240 : Fin 495) from rfl))
      (transition_check_240 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (241 : Fin 495) from rfl))
      (transition_check_241 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (242 : Fin 495) from rfl))
      (transition_check_242 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (243 : Fin 495) from rfl))
      (transition_check_243 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (244 : Fin 495) from rfl))
      (transition_check_244 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (245 : Fin 495) from rfl))
      (transition_check_245 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (246 : Fin 495) from rfl))
      (transition_check_246 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (247 : Fin 495) from rfl))
      (transition_check_247 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (248 : Fin 495) from rfl))
      (transition_check_248 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (249 : Fin 495) from rfl))
      (transition_check_249 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (250 : Fin 495) from rfl))
      (transition_check_250 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (251 : Fin 495) from rfl))
      (transition_check_251 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (252 : Fin 495) from rfl))
      (transition_check_252 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (253 : Fin 495) from rfl))
      (transition_check_253 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (254 : Fin 495) from rfl))
      (transition_check_254 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (255 : Fin 495) from rfl))
      (transition_check_255 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (224 : Fin 495) from rfl))
      code_encoding_224
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (225 : Fin 495) from rfl))
      code_encoding_225
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (226 : Fin 495) from rfl))
      code_encoding_226
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (227 : Fin 495) from rfl))
      code_encoding_227
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (228 : Fin 495) from rfl))
      code_encoding_228
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (229 : Fin 495) from rfl))
      code_encoding_229
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (230 : Fin 495) from rfl))
      code_encoding_230
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (231 : Fin 495) from rfl))
      code_encoding_231
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (232 : Fin 495) from rfl))
      code_encoding_232
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (233 : Fin 495) from rfl))
      code_encoding_233
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (234 : Fin 495) from rfl))
      code_encoding_234
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (235 : Fin 495) from rfl))
      code_encoding_235
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (236 : Fin 495) from rfl))
      code_encoding_236
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (237 : Fin 495) from rfl))
      code_encoding_237
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (238 : Fin 495) from rfl))
      code_encoding_238
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (239 : Fin 495) from rfl))
      code_encoding_239
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (240 : Fin 495) from rfl))
      code_encoding_240
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (241 : Fin 495) from rfl))
      code_encoding_241
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (242 : Fin 495) from rfl))
      code_encoding_242
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (243 : Fin 495) from rfl))
      code_encoding_243
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (244 : Fin 495) from rfl))
      code_encoding_244
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (245 : Fin 495) from rfl))
      code_encoding_245
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (246 : Fin 495) from rfl))
      code_encoding_246
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (247 : Fin 495) from rfl))
      code_encoding_247
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (248 : Fin 495) from rfl))
      code_encoding_248
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (249 : Fin 495) from rfl))
      code_encoding_249
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (250 : Fin 495) from rfl))
      code_encoding_250
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (251 : Fin 495) from rfl))
      code_encoding_251
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (252 : Fin 495) from rfl))
      code_encoding_252
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (253 : Fin 495) from rfl))
      code_encoding_253
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (254 : Fin 495) from rfl))
      code_encoding_254
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (255 : Fin 495) from rfl))
      code_encoding_255

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (224 : Fin 495) from rfl))
    intro h
    exact code_adjacent_224
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (225 : Fin 495) from rfl))
    intro h
    exact code_adjacent_225
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (226 : Fin 495) from rfl))
    intro h
    exact code_adjacent_226
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (227 : Fin 495) from rfl))
    intro h
    exact code_adjacent_227
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (228 : Fin 495) from rfl))
    intro h
    exact code_adjacent_228
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (229 : Fin 495) from rfl))
    intro h
    exact code_adjacent_229
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (230 : Fin 495) from rfl))
    intro h
    exact code_adjacent_230
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (231 : Fin 495) from rfl))
    intro h
    exact code_adjacent_231
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (232 : Fin 495) from rfl))
    intro h
    exact code_adjacent_232
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (233 : Fin 495) from rfl))
    intro h
    exact code_adjacent_233
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (234 : Fin 495) from rfl))
    intro h
    exact code_adjacent_234
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (235 : Fin 495) from rfl))
    intro h
    exact code_adjacent_235
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (236 : Fin 495) from rfl))
    intro h
    exact code_adjacent_236
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (237 : Fin 495) from rfl))
    intro h
    exact code_adjacent_237
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (238 : Fin 495) from rfl))
    intro h
    exact code_adjacent_238
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (239 : Fin 495) from rfl))
    intro h
    exact code_adjacent_239
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (240 : Fin 495) from rfl))
    intro h
    exact code_adjacent_240
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (241 : Fin 495) from rfl))
    intro h
    exact code_adjacent_241
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (242 : Fin 495) from rfl))
    intro h
    exact code_adjacent_242
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (243 : Fin 495) from rfl))
    intro h
    exact code_adjacent_243
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (244 : Fin 495) from rfl))
    intro h
    exact code_adjacent_244
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (245 : Fin 495) from rfl))
    intro h
    exact code_adjacent_245
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (246 : Fin 495) from rfl))
    intro h
    exact code_adjacent_246
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (247 : Fin 495) from rfl))
    intro h
    exact code_adjacent_247
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (248 : Fin 495) from rfl))
    intro h
    exact code_adjacent_248
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (249 : Fin 495) from rfl))
    intro h
    exact code_adjacent_249
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (250 : Fin 495) from rfl))
    intro h
    exact code_adjacent_250
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (251 : Fin 495) from rfl))
    intro h
    exact code_adjacent_251
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (252 : Fin 495) from rfl))
    intro h
    exact code_adjacent_252
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (253 : Fin 495) from rfl))
    intro h
    exact code_adjacent_253
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (254 : Fin 495) from rfl))
    intro h
    exact code_adjacent_254
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (255 : Fin 495) from rfl))
    intro h
    exact code_adjacent_255

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock07

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows256..287.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock08
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨256+i.val,by omega⟩

private theorem row_image_256 (p : Fin 12) :
    (rows 256).val p = rowForward 256 p := by
  calc
    (rows 256).val p = rowPoint 256 p := (rowPoint_eq 256 p).symm
    _ = rowForward 256 p := by fin_cases p <;> decide +kernel

private theorem transition_check_256 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 256) (generatorPermutation s p) =
      generatorPermutation s (rowForward 256 p) := by
  decide +kernel

private theorem code_encoding_256 :
    code 256 = ∑ p : Fin 12, (rowForward 256 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_256 : code 256 < code 257 := by
  decide +kernel

private theorem row_image_257 (p : Fin 12) :
    (rows 257).val p = rowForward 257 p := by
  calc
    (rows 257).val p = rowPoint 257 p := (rowPoint_eq 257 p).symm
    _ = rowForward 257 p := by fin_cases p <;> decide +kernel

private theorem transition_check_257 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 257) (generatorPermutation s p) =
      generatorPermutation s (rowForward 257 p) := by
  decide +kernel

private theorem code_encoding_257 :
    code 257 = ∑ p : Fin 12, (rowForward 257 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_257 : code 257 < code 258 := by
  decide +kernel

private theorem row_image_258 (p : Fin 12) :
    (rows 258).val p = rowForward 258 p := by
  calc
    (rows 258).val p = rowPoint 258 p := (rowPoint_eq 258 p).symm
    _ = rowForward 258 p := by fin_cases p <;> decide +kernel

private theorem transition_check_258 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 258) (generatorPermutation s p) =
      generatorPermutation s (rowForward 258 p) := by
  decide +kernel

private theorem code_encoding_258 :
    code 258 = ∑ p : Fin 12, (rowForward 258 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_258 : code 258 < code 259 := by
  decide +kernel

private theorem row_image_259 (p : Fin 12) :
    (rows 259).val p = rowForward 259 p := by
  calc
    (rows 259).val p = rowPoint 259 p := (rowPoint_eq 259 p).symm
    _ = rowForward 259 p := by fin_cases p <;> decide +kernel

private theorem transition_check_259 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 259) (generatorPermutation s p) =
      generatorPermutation s (rowForward 259 p) := by
  decide +kernel

private theorem code_encoding_259 :
    code 259 = ∑ p : Fin 12, (rowForward 259 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_259 : code 259 < code 260 := by
  decide +kernel

private theorem row_image_260 (p : Fin 12) :
    (rows 260).val p = rowForward 260 p := by
  calc
    (rows 260).val p = rowPoint 260 p := (rowPoint_eq 260 p).symm
    _ = rowForward 260 p := by fin_cases p <;> decide +kernel

private theorem transition_check_260 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 260) (generatorPermutation s p) =
      generatorPermutation s (rowForward 260 p) := by
  decide +kernel

private theorem code_encoding_260 :
    code 260 = ∑ p : Fin 12, (rowForward 260 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_260 : code 260 < code 261 := by
  decide +kernel

private theorem row_image_261 (p : Fin 12) :
    (rows 261).val p = rowForward 261 p := by
  calc
    (rows 261).val p = rowPoint 261 p := (rowPoint_eq 261 p).symm
    _ = rowForward 261 p := by fin_cases p <;> decide +kernel

private theorem transition_check_261 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 261) (generatorPermutation s p) =
      generatorPermutation s (rowForward 261 p) := by
  decide +kernel

private theorem code_encoding_261 :
    code 261 = ∑ p : Fin 12, (rowForward 261 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_261 : code 261 < code 262 := by
  decide +kernel

private theorem row_image_262 (p : Fin 12) :
    (rows 262).val p = rowForward 262 p := by
  calc
    (rows 262).val p = rowPoint 262 p := (rowPoint_eq 262 p).symm
    _ = rowForward 262 p := by fin_cases p <;> decide +kernel

private theorem transition_check_262 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 262) (generatorPermutation s p) =
      generatorPermutation s (rowForward 262 p) := by
  decide +kernel

private theorem code_encoding_262 :
    code 262 = ∑ p : Fin 12, (rowForward 262 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_262 : code 262 < code 263 := by
  decide +kernel

private theorem row_image_263 (p : Fin 12) :
    (rows 263).val p = rowForward 263 p := by
  calc
    (rows 263).val p = rowPoint 263 p := (rowPoint_eq 263 p).symm
    _ = rowForward 263 p := by fin_cases p <;> decide +kernel

private theorem transition_check_263 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 263) (generatorPermutation s p) =
      generatorPermutation s (rowForward 263 p) := by
  decide +kernel

private theorem code_encoding_263 :
    code 263 = ∑ p : Fin 12, (rowForward 263 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_263 : code 263 < code 264 := by
  decide +kernel

private theorem row_image_264 (p : Fin 12) :
    (rows 264).val p = rowForward 264 p := by
  calc
    (rows 264).val p = rowPoint 264 p := (rowPoint_eq 264 p).symm
    _ = rowForward 264 p := by fin_cases p <;> decide +kernel

private theorem transition_check_264 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 264) (generatorPermutation s p) =
      generatorPermutation s (rowForward 264 p) := by
  decide +kernel

private theorem code_encoding_264 :
    code 264 = ∑ p : Fin 12, (rowForward 264 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_264 : code 264 < code 265 := by
  decide +kernel

private theorem row_image_265 (p : Fin 12) :
    (rows 265).val p = rowForward 265 p := by
  calc
    (rows 265).val p = rowPoint 265 p := (rowPoint_eq 265 p).symm
    _ = rowForward 265 p := by fin_cases p <;> decide +kernel

private theorem transition_check_265 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 265) (generatorPermutation s p) =
      generatorPermutation s (rowForward 265 p) := by
  decide +kernel

private theorem code_encoding_265 :
    code 265 = ∑ p : Fin 12, (rowForward 265 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_265 : code 265 < code 266 := by
  decide +kernel

private theorem row_image_266 (p : Fin 12) :
    (rows 266).val p = rowForward 266 p := by
  calc
    (rows 266).val p = rowPoint 266 p := (rowPoint_eq 266 p).symm
    _ = rowForward 266 p := by fin_cases p <;> decide +kernel

private theorem transition_check_266 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 266) (generatorPermutation s p) =
      generatorPermutation s (rowForward 266 p) := by
  decide +kernel

private theorem code_encoding_266 :
    code 266 = ∑ p : Fin 12, (rowForward 266 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_266 : code 266 < code 267 := by
  decide +kernel

private theorem row_image_267 (p : Fin 12) :
    (rows 267).val p = rowForward 267 p := by
  calc
    (rows 267).val p = rowPoint 267 p := (rowPoint_eq 267 p).symm
    _ = rowForward 267 p := by fin_cases p <;> decide +kernel

private theorem transition_check_267 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 267) (generatorPermutation s p) =
      generatorPermutation s (rowForward 267 p) := by
  decide +kernel

private theorem code_encoding_267 :
    code 267 = ∑ p : Fin 12, (rowForward 267 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_267 : code 267 < code 268 := by
  decide +kernel

private theorem row_image_268 (p : Fin 12) :
    (rows 268).val p = rowForward 268 p := by
  calc
    (rows 268).val p = rowPoint 268 p := (rowPoint_eq 268 p).symm
    _ = rowForward 268 p := by fin_cases p <;> decide +kernel

private theorem transition_check_268 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 268) (generatorPermutation s p) =
      generatorPermutation s (rowForward 268 p) := by
  decide +kernel

private theorem code_encoding_268 :
    code 268 = ∑ p : Fin 12, (rowForward 268 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_268 : code 268 < code 269 := by
  decide +kernel

private theorem row_image_269 (p : Fin 12) :
    (rows 269).val p = rowForward 269 p := by
  calc
    (rows 269).val p = rowPoint 269 p := (rowPoint_eq 269 p).symm
    _ = rowForward 269 p := by fin_cases p <;> decide +kernel

private theorem transition_check_269 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 269) (generatorPermutation s p) =
      generatorPermutation s (rowForward 269 p) := by
  decide +kernel

private theorem code_encoding_269 :
    code 269 = ∑ p : Fin 12, (rowForward 269 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_269 : code 269 < code 270 := by
  decide +kernel

private theorem row_image_270 (p : Fin 12) :
    (rows 270).val p = rowForward 270 p := by
  calc
    (rows 270).val p = rowPoint 270 p := (rowPoint_eq 270 p).symm
    _ = rowForward 270 p := by fin_cases p <;> decide +kernel

private theorem transition_check_270 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 270) (generatorPermutation s p) =
      generatorPermutation s (rowForward 270 p) := by
  decide +kernel

private theorem code_encoding_270 :
    code 270 = ∑ p : Fin 12, (rowForward 270 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_270 : code 270 < code 271 := by
  decide +kernel

private theorem row_image_271 (p : Fin 12) :
    (rows 271).val p = rowForward 271 p := by
  calc
    (rows 271).val p = rowPoint 271 p := (rowPoint_eq 271 p).symm
    _ = rowForward 271 p := by fin_cases p <;> decide +kernel

private theorem transition_check_271 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 271) (generatorPermutation s p) =
      generatorPermutation s (rowForward 271 p) := by
  decide +kernel

private theorem code_encoding_271 :
    code 271 = ∑ p : Fin 12, (rowForward 271 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_271 : code 271 < code 272 := by
  decide +kernel

private theorem row_image_272 (p : Fin 12) :
    (rows 272).val p = rowForward 272 p := by
  calc
    (rows 272).val p = rowPoint 272 p := (rowPoint_eq 272 p).symm
    _ = rowForward 272 p := by fin_cases p <;> decide +kernel

private theorem transition_check_272 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 272) (generatorPermutation s p) =
      generatorPermutation s (rowForward 272 p) := by
  decide +kernel

private theorem code_encoding_272 :
    code 272 = ∑ p : Fin 12, (rowForward 272 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_272 : code 272 < code 273 := by
  decide +kernel

private theorem row_image_273 (p : Fin 12) :
    (rows 273).val p = rowForward 273 p := by
  calc
    (rows 273).val p = rowPoint 273 p := (rowPoint_eq 273 p).symm
    _ = rowForward 273 p := by fin_cases p <;> decide +kernel

private theorem transition_check_273 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 273) (generatorPermutation s p) =
      generatorPermutation s (rowForward 273 p) := by
  decide +kernel

private theorem code_encoding_273 :
    code 273 = ∑ p : Fin 12, (rowForward 273 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_273 : code 273 < code 274 := by
  decide +kernel

private theorem row_image_274 (p : Fin 12) :
    (rows 274).val p = rowForward 274 p := by
  calc
    (rows 274).val p = rowPoint 274 p := (rowPoint_eq 274 p).symm
    _ = rowForward 274 p := by fin_cases p <;> decide +kernel

private theorem transition_check_274 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 274) (generatorPermutation s p) =
      generatorPermutation s (rowForward 274 p) := by
  decide +kernel

private theorem code_encoding_274 :
    code 274 = ∑ p : Fin 12, (rowForward 274 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_274 : code 274 < code 275 := by
  decide +kernel

private theorem row_image_275 (p : Fin 12) :
    (rows 275).val p = rowForward 275 p := by
  calc
    (rows 275).val p = rowPoint 275 p := (rowPoint_eq 275 p).symm
    _ = rowForward 275 p := by fin_cases p <;> decide +kernel

private theorem transition_check_275 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 275) (generatorPermutation s p) =
      generatorPermutation s (rowForward 275 p) := by
  decide +kernel

private theorem code_encoding_275 :
    code 275 = ∑ p : Fin 12, (rowForward 275 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_275 : code 275 < code 276 := by
  decide +kernel

private theorem row_image_276 (p : Fin 12) :
    (rows 276).val p = rowForward 276 p := by
  calc
    (rows 276).val p = rowPoint 276 p := (rowPoint_eq 276 p).symm
    _ = rowForward 276 p := by fin_cases p <;> decide +kernel

private theorem transition_check_276 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 276) (generatorPermutation s p) =
      generatorPermutation s (rowForward 276 p) := by
  decide +kernel

private theorem code_encoding_276 :
    code 276 = ∑ p : Fin 12, (rowForward 276 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_276 : code 276 < code 277 := by
  decide +kernel

private theorem row_image_277 (p : Fin 12) :
    (rows 277).val p = rowForward 277 p := by
  calc
    (rows 277).val p = rowPoint 277 p := (rowPoint_eq 277 p).symm
    _ = rowForward 277 p := by fin_cases p <;> decide +kernel

private theorem transition_check_277 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 277) (generatorPermutation s p) =
      generatorPermutation s (rowForward 277 p) := by
  decide +kernel

private theorem code_encoding_277 :
    code 277 = ∑ p : Fin 12, (rowForward 277 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_277 : code 277 < code 278 := by
  decide +kernel

private theorem row_image_278 (p : Fin 12) :
    (rows 278).val p = rowForward 278 p := by
  calc
    (rows 278).val p = rowPoint 278 p := (rowPoint_eq 278 p).symm
    _ = rowForward 278 p := by fin_cases p <;> decide +kernel

private theorem transition_check_278 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 278) (generatorPermutation s p) =
      generatorPermutation s (rowForward 278 p) := by
  decide +kernel

private theorem code_encoding_278 :
    code 278 = ∑ p : Fin 12, (rowForward 278 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_278 : code 278 < code 279 := by
  decide +kernel

private theorem row_image_279 (p : Fin 12) :
    (rows 279).val p = rowForward 279 p := by
  calc
    (rows 279).val p = rowPoint 279 p := (rowPoint_eq 279 p).symm
    _ = rowForward 279 p := by fin_cases p <;> decide +kernel

private theorem transition_check_279 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 279) (generatorPermutation s p) =
      generatorPermutation s (rowForward 279 p) := by
  decide +kernel

private theorem code_encoding_279 :
    code 279 = ∑ p : Fin 12, (rowForward 279 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_279 : code 279 < code 280 := by
  decide +kernel

private theorem row_image_280 (p : Fin 12) :
    (rows 280).val p = rowForward 280 p := by
  calc
    (rows 280).val p = rowPoint 280 p := (rowPoint_eq 280 p).symm
    _ = rowForward 280 p := by fin_cases p <;> decide +kernel

private theorem transition_check_280 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 280) (generatorPermutation s p) =
      generatorPermutation s (rowForward 280 p) := by
  decide +kernel

private theorem code_encoding_280 :
    code 280 = ∑ p : Fin 12, (rowForward 280 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_280 : code 280 < code 281 := by
  decide +kernel

private theorem row_image_281 (p : Fin 12) :
    (rows 281).val p = rowForward 281 p := by
  calc
    (rows 281).val p = rowPoint 281 p := (rowPoint_eq 281 p).symm
    _ = rowForward 281 p := by fin_cases p <;> decide +kernel

private theorem transition_check_281 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 281) (generatorPermutation s p) =
      generatorPermutation s (rowForward 281 p) := by
  decide +kernel

private theorem code_encoding_281 :
    code 281 = ∑ p : Fin 12, (rowForward 281 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_281 : code 281 < code 282 := by
  decide +kernel

private theorem row_image_282 (p : Fin 12) :
    (rows 282).val p = rowForward 282 p := by
  calc
    (rows 282).val p = rowPoint 282 p := (rowPoint_eq 282 p).symm
    _ = rowForward 282 p := by fin_cases p <;> decide +kernel

private theorem transition_check_282 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 282) (generatorPermutation s p) =
      generatorPermutation s (rowForward 282 p) := by
  decide +kernel

private theorem code_encoding_282 :
    code 282 = ∑ p : Fin 12, (rowForward 282 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_282 : code 282 < code 283 := by
  decide +kernel

private theorem row_image_283 (p : Fin 12) :
    (rows 283).val p = rowForward 283 p := by
  calc
    (rows 283).val p = rowPoint 283 p := (rowPoint_eq 283 p).symm
    _ = rowForward 283 p := by fin_cases p <;> decide +kernel

private theorem transition_check_283 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 283) (generatorPermutation s p) =
      generatorPermutation s (rowForward 283 p) := by
  decide +kernel

private theorem code_encoding_283 :
    code 283 = ∑ p : Fin 12, (rowForward 283 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_283 : code 283 < code 284 := by
  decide +kernel

private theorem row_image_284 (p : Fin 12) :
    (rows 284).val p = rowForward 284 p := by
  calc
    (rows 284).val p = rowPoint 284 p := (rowPoint_eq 284 p).symm
    _ = rowForward 284 p := by fin_cases p <;> decide +kernel

private theorem transition_check_284 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 284) (generatorPermutation s p) =
      generatorPermutation s (rowForward 284 p) := by
  decide +kernel

private theorem code_encoding_284 :
    code 284 = ∑ p : Fin 12, (rowForward 284 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_284 : code 284 < code 285 := by
  decide +kernel

private theorem row_image_285 (p : Fin 12) :
    (rows 285).val p = rowForward 285 p := by
  calc
    (rows 285).val p = rowPoint 285 p := (rowPoint_eq 285 p).symm
    _ = rowForward 285 p := by fin_cases p <;> decide +kernel

private theorem transition_check_285 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 285) (generatorPermutation s p) =
      generatorPermutation s (rowForward 285 p) := by
  decide +kernel

private theorem code_encoding_285 :
    code 285 = ∑ p : Fin 12, (rowForward 285 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_285 : code 285 < code 286 := by
  decide +kernel

private theorem row_image_286 (p : Fin 12) :
    (rows 286).val p = rowForward 286 p := by
  calc
    (rows 286).val p = rowPoint 286 p := (rowPoint_eq 286 p).symm
    _ = rowForward 286 p := by fin_cases p <;> decide +kernel

private theorem transition_check_286 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 286) (generatorPermutation s p) =
      generatorPermutation s (rowForward 286 p) := by
  decide +kernel

private theorem code_encoding_286 :
    code 286 = ∑ p : Fin 12, (rowForward 286 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_286 : code 286 < code 287 := by
  decide +kernel

private theorem row_image_287 (p : Fin 12) :
    (rows 287).val p = rowForward 287 p := by
  calc
    (rows 287).val p = rowPoint 287 p := (rowPoint_eq 287 p).symm
    _ = rowForward 287 p := by fin_cases p <;> decide +kernel

private theorem transition_check_287 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 287) (generatorPermutation s p) =
      generatorPermutation s (rowForward 287 p) := by
  decide +kernel

private theorem code_encoding_287 :
    code 287 = ∑ p : Fin 12, (rowForward 287 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_287 : code 287 < code 288 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (256 : Fin 495) from rfl))
      (row_image_256 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (257 : Fin 495) from rfl))
      (row_image_257 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (258 : Fin 495) from rfl))
      (row_image_258 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (259 : Fin 495) from rfl))
      (row_image_259 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (260 : Fin 495) from rfl))
      (row_image_260 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (261 : Fin 495) from rfl))
      (row_image_261 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (262 : Fin 495) from rfl))
      (row_image_262 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (263 : Fin 495) from rfl))
      (row_image_263 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (264 : Fin 495) from rfl))
      (row_image_264 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (265 : Fin 495) from rfl))
      (row_image_265 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (266 : Fin 495) from rfl))
      (row_image_266 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (267 : Fin 495) from rfl))
      (row_image_267 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (268 : Fin 495) from rfl))
      (row_image_268 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (269 : Fin 495) from rfl))
      (row_image_269 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (270 : Fin 495) from rfl))
      (row_image_270 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (271 : Fin 495) from rfl))
      (row_image_271 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (272 : Fin 495) from rfl))
      (row_image_272 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (273 : Fin 495) from rfl))
      (row_image_273 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (274 : Fin 495) from rfl))
      (row_image_274 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (275 : Fin 495) from rfl))
      (row_image_275 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (276 : Fin 495) from rfl))
      (row_image_276 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (277 : Fin 495) from rfl))
      (row_image_277 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (278 : Fin 495) from rfl))
      (row_image_278 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (279 : Fin 495) from rfl))
      (row_image_279 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (280 : Fin 495) from rfl))
      (row_image_280 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (281 : Fin 495) from rfl))
      (row_image_281 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (282 : Fin 495) from rfl))
      (row_image_282 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (283 : Fin 495) from rfl))
      (row_image_283 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (284 : Fin 495) from rfl))
      (row_image_284 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (285 : Fin 495) from rfl))
      (row_image_285 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (286 : Fin 495) from rfl))
      (row_image_286 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (287 : Fin 495) from rfl))
      (row_image_287 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (256 : Fin 495) from rfl))
      (transition_check_256 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (257 : Fin 495) from rfl))
      (transition_check_257 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (258 : Fin 495) from rfl))
      (transition_check_258 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (259 : Fin 495) from rfl))
      (transition_check_259 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (260 : Fin 495) from rfl))
      (transition_check_260 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (261 : Fin 495) from rfl))
      (transition_check_261 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (262 : Fin 495) from rfl))
      (transition_check_262 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (263 : Fin 495) from rfl))
      (transition_check_263 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (264 : Fin 495) from rfl))
      (transition_check_264 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (265 : Fin 495) from rfl))
      (transition_check_265 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (266 : Fin 495) from rfl))
      (transition_check_266 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (267 : Fin 495) from rfl))
      (transition_check_267 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (268 : Fin 495) from rfl))
      (transition_check_268 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (269 : Fin 495) from rfl))
      (transition_check_269 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (270 : Fin 495) from rfl))
      (transition_check_270 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (271 : Fin 495) from rfl))
      (transition_check_271 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (272 : Fin 495) from rfl))
      (transition_check_272 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (273 : Fin 495) from rfl))
      (transition_check_273 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (274 : Fin 495) from rfl))
      (transition_check_274 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (275 : Fin 495) from rfl))
      (transition_check_275 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (276 : Fin 495) from rfl))
      (transition_check_276 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (277 : Fin 495) from rfl))
      (transition_check_277 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (278 : Fin 495) from rfl))
      (transition_check_278 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (279 : Fin 495) from rfl))
      (transition_check_279 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (280 : Fin 495) from rfl))
      (transition_check_280 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (281 : Fin 495) from rfl))
      (transition_check_281 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (282 : Fin 495) from rfl))
      (transition_check_282 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (283 : Fin 495) from rfl))
      (transition_check_283 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (284 : Fin 495) from rfl))
      (transition_check_284 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (285 : Fin 495) from rfl))
      (transition_check_285 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (286 : Fin 495) from rfl))
      (transition_check_286 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (287 : Fin 495) from rfl))
      (transition_check_287 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (256 : Fin 495) from rfl))
      code_encoding_256
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (257 : Fin 495) from rfl))
      code_encoding_257
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (258 : Fin 495) from rfl))
      code_encoding_258
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (259 : Fin 495) from rfl))
      code_encoding_259
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (260 : Fin 495) from rfl))
      code_encoding_260
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (261 : Fin 495) from rfl))
      code_encoding_261
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (262 : Fin 495) from rfl))
      code_encoding_262
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (263 : Fin 495) from rfl))
      code_encoding_263
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (264 : Fin 495) from rfl))
      code_encoding_264
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (265 : Fin 495) from rfl))
      code_encoding_265
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (266 : Fin 495) from rfl))
      code_encoding_266
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (267 : Fin 495) from rfl))
      code_encoding_267
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (268 : Fin 495) from rfl))
      code_encoding_268
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (269 : Fin 495) from rfl))
      code_encoding_269
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (270 : Fin 495) from rfl))
      code_encoding_270
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (271 : Fin 495) from rfl))
      code_encoding_271
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (272 : Fin 495) from rfl))
      code_encoding_272
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (273 : Fin 495) from rfl))
      code_encoding_273
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (274 : Fin 495) from rfl))
      code_encoding_274
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (275 : Fin 495) from rfl))
      code_encoding_275
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (276 : Fin 495) from rfl))
      code_encoding_276
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (277 : Fin 495) from rfl))
      code_encoding_277
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (278 : Fin 495) from rfl))
      code_encoding_278
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (279 : Fin 495) from rfl))
      code_encoding_279
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (280 : Fin 495) from rfl))
      code_encoding_280
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (281 : Fin 495) from rfl))
      code_encoding_281
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (282 : Fin 495) from rfl))
      code_encoding_282
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (283 : Fin 495) from rfl))
      code_encoding_283
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (284 : Fin 495) from rfl))
      code_encoding_284
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (285 : Fin 495) from rfl))
      code_encoding_285
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (286 : Fin 495) from rfl))
      code_encoding_286
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (287 : Fin 495) from rfl))
      code_encoding_287

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (256 : Fin 495) from rfl))
    intro h
    exact code_adjacent_256
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (257 : Fin 495) from rfl))
    intro h
    exact code_adjacent_257
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (258 : Fin 495) from rfl))
    intro h
    exact code_adjacent_258
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (259 : Fin 495) from rfl))
    intro h
    exact code_adjacent_259
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (260 : Fin 495) from rfl))
    intro h
    exact code_adjacent_260
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (261 : Fin 495) from rfl))
    intro h
    exact code_adjacent_261
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (262 : Fin 495) from rfl))
    intro h
    exact code_adjacent_262
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (263 : Fin 495) from rfl))
    intro h
    exact code_adjacent_263
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (264 : Fin 495) from rfl))
    intro h
    exact code_adjacent_264
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (265 : Fin 495) from rfl))
    intro h
    exact code_adjacent_265
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (266 : Fin 495) from rfl))
    intro h
    exact code_adjacent_266
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (267 : Fin 495) from rfl))
    intro h
    exact code_adjacent_267
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (268 : Fin 495) from rfl))
    intro h
    exact code_adjacent_268
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (269 : Fin 495) from rfl))
    intro h
    exact code_adjacent_269
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (270 : Fin 495) from rfl))
    intro h
    exact code_adjacent_270
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (271 : Fin 495) from rfl))
    intro h
    exact code_adjacent_271
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (272 : Fin 495) from rfl))
    intro h
    exact code_adjacent_272
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (273 : Fin 495) from rfl))
    intro h
    exact code_adjacent_273
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (274 : Fin 495) from rfl))
    intro h
    exact code_adjacent_274
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (275 : Fin 495) from rfl))
    intro h
    exact code_adjacent_275
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (276 : Fin 495) from rfl))
    intro h
    exact code_adjacent_276
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (277 : Fin 495) from rfl))
    intro h
    exact code_adjacent_277
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (278 : Fin 495) from rfl))
    intro h
    exact code_adjacent_278
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (279 : Fin 495) from rfl))
    intro h
    exact code_adjacent_279
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (280 : Fin 495) from rfl))
    intro h
    exact code_adjacent_280
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (281 : Fin 495) from rfl))
    intro h
    exact code_adjacent_281
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (282 : Fin 495) from rfl))
    intro h
    exact code_adjacent_282
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (283 : Fin 495) from rfl))
    intro h
    exact code_adjacent_283
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (284 : Fin 495) from rfl))
    intro h
    exact code_adjacent_284
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (285 : Fin 495) from rfl))
    intro h
    exact code_adjacent_285
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (286 : Fin 495) from rfl))
    intro h
    exact code_adjacent_286
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (287 : Fin 495) from rfl))
    intro h
    exact code_adjacent_287

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock08

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows288..319.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock09
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨288+i.val,by omega⟩

private theorem row_image_288 (p : Fin 12) :
    (rows 288).val p = rowForward 288 p := by
  calc
    (rows 288).val p = rowPoint 288 p := (rowPoint_eq 288 p).symm
    _ = rowForward 288 p := by fin_cases p <;> decide +kernel

private theorem transition_check_288 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 288) (generatorPermutation s p) =
      generatorPermutation s (rowForward 288 p) := by
  decide +kernel

private theorem code_encoding_288 :
    code 288 = ∑ p : Fin 12, (rowForward 288 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_288 : code 288 < code 289 := by
  decide +kernel

private theorem row_image_289 (p : Fin 12) :
    (rows 289).val p = rowForward 289 p := by
  calc
    (rows 289).val p = rowPoint 289 p := (rowPoint_eq 289 p).symm
    _ = rowForward 289 p := by fin_cases p <;> decide +kernel

private theorem transition_check_289 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 289) (generatorPermutation s p) =
      generatorPermutation s (rowForward 289 p) := by
  decide +kernel

private theorem code_encoding_289 :
    code 289 = ∑ p : Fin 12, (rowForward 289 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_289 : code 289 < code 290 := by
  decide +kernel

private theorem row_image_290 (p : Fin 12) :
    (rows 290).val p = rowForward 290 p := by
  calc
    (rows 290).val p = rowPoint 290 p := (rowPoint_eq 290 p).symm
    _ = rowForward 290 p := by fin_cases p <;> decide +kernel

private theorem transition_check_290 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 290) (generatorPermutation s p) =
      generatorPermutation s (rowForward 290 p) := by
  decide +kernel

private theorem code_encoding_290 :
    code 290 = ∑ p : Fin 12, (rowForward 290 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_290 : code 290 < code 291 := by
  decide +kernel

private theorem row_image_291 (p : Fin 12) :
    (rows 291).val p = rowForward 291 p := by
  calc
    (rows 291).val p = rowPoint 291 p := (rowPoint_eq 291 p).symm
    _ = rowForward 291 p := by fin_cases p <;> decide +kernel

private theorem transition_check_291 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 291) (generatorPermutation s p) =
      generatorPermutation s (rowForward 291 p) := by
  decide +kernel

private theorem code_encoding_291 :
    code 291 = ∑ p : Fin 12, (rowForward 291 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_291 : code 291 < code 292 := by
  decide +kernel

private theorem row_image_292 (p : Fin 12) :
    (rows 292).val p = rowForward 292 p := by
  calc
    (rows 292).val p = rowPoint 292 p := (rowPoint_eq 292 p).symm
    _ = rowForward 292 p := by fin_cases p <;> decide +kernel

private theorem transition_check_292 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 292) (generatorPermutation s p) =
      generatorPermutation s (rowForward 292 p) := by
  decide +kernel

private theorem code_encoding_292 :
    code 292 = ∑ p : Fin 12, (rowForward 292 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_292 : code 292 < code 293 := by
  decide +kernel

private theorem row_image_293 (p : Fin 12) :
    (rows 293).val p = rowForward 293 p := by
  calc
    (rows 293).val p = rowPoint 293 p := (rowPoint_eq 293 p).symm
    _ = rowForward 293 p := by fin_cases p <;> decide +kernel

private theorem transition_check_293 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 293) (generatorPermutation s p) =
      generatorPermutation s (rowForward 293 p) := by
  decide +kernel

private theorem code_encoding_293 :
    code 293 = ∑ p : Fin 12, (rowForward 293 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_293 : code 293 < code 294 := by
  decide +kernel

private theorem row_image_294 (p : Fin 12) :
    (rows 294).val p = rowForward 294 p := by
  calc
    (rows 294).val p = rowPoint 294 p := (rowPoint_eq 294 p).symm
    _ = rowForward 294 p := by fin_cases p <;> decide +kernel

private theorem transition_check_294 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 294) (generatorPermutation s p) =
      generatorPermutation s (rowForward 294 p) := by
  decide +kernel

private theorem code_encoding_294 :
    code 294 = ∑ p : Fin 12, (rowForward 294 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_294 : code 294 < code 295 := by
  decide +kernel

private theorem row_image_295 (p : Fin 12) :
    (rows 295).val p = rowForward 295 p := by
  calc
    (rows 295).val p = rowPoint 295 p := (rowPoint_eq 295 p).symm
    _ = rowForward 295 p := by fin_cases p <;> decide +kernel

private theorem transition_check_295 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 295) (generatorPermutation s p) =
      generatorPermutation s (rowForward 295 p) := by
  decide +kernel

private theorem code_encoding_295 :
    code 295 = ∑ p : Fin 12, (rowForward 295 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_295 : code 295 < code 296 := by
  decide +kernel

private theorem row_image_296 (p : Fin 12) :
    (rows 296).val p = rowForward 296 p := by
  calc
    (rows 296).val p = rowPoint 296 p := (rowPoint_eq 296 p).symm
    _ = rowForward 296 p := by fin_cases p <;> decide +kernel

private theorem transition_check_296 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 296) (generatorPermutation s p) =
      generatorPermutation s (rowForward 296 p) := by
  decide +kernel

private theorem code_encoding_296 :
    code 296 = ∑ p : Fin 12, (rowForward 296 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_296 : code 296 < code 297 := by
  decide +kernel

private theorem row_image_297 (p : Fin 12) :
    (rows 297).val p = rowForward 297 p := by
  calc
    (rows 297).val p = rowPoint 297 p := (rowPoint_eq 297 p).symm
    _ = rowForward 297 p := by fin_cases p <;> decide +kernel

private theorem transition_check_297 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 297) (generatorPermutation s p) =
      generatorPermutation s (rowForward 297 p) := by
  decide +kernel

private theorem code_encoding_297 :
    code 297 = ∑ p : Fin 12, (rowForward 297 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_297 : code 297 < code 298 := by
  decide +kernel

private theorem row_image_298 (p : Fin 12) :
    (rows 298).val p = rowForward 298 p := by
  calc
    (rows 298).val p = rowPoint 298 p := (rowPoint_eq 298 p).symm
    _ = rowForward 298 p := by fin_cases p <;> decide +kernel

private theorem transition_check_298 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 298) (generatorPermutation s p) =
      generatorPermutation s (rowForward 298 p) := by
  decide +kernel

private theorem code_encoding_298 :
    code 298 = ∑ p : Fin 12, (rowForward 298 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_298 : code 298 < code 299 := by
  decide +kernel

private theorem row_image_299 (p : Fin 12) :
    (rows 299).val p = rowForward 299 p := by
  calc
    (rows 299).val p = rowPoint 299 p := (rowPoint_eq 299 p).symm
    _ = rowForward 299 p := by fin_cases p <;> decide +kernel

private theorem transition_check_299 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 299) (generatorPermutation s p) =
      generatorPermutation s (rowForward 299 p) := by
  decide +kernel

private theorem code_encoding_299 :
    code 299 = ∑ p : Fin 12, (rowForward 299 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_299 : code 299 < code 300 := by
  decide +kernel

private theorem row_image_300 (p : Fin 12) :
    (rows 300).val p = rowForward 300 p := by
  calc
    (rows 300).val p = rowPoint 300 p := (rowPoint_eq 300 p).symm
    _ = rowForward 300 p := by fin_cases p <;> decide +kernel

private theorem transition_check_300 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 300) (generatorPermutation s p) =
      generatorPermutation s (rowForward 300 p) := by
  decide +kernel

private theorem code_encoding_300 :
    code 300 = ∑ p : Fin 12, (rowForward 300 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_300 : code 300 < code 301 := by
  decide +kernel

private theorem row_image_301 (p : Fin 12) :
    (rows 301).val p = rowForward 301 p := by
  calc
    (rows 301).val p = rowPoint 301 p := (rowPoint_eq 301 p).symm
    _ = rowForward 301 p := by fin_cases p <;> decide +kernel

private theorem transition_check_301 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 301) (generatorPermutation s p) =
      generatorPermutation s (rowForward 301 p) := by
  decide +kernel

private theorem code_encoding_301 :
    code 301 = ∑ p : Fin 12, (rowForward 301 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_301 : code 301 < code 302 := by
  decide +kernel

private theorem row_image_302 (p : Fin 12) :
    (rows 302).val p = rowForward 302 p := by
  calc
    (rows 302).val p = rowPoint 302 p := (rowPoint_eq 302 p).symm
    _ = rowForward 302 p := by fin_cases p <;> decide +kernel

private theorem transition_check_302 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 302) (generatorPermutation s p) =
      generatorPermutation s (rowForward 302 p) := by
  decide +kernel

private theorem code_encoding_302 :
    code 302 = ∑ p : Fin 12, (rowForward 302 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_302 : code 302 < code 303 := by
  decide +kernel

private theorem row_image_303 (p : Fin 12) :
    (rows 303).val p = rowForward 303 p := by
  calc
    (rows 303).val p = rowPoint 303 p := (rowPoint_eq 303 p).symm
    _ = rowForward 303 p := by fin_cases p <;> decide +kernel

private theorem transition_check_303 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 303) (generatorPermutation s p) =
      generatorPermutation s (rowForward 303 p) := by
  decide +kernel

private theorem code_encoding_303 :
    code 303 = ∑ p : Fin 12, (rowForward 303 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_303 : code 303 < code 304 := by
  decide +kernel

private theorem row_image_304 (p : Fin 12) :
    (rows 304).val p = rowForward 304 p := by
  calc
    (rows 304).val p = rowPoint 304 p := (rowPoint_eq 304 p).symm
    _ = rowForward 304 p := by fin_cases p <;> decide +kernel

private theorem transition_check_304 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 304) (generatorPermutation s p) =
      generatorPermutation s (rowForward 304 p) := by
  decide +kernel

private theorem code_encoding_304 :
    code 304 = ∑ p : Fin 12, (rowForward 304 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_304 : code 304 < code 305 := by
  decide +kernel

private theorem row_image_305 (p : Fin 12) :
    (rows 305).val p = rowForward 305 p := by
  calc
    (rows 305).val p = rowPoint 305 p := (rowPoint_eq 305 p).symm
    _ = rowForward 305 p := by fin_cases p <;> decide +kernel

private theorem transition_check_305 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 305) (generatorPermutation s p) =
      generatorPermutation s (rowForward 305 p) := by
  decide +kernel

private theorem code_encoding_305 :
    code 305 = ∑ p : Fin 12, (rowForward 305 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_305 : code 305 < code 306 := by
  decide +kernel

private theorem row_image_306 (p : Fin 12) :
    (rows 306).val p = rowForward 306 p := by
  calc
    (rows 306).val p = rowPoint 306 p := (rowPoint_eq 306 p).symm
    _ = rowForward 306 p := by fin_cases p <;> decide +kernel

private theorem transition_check_306 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 306) (generatorPermutation s p) =
      generatorPermutation s (rowForward 306 p) := by
  decide +kernel

private theorem code_encoding_306 :
    code 306 = ∑ p : Fin 12, (rowForward 306 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_306 : code 306 < code 307 := by
  decide +kernel

private theorem row_image_307 (p : Fin 12) :
    (rows 307).val p = rowForward 307 p := by
  calc
    (rows 307).val p = rowPoint 307 p := (rowPoint_eq 307 p).symm
    _ = rowForward 307 p := by fin_cases p <;> decide +kernel

private theorem transition_check_307 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 307) (generatorPermutation s p) =
      generatorPermutation s (rowForward 307 p) := by
  decide +kernel

private theorem code_encoding_307 :
    code 307 = ∑ p : Fin 12, (rowForward 307 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_307 : code 307 < code 308 := by
  decide +kernel

private theorem row_image_308 (p : Fin 12) :
    (rows 308).val p = rowForward 308 p := by
  calc
    (rows 308).val p = rowPoint 308 p := (rowPoint_eq 308 p).symm
    _ = rowForward 308 p := by fin_cases p <;> decide +kernel

private theorem transition_check_308 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 308) (generatorPermutation s p) =
      generatorPermutation s (rowForward 308 p) := by
  decide +kernel

private theorem code_encoding_308 :
    code 308 = ∑ p : Fin 12, (rowForward 308 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_308 : code 308 < code 309 := by
  decide +kernel

private theorem row_image_309 (p : Fin 12) :
    (rows 309).val p = rowForward 309 p := by
  calc
    (rows 309).val p = rowPoint 309 p := (rowPoint_eq 309 p).symm
    _ = rowForward 309 p := by fin_cases p <;> decide +kernel

private theorem transition_check_309 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 309) (generatorPermutation s p) =
      generatorPermutation s (rowForward 309 p) := by
  decide +kernel

private theorem code_encoding_309 :
    code 309 = ∑ p : Fin 12, (rowForward 309 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_309 : code 309 < code 310 := by
  decide +kernel

private theorem row_image_310 (p : Fin 12) :
    (rows 310).val p = rowForward 310 p := by
  calc
    (rows 310).val p = rowPoint 310 p := (rowPoint_eq 310 p).symm
    _ = rowForward 310 p := by fin_cases p <;> decide +kernel

private theorem transition_check_310 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 310) (generatorPermutation s p) =
      generatorPermutation s (rowForward 310 p) := by
  decide +kernel

private theorem code_encoding_310 :
    code 310 = ∑ p : Fin 12, (rowForward 310 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_310 : code 310 < code 311 := by
  decide +kernel

private theorem row_image_311 (p : Fin 12) :
    (rows 311).val p = rowForward 311 p := by
  calc
    (rows 311).val p = rowPoint 311 p := (rowPoint_eq 311 p).symm
    _ = rowForward 311 p := by fin_cases p <;> decide +kernel

private theorem transition_check_311 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 311) (generatorPermutation s p) =
      generatorPermutation s (rowForward 311 p) := by
  decide +kernel

private theorem code_encoding_311 :
    code 311 = ∑ p : Fin 12, (rowForward 311 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_311 : code 311 < code 312 := by
  decide +kernel

private theorem row_image_312 (p : Fin 12) :
    (rows 312).val p = rowForward 312 p := by
  calc
    (rows 312).val p = rowPoint 312 p := (rowPoint_eq 312 p).symm
    _ = rowForward 312 p := by fin_cases p <;> decide +kernel

private theorem transition_check_312 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 312) (generatorPermutation s p) =
      generatorPermutation s (rowForward 312 p) := by
  decide +kernel

private theorem code_encoding_312 :
    code 312 = ∑ p : Fin 12, (rowForward 312 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_312 : code 312 < code 313 := by
  decide +kernel

private theorem row_image_313 (p : Fin 12) :
    (rows 313).val p = rowForward 313 p := by
  calc
    (rows 313).val p = rowPoint 313 p := (rowPoint_eq 313 p).symm
    _ = rowForward 313 p := by fin_cases p <;> decide +kernel

private theorem transition_check_313 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 313) (generatorPermutation s p) =
      generatorPermutation s (rowForward 313 p) := by
  decide +kernel

private theorem code_encoding_313 :
    code 313 = ∑ p : Fin 12, (rowForward 313 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_313 : code 313 < code 314 := by
  decide +kernel

private theorem row_image_314 (p : Fin 12) :
    (rows 314).val p = rowForward 314 p := by
  calc
    (rows 314).val p = rowPoint 314 p := (rowPoint_eq 314 p).symm
    _ = rowForward 314 p := by fin_cases p <;> decide +kernel

private theorem transition_check_314 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 314) (generatorPermutation s p) =
      generatorPermutation s (rowForward 314 p) := by
  decide +kernel

private theorem code_encoding_314 :
    code 314 = ∑ p : Fin 12, (rowForward 314 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_314 : code 314 < code 315 := by
  decide +kernel

private theorem row_image_315 (p : Fin 12) :
    (rows 315).val p = rowForward 315 p := by
  calc
    (rows 315).val p = rowPoint 315 p := (rowPoint_eq 315 p).symm
    _ = rowForward 315 p := by fin_cases p <;> decide +kernel

private theorem transition_check_315 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 315) (generatorPermutation s p) =
      generatorPermutation s (rowForward 315 p) := by
  decide +kernel

private theorem code_encoding_315 :
    code 315 = ∑ p : Fin 12, (rowForward 315 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_315 : code 315 < code 316 := by
  decide +kernel

private theorem row_image_316 (p : Fin 12) :
    (rows 316).val p = rowForward 316 p := by
  calc
    (rows 316).val p = rowPoint 316 p := (rowPoint_eq 316 p).symm
    _ = rowForward 316 p := by fin_cases p <;> decide +kernel

private theorem transition_check_316 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 316) (generatorPermutation s p) =
      generatorPermutation s (rowForward 316 p) := by
  decide +kernel

private theorem code_encoding_316 :
    code 316 = ∑ p : Fin 12, (rowForward 316 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_316 : code 316 < code 317 := by
  decide +kernel

private theorem row_image_317 (p : Fin 12) :
    (rows 317).val p = rowForward 317 p := by
  calc
    (rows 317).val p = rowPoint 317 p := (rowPoint_eq 317 p).symm
    _ = rowForward 317 p := by fin_cases p <;> decide +kernel

private theorem transition_check_317 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 317) (generatorPermutation s p) =
      generatorPermutation s (rowForward 317 p) := by
  decide +kernel

private theorem code_encoding_317 :
    code 317 = ∑ p : Fin 12, (rowForward 317 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_317 : code 317 < code 318 := by
  decide +kernel

private theorem row_image_318 (p : Fin 12) :
    (rows 318).val p = rowForward 318 p := by
  calc
    (rows 318).val p = rowPoint 318 p := (rowPoint_eq 318 p).symm
    _ = rowForward 318 p := by fin_cases p <;> decide +kernel

private theorem transition_check_318 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 318) (generatorPermutation s p) =
      generatorPermutation s (rowForward 318 p) := by
  decide +kernel

private theorem code_encoding_318 :
    code 318 = ∑ p : Fin 12, (rowForward 318 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_318 : code 318 < code 319 := by
  decide +kernel

private theorem row_image_319 (p : Fin 12) :
    (rows 319).val p = rowForward 319 p := by
  calc
    (rows 319).val p = rowPoint 319 p := (rowPoint_eq 319 p).symm
    _ = rowForward 319 p := by fin_cases p <;> decide +kernel

private theorem transition_check_319 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 319) (generatorPermutation s p) =
      generatorPermutation s (rowForward 319 p) := by
  decide +kernel

private theorem code_encoding_319 :
    code 319 = ∑ p : Fin 12, (rowForward 319 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_319 : code 319 < code 320 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (288 : Fin 495) from rfl))
      (row_image_288 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (289 : Fin 495) from rfl))
      (row_image_289 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (290 : Fin 495) from rfl))
      (row_image_290 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (291 : Fin 495) from rfl))
      (row_image_291 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (292 : Fin 495) from rfl))
      (row_image_292 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (293 : Fin 495) from rfl))
      (row_image_293 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (294 : Fin 495) from rfl))
      (row_image_294 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (295 : Fin 495) from rfl))
      (row_image_295 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (296 : Fin 495) from rfl))
      (row_image_296 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (297 : Fin 495) from rfl))
      (row_image_297 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (298 : Fin 495) from rfl))
      (row_image_298 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (299 : Fin 495) from rfl))
      (row_image_299 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (300 : Fin 495) from rfl))
      (row_image_300 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (301 : Fin 495) from rfl))
      (row_image_301 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (302 : Fin 495) from rfl))
      (row_image_302 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (303 : Fin 495) from rfl))
      (row_image_303 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (304 : Fin 495) from rfl))
      (row_image_304 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (305 : Fin 495) from rfl))
      (row_image_305 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (306 : Fin 495) from rfl))
      (row_image_306 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (307 : Fin 495) from rfl))
      (row_image_307 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (308 : Fin 495) from rfl))
      (row_image_308 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (309 : Fin 495) from rfl))
      (row_image_309 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (310 : Fin 495) from rfl))
      (row_image_310 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (311 : Fin 495) from rfl))
      (row_image_311 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (312 : Fin 495) from rfl))
      (row_image_312 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (313 : Fin 495) from rfl))
      (row_image_313 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (314 : Fin 495) from rfl))
      (row_image_314 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (315 : Fin 495) from rfl))
      (row_image_315 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (316 : Fin 495) from rfl))
      (row_image_316 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (317 : Fin 495) from rfl))
      (row_image_317 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (318 : Fin 495) from rfl))
      (row_image_318 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (319 : Fin 495) from rfl))
      (row_image_319 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (288 : Fin 495) from rfl))
      (transition_check_288 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (289 : Fin 495) from rfl))
      (transition_check_289 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (290 : Fin 495) from rfl))
      (transition_check_290 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (291 : Fin 495) from rfl))
      (transition_check_291 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (292 : Fin 495) from rfl))
      (transition_check_292 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (293 : Fin 495) from rfl))
      (transition_check_293 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (294 : Fin 495) from rfl))
      (transition_check_294 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (295 : Fin 495) from rfl))
      (transition_check_295 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (296 : Fin 495) from rfl))
      (transition_check_296 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (297 : Fin 495) from rfl))
      (transition_check_297 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (298 : Fin 495) from rfl))
      (transition_check_298 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (299 : Fin 495) from rfl))
      (transition_check_299 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (300 : Fin 495) from rfl))
      (transition_check_300 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (301 : Fin 495) from rfl))
      (transition_check_301 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (302 : Fin 495) from rfl))
      (transition_check_302 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (303 : Fin 495) from rfl))
      (transition_check_303 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (304 : Fin 495) from rfl))
      (transition_check_304 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (305 : Fin 495) from rfl))
      (transition_check_305 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (306 : Fin 495) from rfl))
      (transition_check_306 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (307 : Fin 495) from rfl))
      (transition_check_307 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (308 : Fin 495) from rfl))
      (transition_check_308 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (309 : Fin 495) from rfl))
      (transition_check_309 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (310 : Fin 495) from rfl))
      (transition_check_310 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (311 : Fin 495) from rfl))
      (transition_check_311 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (312 : Fin 495) from rfl))
      (transition_check_312 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (313 : Fin 495) from rfl))
      (transition_check_313 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (314 : Fin 495) from rfl))
      (transition_check_314 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (315 : Fin 495) from rfl))
      (transition_check_315 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (316 : Fin 495) from rfl))
      (transition_check_316 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (317 : Fin 495) from rfl))
      (transition_check_317 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (318 : Fin 495) from rfl))
      (transition_check_318 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (319 : Fin 495) from rfl))
      (transition_check_319 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (288 : Fin 495) from rfl))
      code_encoding_288
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (289 : Fin 495) from rfl))
      code_encoding_289
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (290 : Fin 495) from rfl))
      code_encoding_290
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (291 : Fin 495) from rfl))
      code_encoding_291
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (292 : Fin 495) from rfl))
      code_encoding_292
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (293 : Fin 495) from rfl))
      code_encoding_293
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (294 : Fin 495) from rfl))
      code_encoding_294
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (295 : Fin 495) from rfl))
      code_encoding_295
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (296 : Fin 495) from rfl))
      code_encoding_296
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (297 : Fin 495) from rfl))
      code_encoding_297
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (298 : Fin 495) from rfl))
      code_encoding_298
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (299 : Fin 495) from rfl))
      code_encoding_299
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (300 : Fin 495) from rfl))
      code_encoding_300
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (301 : Fin 495) from rfl))
      code_encoding_301
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (302 : Fin 495) from rfl))
      code_encoding_302
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (303 : Fin 495) from rfl))
      code_encoding_303
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (304 : Fin 495) from rfl))
      code_encoding_304
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (305 : Fin 495) from rfl))
      code_encoding_305
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (306 : Fin 495) from rfl))
      code_encoding_306
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (307 : Fin 495) from rfl))
      code_encoding_307
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (308 : Fin 495) from rfl))
      code_encoding_308
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (309 : Fin 495) from rfl))
      code_encoding_309
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (310 : Fin 495) from rfl))
      code_encoding_310
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (311 : Fin 495) from rfl))
      code_encoding_311
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (312 : Fin 495) from rfl))
      code_encoding_312
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (313 : Fin 495) from rfl))
      code_encoding_313
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (314 : Fin 495) from rfl))
      code_encoding_314
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (315 : Fin 495) from rfl))
      code_encoding_315
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (316 : Fin 495) from rfl))
      code_encoding_316
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (317 : Fin 495) from rfl))
      code_encoding_317
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (318 : Fin 495) from rfl))
      code_encoding_318
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (319 : Fin 495) from rfl))
      code_encoding_319

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (288 : Fin 495) from rfl))
    intro h
    exact code_adjacent_288
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (289 : Fin 495) from rfl))
    intro h
    exact code_adjacent_289
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (290 : Fin 495) from rfl))
    intro h
    exact code_adjacent_290
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (291 : Fin 495) from rfl))
    intro h
    exact code_adjacent_291
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (292 : Fin 495) from rfl))
    intro h
    exact code_adjacent_292
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (293 : Fin 495) from rfl))
    intro h
    exact code_adjacent_293
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (294 : Fin 495) from rfl))
    intro h
    exact code_adjacent_294
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (295 : Fin 495) from rfl))
    intro h
    exact code_adjacent_295
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (296 : Fin 495) from rfl))
    intro h
    exact code_adjacent_296
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (297 : Fin 495) from rfl))
    intro h
    exact code_adjacent_297
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (298 : Fin 495) from rfl))
    intro h
    exact code_adjacent_298
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (299 : Fin 495) from rfl))
    intro h
    exact code_adjacent_299
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (300 : Fin 495) from rfl))
    intro h
    exact code_adjacent_300
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (301 : Fin 495) from rfl))
    intro h
    exact code_adjacent_301
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (302 : Fin 495) from rfl))
    intro h
    exact code_adjacent_302
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (303 : Fin 495) from rfl))
    intro h
    exact code_adjacent_303
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (304 : Fin 495) from rfl))
    intro h
    exact code_adjacent_304
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (305 : Fin 495) from rfl))
    intro h
    exact code_adjacent_305
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (306 : Fin 495) from rfl))
    intro h
    exact code_adjacent_306
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (307 : Fin 495) from rfl))
    intro h
    exact code_adjacent_307
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (308 : Fin 495) from rfl))
    intro h
    exact code_adjacent_308
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (309 : Fin 495) from rfl))
    intro h
    exact code_adjacent_309
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (310 : Fin 495) from rfl))
    intro h
    exact code_adjacent_310
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (311 : Fin 495) from rfl))
    intro h
    exact code_adjacent_311
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (312 : Fin 495) from rfl))
    intro h
    exact code_adjacent_312
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (313 : Fin 495) from rfl))
    intro h
    exact code_adjacent_313
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (314 : Fin 495) from rfl))
    intro h
    exact code_adjacent_314
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (315 : Fin 495) from rfl))
    intro h
    exact code_adjacent_315
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (316 : Fin 495) from rfl))
    intro h
    exact code_adjacent_316
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (317 : Fin 495) from rfl))
    intro h
    exact code_adjacent_317
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (318 : Fin 495) from rfl))
    intro h
    exact code_adjacent_318
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (319 : Fin 495) from rfl))
    intro h
    exact code_adjacent_319

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock09

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows320..351.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock10
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨320+i.val,by omega⟩

private theorem row_image_320 (p : Fin 12) :
    (rows 320).val p = rowForward 320 p := by
  calc
    (rows 320).val p = rowPoint 320 p := (rowPoint_eq 320 p).symm
    _ = rowForward 320 p := by fin_cases p <;> decide +kernel

private theorem transition_check_320 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 320) (generatorPermutation s p) =
      generatorPermutation s (rowForward 320 p) := by
  decide +kernel

private theorem code_encoding_320 :
    code 320 = ∑ p : Fin 12, (rowForward 320 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_320 : code 320 < code 321 := by
  decide +kernel

private theorem row_image_321 (p : Fin 12) :
    (rows 321).val p = rowForward 321 p := by
  calc
    (rows 321).val p = rowPoint 321 p := (rowPoint_eq 321 p).symm
    _ = rowForward 321 p := by fin_cases p <;> decide +kernel

private theorem transition_check_321 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 321) (generatorPermutation s p) =
      generatorPermutation s (rowForward 321 p) := by
  decide +kernel

private theorem code_encoding_321 :
    code 321 = ∑ p : Fin 12, (rowForward 321 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_321 : code 321 < code 322 := by
  decide +kernel

private theorem row_image_322 (p : Fin 12) :
    (rows 322).val p = rowForward 322 p := by
  calc
    (rows 322).val p = rowPoint 322 p := (rowPoint_eq 322 p).symm
    _ = rowForward 322 p := by fin_cases p <;> decide +kernel

private theorem transition_check_322 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 322) (generatorPermutation s p) =
      generatorPermutation s (rowForward 322 p) := by
  decide +kernel

private theorem code_encoding_322 :
    code 322 = ∑ p : Fin 12, (rowForward 322 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_322 : code 322 < code 323 := by
  decide +kernel

private theorem row_image_323 (p : Fin 12) :
    (rows 323).val p = rowForward 323 p := by
  calc
    (rows 323).val p = rowPoint 323 p := (rowPoint_eq 323 p).symm
    _ = rowForward 323 p := by fin_cases p <;> decide +kernel

private theorem transition_check_323 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 323) (generatorPermutation s p) =
      generatorPermutation s (rowForward 323 p) := by
  decide +kernel

private theorem code_encoding_323 :
    code 323 = ∑ p : Fin 12, (rowForward 323 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_323 : code 323 < code 324 := by
  decide +kernel

private theorem row_image_324 (p : Fin 12) :
    (rows 324).val p = rowForward 324 p := by
  calc
    (rows 324).val p = rowPoint 324 p := (rowPoint_eq 324 p).symm
    _ = rowForward 324 p := by fin_cases p <;> decide +kernel

private theorem transition_check_324 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 324) (generatorPermutation s p) =
      generatorPermutation s (rowForward 324 p) := by
  decide +kernel

private theorem code_encoding_324 :
    code 324 = ∑ p : Fin 12, (rowForward 324 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_324 : code 324 < code 325 := by
  decide +kernel

private theorem row_image_325 (p : Fin 12) :
    (rows 325).val p = rowForward 325 p := by
  calc
    (rows 325).val p = rowPoint 325 p := (rowPoint_eq 325 p).symm
    _ = rowForward 325 p := by fin_cases p <;> decide +kernel

private theorem transition_check_325 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 325) (generatorPermutation s p) =
      generatorPermutation s (rowForward 325 p) := by
  decide +kernel

private theorem code_encoding_325 :
    code 325 = ∑ p : Fin 12, (rowForward 325 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_325 : code 325 < code 326 := by
  decide +kernel

private theorem row_image_326 (p : Fin 12) :
    (rows 326).val p = rowForward 326 p := by
  calc
    (rows 326).val p = rowPoint 326 p := (rowPoint_eq 326 p).symm
    _ = rowForward 326 p := by fin_cases p <;> decide +kernel

private theorem transition_check_326 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 326) (generatorPermutation s p) =
      generatorPermutation s (rowForward 326 p) := by
  decide +kernel

private theorem code_encoding_326 :
    code 326 = ∑ p : Fin 12, (rowForward 326 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_326 : code 326 < code 327 := by
  decide +kernel

private theorem row_image_327 (p : Fin 12) :
    (rows 327).val p = rowForward 327 p := by
  calc
    (rows 327).val p = rowPoint 327 p := (rowPoint_eq 327 p).symm
    _ = rowForward 327 p := by fin_cases p <;> decide +kernel

private theorem transition_check_327 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 327) (generatorPermutation s p) =
      generatorPermutation s (rowForward 327 p) := by
  decide +kernel

private theorem code_encoding_327 :
    code 327 = ∑ p : Fin 12, (rowForward 327 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_327 : code 327 < code 328 := by
  decide +kernel

private theorem row_image_328 (p : Fin 12) :
    (rows 328).val p = rowForward 328 p := by
  calc
    (rows 328).val p = rowPoint 328 p := (rowPoint_eq 328 p).symm
    _ = rowForward 328 p := by fin_cases p <;> decide +kernel

private theorem transition_check_328 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 328) (generatorPermutation s p) =
      generatorPermutation s (rowForward 328 p) := by
  decide +kernel

private theorem code_encoding_328 :
    code 328 = ∑ p : Fin 12, (rowForward 328 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_328 : code 328 < code 329 := by
  decide +kernel

private theorem row_image_329 (p : Fin 12) :
    (rows 329).val p = rowForward 329 p := by
  calc
    (rows 329).val p = rowPoint 329 p := (rowPoint_eq 329 p).symm
    _ = rowForward 329 p := by fin_cases p <;> decide +kernel

private theorem transition_check_329 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 329) (generatorPermutation s p) =
      generatorPermutation s (rowForward 329 p) := by
  decide +kernel

private theorem code_encoding_329 :
    code 329 = ∑ p : Fin 12, (rowForward 329 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_329 : code 329 < code 330 := by
  decide +kernel

private theorem row_image_330 (p : Fin 12) :
    (rows 330).val p = rowForward 330 p := by
  calc
    (rows 330).val p = rowPoint 330 p := (rowPoint_eq 330 p).symm
    _ = rowForward 330 p := by fin_cases p <;> decide +kernel

private theorem transition_check_330 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 330) (generatorPermutation s p) =
      generatorPermutation s (rowForward 330 p) := by
  decide +kernel

private theorem code_encoding_330 :
    code 330 = ∑ p : Fin 12, (rowForward 330 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_330 : code 330 < code 331 := by
  decide +kernel

private theorem row_image_331 (p : Fin 12) :
    (rows 331).val p = rowForward 331 p := by
  calc
    (rows 331).val p = rowPoint 331 p := (rowPoint_eq 331 p).symm
    _ = rowForward 331 p := by fin_cases p <;> decide +kernel

private theorem transition_check_331 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 331) (generatorPermutation s p) =
      generatorPermutation s (rowForward 331 p) := by
  decide +kernel

private theorem code_encoding_331 :
    code 331 = ∑ p : Fin 12, (rowForward 331 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_331 : code 331 < code 332 := by
  decide +kernel

private theorem row_image_332 (p : Fin 12) :
    (rows 332).val p = rowForward 332 p := by
  calc
    (rows 332).val p = rowPoint 332 p := (rowPoint_eq 332 p).symm
    _ = rowForward 332 p := by fin_cases p <;> decide +kernel

private theorem transition_check_332 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 332) (generatorPermutation s p) =
      generatorPermutation s (rowForward 332 p) := by
  decide +kernel

private theorem code_encoding_332 :
    code 332 = ∑ p : Fin 12, (rowForward 332 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_332 : code 332 < code 333 := by
  decide +kernel

private theorem row_image_333 (p : Fin 12) :
    (rows 333).val p = rowForward 333 p := by
  calc
    (rows 333).val p = rowPoint 333 p := (rowPoint_eq 333 p).symm
    _ = rowForward 333 p := by fin_cases p <;> decide +kernel

private theorem transition_check_333 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 333) (generatorPermutation s p) =
      generatorPermutation s (rowForward 333 p) := by
  decide +kernel

private theorem code_encoding_333 :
    code 333 = ∑ p : Fin 12, (rowForward 333 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_333 : code 333 < code 334 := by
  decide +kernel

private theorem row_image_334 (p : Fin 12) :
    (rows 334).val p = rowForward 334 p := by
  calc
    (rows 334).val p = rowPoint 334 p := (rowPoint_eq 334 p).symm
    _ = rowForward 334 p := by fin_cases p <;> decide +kernel

private theorem transition_check_334 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 334) (generatorPermutation s p) =
      generatorPermutation s (rowForward 334 p) := by
  decide +kernel

private theorem code_encoding_334 :
    code 334 = ∑ p : Fin 12, (rowForward 334 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_334 : code 334 < code 335 := by
  decide +kernel

private theorem row_image_335 (p : Fin 12) :
    (rows 335).val p = rowForward 335 p := by
  calc
    (rows 335).val p = rowPoint 335 p := (rowPoint_eq 335 p).symm
    _ = rowForward 335 p := by fin_cases p <;> decide +kernel

private theorem transition_check_335 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 335) (generatorPermutation s p) =
      generatorPermutation s (rowForward 335 p) := by
  decide +kernel

private theorem code_encoding_335 :
    code 335 = ∑ p : Fin 12, (rowForward 335 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_335 : code 335 < code 336 := by
  decide +kernel

private theorem row_image_336 (p : Fin 12) :
    (rows 336).val p = rowForward 336 p := by
  calc
    (rows 336).val p = rowPoint 336 p := (rowPoint_eq 336 p).symm
    _ = rowForward 336 p := by fin_cases p <;> decide +kernel

private theorem transition_check_336 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 336) (generatorPermutation s p) =
      generatorPermutation s (rowForward 336 p) := by
  decide +kernel

private theorem code_encoding_336 :
    code 336 = ∑ p : Fin 12, (rowForward 336 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_336 : code 336 < code 337 := by
  decide +kernel

private theorem row_image_337 (p : Fin 12) :
    (rows 337).val p = rowForward 337 p := by
  calc
    (rows 337).val p = rowPoint 337 p := (rowPoint_eq 337 p).symm
    _ = rowForward 337 p := by fin_cases p <;> decide +kernel

private theorem transition_check_337 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 337) (generatorPermutation s p) =
      generatorPermutation s (rowForward 337 p) := by
  decide +kernel

private theorem code_encoding_337 :
    code 337 = ∑ p : Fin 12, (rowForward 337 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_337 : code 337 < code 338 := by
  decide +kernel

private theorem row_image_338 (p : Fin 12) :
    (rows 338).val p = rowForward 338 p := by
  calc
    (rows 338).val p = rowPoint 338 p := (rowPoint_eq 338 p).symm
    _ = rowForward 338 p := by fin_cases p <;> decide +kernel

private theorem transition_check_338 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 338) (generatorPermutation s p) =
      generatorPermutation s (rowForward 338 p) := by
  decide +kernel

private theorem code_encoding_338 :
    code 338 = ∑ p : Fin 12, (rowForward 338 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_338 : code 338 < code 339 := by
  decide +kernel

private theorem row_image_339 (p : Fin 12) :
    (rows 339).val p = rowForward 339 p := by
  calc
    (rows 339).val p = rowPoint 339 p := (rowPoint_eq 339 p).symm
    _ = rowForward 339 p := by fin_cases p <;> decide +kernel

private theorem transition_check_339 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 339) (generatorPermutation s p) =
      generatorPermutation s (rowForward 339 p) := by
  decide +kernel

private theorem code_encoding_339 :
    code 339 = ∑ p : Fin 12, (rowForward 339 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_339 : code 339 < code 340 := by
  decide +kernel

private theorem row_image_340 (p : Fin 12) :
    (rows 340).val p = rowForward 340 p := by
  calc
    (rows 340).val p = rowPoint 340 p := (rowPoint_eq 340 p).symm
    _ = rowForward 340 p := by fin_cases p <;> decide +kernel

private theorem transition_check_340 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 340) (generatorPermutation s p) =
      generatorPermutation s (rowForward 340 p) := by
  decide +kernel

private theorem code_encoding_340 :
    code 340 = ∑ p : Fin 12, (rowForward 340 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_340 : code 340 < code 341 := by
  decide +kernel

private theorem row_image_341 (p : Fin 12) :
    (rows 341).val p = rowForward 341 p := by
  calc
    (rows 341).val p = rowPoint 341 p := (rowPoint_eq 341 p).symm
    _ = rowForward 341 p := by fin_cases p <;> decide +kernel

private theorem transition_check_341 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 341) (generatorPermutation s p) =
      generatorPermutation s (rowForward 341 p) := by
  decide +kernel

private theorem code_encoding_341 :
    code 341 = ∑ p : Fin 12, (rowForward 341 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_341 : code 341 < code 342 := by
  decide +kernel

private theorem row_image_342 (p : Fin 12) :
    (rows 342).val p = rowForward 342 p := by
  calc
    (rows 342).val p = rowPoint 342 p := (rowPoint_eq 342 p).symm
    _ = rowForward 342 p := by fin_cases p <;> decide +kernel

private theorem transition_check_342 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 342) (generatorPermutation s p) =
      generatorPermutation s (rowForward 342 p) := by
  decide +kernel

private theorem code_encoding_342 :
    code 342 = ∑ p : Fin 12, (rowForward 342 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_342 : code 342 < code 343 := by
  decide +kernel

private theorem row_image_343 (p : Fin 12) :
    (rows 343).val p = rowForward 343 p := by
  calc
    (rows 343).val p = rowPoint 343 p := (rowPoint_eq 343 p).symm
    _ = rowForward 343 p := by fin_cases p <;> decide +kernel

private theorem transition_check_343 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 343) (generatorPermutation s p) =
      generatorPermutation s (rowForward 343 p) := by
  decide +kernel

private theorem code_encoding_343 :
    code 343 = ∑ p : Fin 12, (rowForward 343 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_343 : code 343 < code 344 := by
  decide +kernel

private theorem row_image_344 (p : Fin 12) :
    (rows 344).val p = rowForward 344 p := by
  calc
    (rows 344).val p = rowPoint 344 p := (rowPoint_eq 344 p).symm
    _ = rowForward 344 p := by fin_cases p <;> decide +kernel

private theorem transition_check_344 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 344) (generatorPermutation s p) =
      generatorPermutation s (rowForward 344 p) := by
  decide +kernel

private theorem code_encoding_344 :
    code 344 = ∑ p : Fin 12, (rowForward 344 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_344 : code 344 < code 345 := by
  decide +kernel

private theorem row_image_345 (p : Fin 12) :
    (rows 345).val p = rowForward 345 p := by
  calc
    (rows 345).val p = rowPoint 345 p := (rowPoint_eq 345 p).symm
    _ = rowForward 345 p := by fin_cases p <;> decide +kernel

private theorem transition_check_345 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 345) (generatorPermutation s p) =
      generatorPermutation s (rowForward 345 p) := by
  decide +kernel

private theorem code_encoding_345 :
    code 345 = ∑ p : Fin 12, (rowForward 345 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_345 : code 345 < code 346 := by
  decide +kernel

private theorem row_image_346 (p : Fin 12) :
    (rows 346).val p = rowForward 346 p := by
  calc
    (rows 346).val p = rowPoint 346 p := (rowPoint_eq 346 p).symm
    _ = rowForward 346 p := by fin_cases p <;> decide +kernel

private theorem transition_check_346 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 346) (generatorPermutation s p) =
      generatorPermutation s (rowForward 346 p) := by
  decide +kernel

private theorem code_encoding_346 :
    code 346 = ∑ p : Fin 12, (rowForward 346 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_346 : code 346 < code 347 := by
  decide +kernel

private theorem row_image_347 (p : Fin 12) :
    (rows 347).val p = rowForward 347 p := by
  calc
    (rows 347).val p = rowPoint 347 p := (rowPoint_eq 347 p).symm
    _ = rowForward 347 p := by fin_cases p <;> decide +kernel

private theorem transition_check_347 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 347) (generatorPermutation s p) =
      generatorPermutation s (rowForward 347 p) := by
  decide +kernel

private theorem code_encoding_347 :
    code 347 = ∑ p : Fin 12, (rowForward 347 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_347 : code 347 < code 348 := by
  decide +kernel

private theorem row_image_348 (p : Fin 12) :
    (rows 348).val p = rowForward 348 p := by
  calc
    (rows 348).val p = rowPoint 348 p := (rowPoint_eq 348 p).symm
    _ = rowForward 348 p := by fin_cases p <;> decide +kernel

private theorem transition_check_348 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 348) (generatorPermutation s p) =
      generatorPermutation s (rowForward 348 p) := by
  decide +kernel

private theorem code_encoding_348 :
    code 348 = ∑ p : Fin 12, (rowForward 348 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_348 : code 348 < code 349 := by
  decide +kernel

private theorem row_image_349 (p : Fin 12) :
    (rows 349).val p = rowForward 349 p := by
  calc
    (rows 349).val p = rowPoint 349 p := (rowPoint_eq 349 p).symm
    _ = rowForward 349 p := by fin_cases p <;> decide +kernel

private theorem transition_check_349 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 349) (generatorPermutation s p) =
      generatorPermutation s (rowForward 349 p) := by
  decide +kernel

private theorem code_encoding_349 :
    code 349 = ∑ p : Fin 12, (rowForward 349 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_349 : code 349 < code 350 := by
  decide +kernel

private theorem row_image_350 (p : Fin 12) :
    (rows 350).val p = rowForward 350 p := by
  calc
    (rows 350).val p = rowPoint 350 p := (rowPoint_eq 350 p).symm
    _ = rowForward 350 p := by fin_cases p <;> decide +kernel

private theorem transition_check_350 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 350) (generatorPermutation s p) =
      generatorPermutation s (rowForward 350 p) := by
  decide +kernel

private theorem code_encoding_350 :
    code 350 = ∑ p : Fin 12, (rowForward 350 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_350 : code 350 < code 351 := by
  decide +kernel

private theorem row_image_351 (p : Fin 12) :
    (rows 351).val p = rowForward 351 p := by
  calc
    (rows 351).val p = rowPoint 351 p := (rowPoint_eq 351 p).symm
    _ = rowForward 351 p := by fin_cases p <;> decide +kernel

private theorem transition_check_351 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 351) (generatorPermutation s p) =
      generatorPermutation s (rowForward 351 p) := by
  decide +kernel

private theorem code_encoding_351 :
    code 351 = ∑ p : Fin 12, (rowForward 351 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_351 : code 351 < code 352 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (320 : Fin 495) from rfl))
      (row_image_320 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (321 : Fin 495) from rfl))
      (row_image_321 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (322 : Fin 495) from rfl))
      (row_image_322 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (323 : Fin 495) from rfl))
      (row_image_323 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (324 : Fin 495) from rfl))
      (row_image_324 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (325 : Fin 495) from rfl))
      (row_image_325 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (326 : Fin 495) from rfl))
      (row_image_326 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (327 : Fin 495) from rfl))
      (row_image_327 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (328 : Fin 495) from rfl))
      (row_image_328 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (329 : Fin 495) from rfl))
      (row_image_329 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (330 : Fin 495) from rfl))
      (row_image_330 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (331 : Fin 495) from rfl))
      (row_image_331 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (332 : Fin 495) from rfl))
      (row_image_332 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (333 : Fin 495) from rfl))
      (row_image_333 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (334 : Fin 495) from rfl))
      (row_image_334 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (335 : Fin 495) from rfl))
      (row_image_335 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (336 : Fin 495) from rfl))
      (row_image_336 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (337 : Fin 495) from rfl))
      (row_image_337 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (338 : Fin 495) from rfl))
      (row_image_338 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (339 : Fin 495) from rfl))
      (row_image_339 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (340 : Fin 495) from rfl))
      (row_image_340 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (341 : Fin 495) from rfl))
      (row_image_341 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (342 : Fin 495) from rfl))
      (row_image_342 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (343 : Fin 495) from rfl))
      (row_image_343 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (344 : Fin 495) from rfl))
      (row_image_344 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (345 : Fin 495) from rfl))
      (row_image_345 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (346 : Fin 495) from rfl))
      (row_image_346 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (347 : Fin 495) from rfl))
      (row_image_347 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (348 : Fin 495) from rfl))
      (row_image_348 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (349 : Fin 495) from rfl))
      (row_image_349 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (350 : Fin 495) from rfl))
      (row_image_350 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (351 : Fin 495) from rfl))
      (row_image_351 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (320 : Fin 495) from rfl))
      (transition_check_320 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (321 : Fin 495) from rfl))
      (transition_check_321 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (322 : Fin 495) from rfl))
      (transition_check_322 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (323 : Fin 495) from rfl))
      (transition_check_323 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (324 : Fin 495) from rfl))
      (transition_check_324 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (325 : Fin 495) from rfl))
      (transition_check_325 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (326 : Fin 495) from rfl))
      (transition_check_326 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (327 : Fin 495) from rfl))
      (transition_check_327 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (328 : Fin 495) from rfl))
      (transition_check_328 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (329 : Fin 495) from rfl))
      (transition_check_329 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (330 : Fin 495) from rfl))
      (transition_check_330 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (331 : Fin 495) from rfl))
      (transition_check_331 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (332 : Fin 495) from rfl))
      (transition_check_332 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (333 : Fin 495) from rfl))
      (transition_check_333 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (334 : Fin 495) from rfl))
      (transition_check_334 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (335 : Fin 495) from rfl))
      (transition_check_335 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (336 : Fin 495) from rfl))
      (transition_check_336 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (337 : Fin 495) from rfl))
      (transition_check_337 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (338 : Fin 495) from rfl))
      (transition_check_338 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (339 : Fin 495) from rfl))
      (transition_check_339 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (340 : Fin 495) from rfl))
      (transition_check_340 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (341 : Fin 495) from rfl))
      (transition_check_341 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (342 : Fin 495) from rfl))
      (transition_check_342 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (343 : Fin 495) from rfl))
      (transition_check_343 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (344 : Fin 495) from rfl))
      (transition_check_344 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (345 : Fin 495) from rfl))
      (transition_check_345 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (346 : Fin 495) from rfl))
      (transition_check_346 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (347 : Fin 495) from rfl))
      (transition_check_347 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (348 : Fin 495) from rfl))
      (transition_check_348 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (349 : Fin 495) from rfl))
      (transition_check_349 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (350 : Fin 495) from rfl))
      (transition_check_350 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (351 : Fin 495) from rfl))
      (transition_check_351 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (320 : Fin 495) from rfl))
      code_encoding_320
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (321 : Fin 495) from rfl))
      code_encoding_321
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (322 : Fin 495) from rfl))
      code_encoding_322
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (323 : Fin 495) from rfl))
      code_encoding_323
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (324 : Fin 495) from rfl))
      code_encoding_324
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (325 : Fin 495) from rfl))
      code_encoding_325
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (326 : Fin 495) from rfl))
      code_encoding_326
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (327 : Fin 495) from rfl))
      code_encoding_327
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (328 : Fin 495) from rfl))
      code_encoding_328
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (329 : Fin 495) from rfl))
      code_encoding_329
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (330 : Fin 495) from rfl))
      code_encoding_330
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (331 : Fin 495) from rfl))
      code_encoding_331
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (332 : Fin 495) from rfl))
      code_encoding_332
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (333 : Fin 495) from rfl))
      code_encoding_333
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (334 : Fin 495) from rfl))
      code_encoding_334
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (335 : Fin 495) from rfl))
      code_encoding_335
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (336 : Fin 495) from rfl))
      code_encoding_336
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (337 : Fin 495) from rfl))
      code_encoding_337
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (338 : Fin 495) from rfl))
      code_encoding_338
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (339 : Fin 495) from rfl))
      code_encoding_339
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (340 : Fin 495) from rfl))
      code_encoding_340
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (341 : Fin 495) from rfl))
      code_encoding_341
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (342 : Fin 495) from rfl))
      code_encoding_342
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (343 : Fin 495) from rfl))
      code_encoding_343
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (344 : Fin 495) from rfl))
      code_encoding_344
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (345 : Fin 495) from rfl))
      code_encoding_345
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (346 : Fin 495) from rfl))
      code_encoding_346
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (347 : Fin 495) from rfl))
      code_encoding_347
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (348 : Fin 495) from rfl))
      code_encoding_348
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (349 : Fin 495) from rfl))
      code_encoding_349
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (350 : Fin 495) from rfl))
      code_encoding_350
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (351 : Fin 495) from rfl))
      code_encoding_351

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (320 : Fin 495) from rfl))
    intro h
    exact code_adjacent_320
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (321 : Fin 495) from rfl))
    intro h
    exact code_adjacent_321
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (322 : Fin 495) from rfl))
    intro h
    exact code_adjacent_322
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (323 : Fin 495) from rfl))
    intro h
    exact code_adjacent_323
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (324 : Fin 495) from rfl))
    intro h
    exact code_adjacent_324
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (325 : Fin 495) from rfl))
    intro h
    exact code_adjacent_325
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (326 : Fin 495) from rfl))
    intro h
    exact code_adjacent_326
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (327 : Fin 495) from rfl))
    intro h
    exact code_adjacent_327
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (328 : Fin 495) from rfl))
    intro h
    exact code_adjacent_328
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (329 : Fin 495) from rfl))
    intro h
    exact code_adjacent_329
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (330 : Fin 495) from rfl))
    intro h
    exact code_adjacent_330
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (331 : Fin 495) from rfl))
    intro h
    exact code_adjacent_331
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (332 : Fin 495) from rfl))
    intro h
    exact code_adjacent_332
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (333 : Fin 495) from rfl))
    intro h
    exact code_adjacent_333
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (334 : Fin 495) from rfl))
    intro h
    exact code_adjacent_334
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (335 : Fin 495) from rfl))
    intro h
    exact code_adjacent_335
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (336 : Fin 495) from rfl))
    intro h
    exact code_adjacent_336
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (337 : Fin 495) from rfl))
    intro h
    exact code_adjacent_337
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (338 : Fin 495) from rfl))
    intro h
    exact code_adjacent_338
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (339 : Fin 495) from rfl))
    intro h
    exact code_adjacent_339
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (340 : Fin 495) from rfl))
    intro h
    exact code_adjacent_340
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (341 : Fin 495) from rfl))
    intro h
    exact code_adjacent_341
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (342 : Fin 495) from rfl))
    intro h
    exact code_adjacent_342
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (343 : Fin 495) from rfl))
    intro h
    exact code_adjacent_343
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (344 : Fin 495) from rfl))
    intro h
    exact code_adjacent_344
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (345 : Fin 495) from rfl))
    intro h
    exact code_adjacent_345
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (346 : Fin 495) from rfl))
    intro h
    exact code_adjacent_346
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (347 : Fin 495) from rfl))
    intro h
    exact code_adjacent_347
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (348 : Fin 495) from rfl))
    intro h
    exact code_adjacent_348
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (349 : Fin 495) from rfl))
    intro h
    exact code_adjacent_349
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (350 : Fin 495) from rfl))
    intro h
    exact code_adjacent_350
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (351 : Fin 495) from rfl))
    intro h
    exact code_adjacent_351

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock10

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows352..383.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock11
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨352+i.val,by omega⟩

private theorem row_image_352 (p : Fin 12) :
    (rows 352).val p = rowForward 352 p := by
  calc
    (rows 352).val p = rowPoint 352 p := (rowPoint_eq 352 p).symm
    _ = rowForward 352 p := by fin_cases p <;> decide +kernel

private theorem transition_check_352 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 352) (generatorPermutation s p) =
      generatorPermutation s (rowForward 352 p) := by
  decide +kernel

private theorem code_encoding_352 :
    code 352 = ∑ p : Fin 12, (rowForward 352 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_352 : code 352 < code 353 := by
  decide +kernel

private theorem row_image_353 (p : Fin 12) :
    (rows 353).val p = rowForward 353 p := by
  calc
    (rows 353).val p = rowPoint 353 p := (rowPoint_eq 353 p).symm
    _ = rowForward 353 p := by fin_cases p <;> decide +kernel

private theorem transition_check_353 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 353) (generatorPermutation s p) =
      generatorPermutation s (rowForward 353 p) := by
  decide +kernel

private theorem code_encoding_353 :
    code 353 = ∑ p : Fin 12, (rowForward 353 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_353 : code 353 < code 354 := by
  decide +kernel

private theorem row_image_354 (p : Fin 12) :
    (rows 354).val p = rowForward 354 p := by
  calc
    (rows 354).val p = rowPoint 354 p := (rowPoint_eq 354 p).symm
    _ = rowForward 354 p := by fin_cases p <;> decide +kernel

private theorem transition_check_354 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 354) (generatorPermutation s p) =
      generatorPermutation s (rowForward 354 p) := by
  decide +kernel

private theorem code_encoding_354 :
    code 354 = ∑ p : Fin 12, (rowForward 354 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_354 : code 354 < code 355 := by
  decide +kernel

private theorem row_image_355 (p : Fin 12) :
    (rows 355).val p = rowForward 355 p := by
  calc
    (rows 355).val p = rowPoint 355 p := (rowPoint_eq 355 p).symm
    _ = rowForward 355 p := by fin_cases p <;> decide +kernel

private theorem transition_check_355 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 355) (generatorPermutation s p) =
      generatorPermutation s (rowForward 355 p) := by
  decide +kernel

private theorem code_encoding_355 :
    code 355 = ∑ p : Fin 12, (rowForward 355 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_355 : code 355 < code 356 := by
  decide +kernel

private theorem row_image_356 (p : Fin 12) :
    (rows 356).val p = rowForward 356 p := by
  calc
    (rows 356).val p = rowPoint 356 p := (rowPoint_eq 356 p).symm
    _ = rowForward 356 p := by fin_cases p <;> decide +kernel

private theorem transition_check_356 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 356) (generatorPermutation s p) =
      generatorPermutation s (rowForward 356 p) := by
  decide +kernel

private theorem code_encoding_356 :
    code 356 = ∑ p : Fin 12, (rowForward 356 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_356 : code 356 < code 357 := by
  decide +kernel

private theorem row_image_357 (p : Fin 12) :
    (rows 357).val p = rowForward 357 p := by
  calc
    (rows 357).val p = rowPoint 357 p := (rowPoint_eq 357 p).symm
    _ = rowForward 357 p := by fin_cases p <;> decide +kernel

private theorem transition_check_357 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 357) (generatorPermutation s p) =
      generatorPermutation s (rowForward 357 p) := by
  decide +kernel

private theorem code_encoding_357 :
    code 357 = ∑ p : Fin 12, (rowForward 357 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_357 : code 357 < code 358 := by
  decide +kernel

private theorem row_image_358 (p : Fin 12) :
    (rows 358).val p = rowForward 358 p := by
  calc
    (rows 358).val p = rowPoint 358 p := (rowPoint_eq 358 p).symm
    _ = rowForward 358 p := by fin_cases p <;> decide +kernel

private theorem transition_check_358 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 358) (generatorPermutation s p) =
      generatorPermutation s (rowForward 358 p) := by
  decide +kernel

private theorem code_encoding_358 :
    code 358 = ∑ p : Fin 12, (rowForward 358 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_358 : code 358 < code 359 := by
  decide +kernel

private theorem row_image_359 (p : Fin 12) :
    (rows 359).val p = rowForward 359 p := by
  calc
    (rows 359).val p = rowPoint 359 p := (rowPoint_eq 359 p).symm
    _ = rowForward 359 p := by fin_cases p <;> decide +kernel

private theorem transition_check_359 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 359) (generatorPermutation s p) =
      generatorPermutation s (rowForward 359 p) := by
  decide +kernel

private theorem code_encoding_359 :
    code 359 = ∑ p : Fin 12, (rowForward 359 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_359 : code 359 < code 360 := by
  decide +kernel

private theorem row_image_360 (p : Fin 12) :
    (rows 360).val p = rowForward 360 p := by
  calc
    (rows 360).val p = rowPoint 360 p := (rowPoint_eq 360 p).symm
    _ = rowForward 360 p := by fin_cases p <;> decide +kernel

private theorem transition_check_360 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 360) (generatorPermutation s p) =
      generatorPermutation s (rowForward 360 p) := by
  decide +kernel

private theorem code_encoding_360 :
    code 360 = ∑ p : Fin 12, (rowForward 360 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_360 : code 360 < code 361 := by
  decide +kernel

private theorem row_image_361 (p : Fin 12) :
    (rows 361).val p = rowForward 361 p := by
  calc
    (rows 361).val p = rowPoint 361 p := (rowPoint_eq 361 p).symm
    _ = rowForward 361 p := by fin_cases p <;> decide +kernel

private theorem transition_check_361 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 361) (generatorPermutation s p) =
      generatorPermutation s (rowForward 361 p) := by
  decide +kernel

private theorem code_encoding_361 :
    code 361 = ∑ p : Fin 12, (rowForward 361 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_361 : code 361 < code 362 := by
  decide +kernel

private theorem row_image_362 (p : Fin 12) :
    (rows 362).val p = rowForward 362 p := by
  calc
    (rows 362).val p = rowPoint 362 p := (rowPoint_eq 362 p).symm
    _ = rowForward 362 p := by fin_cases p <;> decide +kernel

private theorem transition_check_362 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 362) (generatorPermutation s p) =
      generatorPermutation s (rowForward 362 p) := by
  decide +kernel

private theorem code_encoding_362 :
    code 362 = ∑ p : Fin 12, (rowForward 362 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_362 : code 362 < code 363 := by
  decide +kernel

private theorem row_image_363 (p : Fin 12) :
    (rows 363).val p = rowForward 363 p := by
  calc
    (rows 363).val p = rowPoint 363 p := (rowPoint_eq 363 p).symm
    _ = rowForward 363 p := by fin_cases p <;> decide +kernel

private theorem transition_check_363 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 363) (generatorPermutation s p) =
      generatorPermutation s (rowForward 363 p) := by
  decide +kernel

private theorem code_encoding_363 :
    code 363 = ∑ p : Fin 12, (rowForward 363 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_363 : code 363 < code 364 := by
  decide +kernel

private theorem row_image_364 (p : Fin 12) :
    (rows 364).val p = rowForward 364 p := by
  calc
    (rows 364).val p = rowPoint 364 p := (rowPoint_eq 364 p).symm
    _ = rowForward 364 p := by fin_cases p <;> decide +kernel

private theorem transition_check_364 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 364) (generatorPermutation s p) =
      generatorPermutation s (rowForward 364 p) := by
  decide +kernel

private theorem code_encoding_364 :
    code 364 = ∑ p : Fin 12, (rowForward 364 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_364 : code 364 < code 365 := by
  decide +kernel

private theorem row_image_365 (p : Fin 12) :
    (rows 365).val p = rowForward 365 p := by
  calc
    (rows 365).val p = rowPoint 365 p := (rowPoint_eq 365 p).symm
    _ = rowForward 365 p := by fin_cases p <;> decide +kernel

private theorem transition_check_365 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 365) (generatorPermutation s p) =
      generatorPermutation s (rowForward 365 p) := by
  decide +kernel

private theorem code_encoding_365 :
    code 365 = ∑ p : Fin 12, (rowForward 365 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_365 : code 365 < code 366 := by
  decide +kernel

private theorem row_image_366 (p : Fin 12) :
    (rows 366).val p = rowForward 366 p := by
  calc
    (rows 366).val p = rowPoint 366 p := (rowPoint_eq 366 p).symm
    _ = rowForward 366 p := by fin_cases p <;> decide +kernel

private theorem transition_check_366 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 366) (generatorPermutation s p) =
      generatorPermutation s (rowForward 366 p) := by
  decide +kernel

private theorem code_encoding_366 :
    code 366 = ∑ p : Fin 12, (rowForward 366 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_366 : code 366 < code 367 := by
  decide +kernel

private theorem row_image_367 (p : Fin 12) :
    (rows 367).val p = rowForward 367 p := by
  calc
    (rows 367).val p = rowPoint 367 p := (rowPoint_eq 367 p).symm
    _ = rowForward 367 p := by fin_cases p <;> decide +kernel

private theorem transition_check_367 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 367) (generatorPermutation s p) =
      generatorPermutation s (rowForward 367 p) := by
  decide +kernel

private theorem code_encoding_367 :
    code 367 = ∑ p : Fin 12, (rowForward 367 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_367 : code 367 < code 368 := by
  decide +kernel

private theorem row_image_368 (p : Fin 12) :
    (rows 368).val p = rowForward 368 p := by
  calc
    (rows 368).val p = rowPoint 368 p := (rowPoint_eq 368 p).symm
    _ = rowForward 368 p := by fin_cases p <;> decide +kernel

private theorem transition_check_368 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 368) (generatorPermutation s p) =
      generatorPermutation s (rowForward 368 p) := by
  decide +kernel

private theorem code_encoding_368 :
    code 368 = ∑ p : Fin 12, (rowForward 368 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_368 : code 368 < code 369 := by
  decide +kernel

private theorem row_image_369 (p : Fin 12) :
    (rows 369).val p = rowForward 369 p := by
  calc
    (rows 369).val p = rowPoint 369 p := (rowPoint_eq 369 p).symm
    _ = rowForward 369 p := by fin_cases p <;> decide +kernel

private theorem transition_check_369 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 369) (generatorPermutation s p) =
      generatorPermutation s (rowForward 369 p) := by
  decide +kernel

private theorem code_encoding_369 :
    code 369 = ∑ p : Fin 12, (rowForward 369 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_369 : code 369 < code 370 := by
  decide +kernel

private theorem row_image_370 (p : Fin 12) :
    (rows 370).val p = rowForward 370 p := by
  calc
    (rows 370).val p = rowPoint 370 p := (rowPoint_eq 370 p).symm
    _ = rowForward 370 p := by fin_cases p <;> decide +kernel

private theorem transition_check_370 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 370) (generatorPermutation s p) =
      generatorPermutation s (rowForward 370 p) := by
  decide +kernel

private theorem code_encoding_370 :
    code 370 = ∑ p : Fin 12, (rowForward 370 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_370 : code 370 < code 371 := by
  decide +kernel

private theorem row_image_371 (p : Fin 12) :
    (rows 371).val p = rowForward 371 p := by
  calc
    (rows 371).val p = rowPoint 371 p := (rowPoint_eq 371 p).symm
    _ = rowForward 371 p := by fin_cases p <;> decide +kernel

private theorem transition_check_371 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 371) (generatorPermutation s p) =
      generatorPermutation s (rowForward 371 p) := by
  decide +kernel

private theorem code_encoding_371 :
    code 371 = ∑ p : Fin 12, (rowForward 371 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_371 : code 371 < code 372 := by
  decide +kernel

private theorem row_image_372 (p : Fin 12) :
    (rows 372).val p = rowForward 372 p := by
  calc
    (rows 372).val p = rowPoint 372 p := (rowPoint_eq 372 p).symm
    _ = rowForward 372 p := by fin_cases p <;> decide +kernel

private theorem transition_check_372 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 372) (generatorPermutation s p) =
      generatorPermutation s (rowForward 372 p) := by
  decide +kernel

private theorem code_encoding_372 :
    code 372 = ∑ p : Fin 12, (rowForward 372 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_372 : code 372 < code 373 := by
  decide +kernel

private theorem row_image_373 (p : Fin 12) :
    (rows 373).val p = rowForward 373 p := by
  calc
    (rows 373).val p = rowPoint 373 p := (rowPoint_eq 373 p).symm
    _ = rowForward 373 p := by fin_cases p <;> decide +kernel

private theorem transition_check_373 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 373) (generatorPermutation s p) =
      generatorPermutation s (rowForward 373 p) := by
  decide +kernel

private theorem code_encoding_373 :
    code 373 = ∑ p : Fin 12, (rowForward 373 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_373 : code 373 < code 374 := by
  decide +kernel

private theorem row_image_374 (p : Fin 12) :
    (rows 374).val p = rowForward 374 p := by
  calc
    (rows 374).val p = rowPoint 374 p := (rowPoint_eq 374 p).symm
    _ = rowForward 374 p := by fin_cases p <;> decide +kernel

private theorem transition_check_374 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 374) (generatorPermutation s p) =
      generatorPermutation s (rowForward 374 p) := by
  decide +kernel

private theorem code_encoding_374 :
    code 374 = ∑ p : Fin 12, (rowForward 374 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_374 : code 374 < code 375 := by
  decide +kernel

private theorem row_image_375 (p : Fin 12) :
    (rows 375).val p = rowForward 375 p := by
  calc
    (rows 375).val p = rowPoint 375 p := (rowPoint_eq 375 p).symm
    _ = rowForward 375 p := by fin_cases p <;> decide +kernel

private theorem transition_check_375 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 375) (generatorPermutation s p) =
      generatorPermutation s (rowForward 375 p) := by
  decide +kernel

private theorem code_encoding_375 :
    code 375 = ∑ p : Fin 12, (rowForward 375 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_375 : code 375 < code 376 := by
  decide +kernel

private theorem row_image_376 (p : Fin 12) :
    (rows 376).val p = rowForward 376 p := by
  calc
    (rows 376).val p = rowPoint 376 p := (rowPoint_eq 376 p).symm
    _ = rowForward 376 p := by fin_cases p <;> decide +kernel

private theorem transition_check_376 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 376) (generatorPermutation s p) =
      generatorPermutation s (rowForward 376 p) := by
  decide +kernel

private theorem code_encoding_376 :
    code 376 = ∑ p : Fin 12, (rowForward 376 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_376 : code 376 < code 377 := by
  decide +kernel

private theorem row_image_377 (p : Fin 12) :
    (rows 377).val p = rowForward 377 p := by
  calc
    (rows 377).val p = rowPoint 377 p := (rowPoint_eq 377 p).symm
    _ = rowForward 377 p := by fin_cases p <;> decide +kernel

private theorem transition_check_377 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 377) (generatorPermutation s p) =
      generatorPermutation s (rowForward 377 p) := by
  decide +kernel

private theorem code_encoding_377 :
    code 377 = ∑ p : Fin 12, (rowForward 377 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_377 : code 377 < code 378 := by
  decide +kernel

private theorem row_image_378 (p : Fin 12) :
    (rows 378).val p = rowForward 378 p := by
  calc
    (rows 378).val p = rowPoint 378 p := (rowPoint_eq 378 p).symm
    _ = rowForward 378 p := by fin_cases p <;> decide +kernel

private theorem transition_check_378 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 378) (generatorPermutation s p) =
      generatorPermutation s (rowForward 378 p) := by
  decide +kernel

private theorem code_encoding_378 :
    code 378 = ∑ p : Fin 12, (rowForward 378 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_378 : code 378 < code 379 := by
  decide +kernel

private theorem row_image_379 (p : Fin 12) :
    (rows 379).val p = rowForward 379 p := by
  calc
    (rows 379).val p = rowPoint 379 p := (rowPoint_eq 379 p).symm
    _ = rowForward 379 p := by fin_cases p <;> decide +kernel

private theorem transition_check_379 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 379) (generatorPermutation s p) =
      generatorPermutation s (rowForward 379 p) := by
  decide +kernel

private theorem code_encoding_379 :
    code 379 = ∑ p : Fin 12, (rowForward 379 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_379 : code 379 < code 380 := by
  decide +kernel

private theorem row_image_380 (p : Fin 12) :
    (rows 380).val p = rowForward 380 p := by
  calc
    (rows 380).val p = rowPoint 380 p := (rowPoint_eq 380 p).symm
    _ = rowForward 380 p := by fin_cases p <;> decide +kernel

private theorem transition_check_380 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 380) (generatorPermutation s p) =
      generatorPermutation s (rowForward 380 p) := by
  decide +kernel

private theorem code_encoding_380 :
    code 380 = ∑ p : Fin 12, (rowForward 380 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_380 : code 380 < code 381 := by
  decide +kernel

private theorem row_image_381 (p : Fin 12) :
    (rows 381).val p = rowForward 381 p := by
  calc
    (rows 381).val p = rowPoint 381 p := (rowPoint_eq 381 p).symm
    _ = rowForward 381 p := by fin_cases p <;> decide +kernel

private theorem transition_check_381 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 381) (generatorPermutation s p) =
      generatorPermutation s (rowForward 381 p) := by
  decide +kernel

private theorem code_encoding_381 :
    code 381 = ∑ p : Fin 12, (rowForward 381 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_381 : code 381 < code 382 := by
  decide +kernel

private theorem row_image_382 (p : Fin 12) :
    (rows 382).val p = rowForward 382 p := by
  calc
    (rows 382).val p = rowPoint 382 p := (rowPoint_eq 382 p).symm
    _ = rowForward 382 p := by fin_cases p <;> decide +kernel

private theorem transition_check_382 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 382) (generatorPermutation s p) =
      generatorPermutation s (rowForward 382 p) := by
  decide +kernel

private theorem code_encoding_382 :
    code 382 = ∑ p : Fin 12, (rowForward 382 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_382 : code 382 < code 383 := by
  decide +kernel

private theorem row_image_383 (p : Fin 12) :
    (rows 383).val p = rowForward 383 p := by
  calc
    (rows 383).val p = rowPoint 383 p := (rowPoint_eq 383 p).symm
    _ = rowForward 383 p := by fin_cases p <;> decide +kernel

private theorem transition_check_383 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 383) (generatorPermutation s p) =
      generatorPermutation s (rowForward 383 p) := by
  decide +kernel

private theorem code_encoding_383 :
    code 383 = ∑ p : Fin 12, (rowForward 383 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_383 : code 383 < code 384 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (352 : Fin 495) from rfl))
      (row_image_352 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (353 : Fin 495) from rfl))
      (row_image_353 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (354 : Fin 495) from rfl))
      (row_image_354 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (355 : Fin 495) from rfl))
      (row_image_355 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (356 : Fin 495) from rfl))
      (row_image_356 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (357 : Fin 495) from rfl))
      (row_image_357 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (358 : Fin 495) from rfl))
      (row_image_358 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (359 : Fin 495) from rfl))
      (row_image_359 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (360 : Fin 495) from rfl))
      (row_image_360 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (361 : Fin 495) from rfl))
      (row_image_361 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (362 : Fin 495) from rfl))
      (row_image_362 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (363 : Fin 495) from rfl))
      (row_image_363 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (364 : Fin 495) from rfl))
      (row_image_364 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (365 : Fin 495) from rfl))
      (row_image_365 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (366 : Fin 495) from rfl))
      (row_image_366 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (367 : Fin 495) from rfl))
      (row_image_367 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (368 : Fin 495) from rfl))
      (row_image_368 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (369 : Fin 495) from rfl))
      (row_image_369 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (370 : Fin 495) from rfl))
      (row_image_370 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (371 : Fin 495) from rfl))
      (row_image_371 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (372 : Fin 495) from rfl))
      (row_image_372 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (373 : Fin 495) from rfl))
      (row_image_373 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (374 : Fin 495) from rfl))
      (row_image_374 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (375 : Fin 495) from rfl))
      (row_image_375 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (376 : Fin 495) from rfl))
      (row_image_376 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (377 : Fin 495) from rfl))
      (row_image_377 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (378 : Fin 495) from rfl))
      (row_image_378 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (379 : Fin 495) from rfl))
      (row_image_379 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (380 : Fin 495) from rfl))
      (row_image_380 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (381 : Fin 495) from rfl))
      (row_image_381 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (382 : Fin 495) from rfl))
      (row_image_382 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (383 : Fin 495) from rfl))
      (row_image_383 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (352 : Fin 495) from rfl))
      (transition_check_352 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (353 : Fin 495) from rfl))
      (transition_check_353 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (354 : Fin 495) from rfl))
      (transition_check_354 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (355 : Fin 495) from rfl))
      (transition_check_355 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (356 : Fin 495) from rfl))
      (transition_check_356 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (357 : Fin 495) from rfl))
      (transition_check_357 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (358 : Fin 495) from rfl))
      (transition_check_358 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (359 : Fin 495) from rfl))
      (transition_check_359 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (360 : Fin 495) from rfl))
      (transition_check_360 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (361 : Fin 495) from rfl))
      (transition_check_361 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (362 : Fin 495) from rfl))
      (transition_check_362 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (363 : Fin 495) from rfl))
      (transition_check_363 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (364 : Fin 495) from rfl))
      (transition_check_364 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (365 : Fin 495) from rfl))
      (transition_check_365 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (366 : Fin 495) from rfl))
      (transition_check_366 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (367 : Fin 495) from rfl))
      (transition_check_367 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (368 : Fin 495) from rfl))
      (transition_check_368 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (369 : Fin 495) from rfl))
      (transition_check_369 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (370 : Fin 495) from rfl))
      (transition_check_370 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (371 : Fin 495) from rfl))
      (transition_check_371 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (372 : Fin 495) from rfl))
      (transition_check_372 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (373 : Fin 495) from rfl))
      (transition_check_373 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (374 : Fin 495) from rfl))
      (transition_check_374 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (375 : Fin 495) from rfl))
      (transition_check_375 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (376 : Fin 495) from rfl))
      (transition_check_376 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (377 : Fin 495) from rfl))
      (transition_check_377 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (378 : Fin 495) from rfl))
      (transition_check_378 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (379 : Fin 495) from rfl))
      (transition_check_379 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (380 : Fin 495) from rfl))
      (transition_check_380 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (381 : Fin 495) from rfl))
      (transition_check_381 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (382 : Fin 495) from rfl))
      (transition_check_382 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (383 : Fin 495) from rfl))
      (transition_check_383 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (352 : Fin 495) from rfl))
      code_encoding_352
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (353 : Fin 495) from rfl))
      code_encoding_353
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (354 : Fin 495) from rfl))
      code_encoding_354
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (355 : Fin 495) from rfl))
      code_encoding_355
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (356 : Fin 495) from rfl))
      code_encoding_356
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (357 : Fin 495) from rfl))
      code_encoding_357
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (358 : Fin 495) from rfl))
      code_encoding_358
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (359 : Fin 495) from rfl))
      code_encoding_359
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (360 : Fin 495) from rfl))
      code_encoding_360
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (361 : Fin 495) from rfl))
      code_encoding_361
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (362 : Fin 495) from rfl))
      code_encoding_362
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (363 : Fin 495) from rfl))
      code_encoding_363
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (364 : Fin 495) from rfl))
      code_encoding_364
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (365 : Fin 495) from rfl))
      code_encoding_365
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (366 : Fin 495) from rfl))
      code_encoding_366
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (367 : Fin 495) from rfl))
      code_encoding_367
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (368 : Fin 495) from rfl))
      code_encoding_368
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (369 : Fin 495) from rfl))
      code_encoding_369
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (370 : Fin 495) from rfl))
      code_encoding_370
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (371 : Fin 495) from rfl))
      code_encoding_371
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (372 : Fin 495) from rfl))
      code_encoding_372
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (373 : Fin 495) from rfl))
      code_encoding_373
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (374 : Fin 495) from rfl))
      code_encoding_374
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (375 : Fin 495) from rfl))
      code_encoding_375
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (376 : Fin 495) from rfl))
      code_encoding_376
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (377 : Fin 495) from rfl))
      code_encoding_377
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (378 : Fin 495) from rfl))
      code_encoding_378
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (379 : Fin 495) from rfl))
      code_encoding_379
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (380 : Fin 495) from rfl))
      code_encoding_380
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (381 : Fin 495) from rfl))
      code_encoding_381
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (382 : Fin 495) from rfl))
      code_encoding_382
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (383 : Fin 495) from rfl))
      code_encoding_383

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (352 : Fin 495) from rfl))
    intro h
    exact code_adjacent_352
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (353 : Fin 495) from rfl))
    intro h
    exact code_adjacent_353
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (354 : Fin 495) from rfl))
    intro h
    exact code_adjacent_354
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (355 : Fin 495) from rfl))
    intro h
    exact code_adjacent_355
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (356 : Fin 495) from rfl))
    intro h
    exact code_adjacent_356
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (357 : Fin 495) from rfl))
    intro h
    exact code_adjacent_357
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (358 : Fin 495) from rfl))
    intro h
    exact code_adjacent_358
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (359 : Fin 495) from rfl))
    intro h
    exact code_adjacent_359
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (360 : Fin 495) from rfl))
    intro h
    exact code_adjacent_360
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (361 : Fin 495) from rfl))
    intro h
    exact code_adjacent_361
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (362 : Fin 495) from rfl))
    intro h
    exact code_adjacent_362
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (363 : Fin 495) from rfl))
    intro h
    exact code_adjacent_363
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (364 : Fin 495) from rfl))
    intro h
    exact code_adjacent_364
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (365 : Fin 495) from rfl))
    intro h
    exact code_adjacent_365
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (366 : Fin 495) from rfl))
    intro h
    exact code_adjacent_366
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (367 : Fin 495) from rfl))
    intro h
    exact code_adjacent_367
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (368 : Fin 495) from rfl))
    intro h
    exact code_adjacent_368
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (369 : Fin 495) from rfl))
    intro h
    exact code_adjacent_369
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (370 : Fin 495) from rfl))
    intro h
    exact code_adjacent_370
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (371 : Fin 495) from rfl))
    intro h
    exact code_adjacent_371
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (372 : Fin 495) from rfl))
    intro h
    exact code_adjacent_372
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (373 : Fin 495) from rfl))
    intro h
    exact code_adjacent_373
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (374 : Fin 495) from rfl))
    intro h
    exact code_adjacent_374
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (375 : Fin 495) from rfl))
    intro h
    exact code_adjacent_375
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (376 : Fin 495) from rfl))
    intro h
    exact code_adjacent_376
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (377 : Fin 495) from rfl))
    intro h
    exact code_adjacent_377
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (378 : Fin 495) from rfl))
    intro h
    exact code_adjacent_378
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (379 : Fin 495) from rfl))
    intro h
    exact code_adjacent_379
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (380 : Fin 495) from rfl))
    intro h
    exact code_adjacent_380
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (381 : Fin 495) from rfl))
    intro h
    exact code_adjacent_381
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (382 : Fin 495) from rfl))
    intro h
    exact code_adjacent_382
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (383 : Fin 495) from rfl))
    intro h
    exact code_adjacent_383

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock11

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows384..415.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock12
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨384+i.val,by omega⟩

private theorem row_image_384 (p : Fin 12) :
    (rows 384).val p = rowForward 384 p := by
  calc
    (rows 384).val p = rowPoint 384 p := (rowPoint_eq 384 p).symm
    _ = rowForward 384 p := by fin_cases p <;> decide +kernel

private theorem transition_check_384 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 384) (generatorPermutation s p) =
      generatorPermutation s (rowForward 384 p) := by
  decide +kernel

private theorem code_encoding_384 :
    code 384 = ∑ p : Fin 12, (rowForward 384 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_384 : code 384 < code 385 := by
  decide +kernel

private theorem row_image_385 (p : Fin 12) :
    (rows 385).val p = rowForward 385 p := by
  calc
    (rows 385).val p = rowPoint 385 p := (rowPoint_eq 385 p).symm
    _ = rowForward 385 p := by fin_cases p <;> decide +kernel

private theorem transition_check_385 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 385) (generatorPermutation s p) =
      generatorPermutation s (rowForward 385 p) := by
  decide +kernel

private theorem code_encoding_385 :
    code 385 = ∑ p : Fin 12, (rowForward 385 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_385 : code 385 < code 386 := by
  decide +kernel

private theorem row_image_386 (p : Fin 12) :
    (rows 386).val p = rowForward 386 p := by
  calc
    (rows 386).val p = rowPoint 386 p := (rowPoint_eq 386 p).symm
    _ = rowForward 386 p := by fin_cases p <;> decide +kernel

private theorem transition_check_386 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 386) (generatorPermutation s p) =
      generatorPermutation s (rowForward 386 p) := by
  decide +kernel

private theorem code_encoding_386 :
    code 386 = ∑ p : Fin 12, (rowForward 386 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_386 : code 386 < code 387 := by
  decide +kernel

private theorem row_image_387 (p : Fin 12) :
    (rows 387).val p = rowForward 387 p := by
  calc
    (rows 387).val p = rowPoint 387 p := (rowPoint_eq 387 p).symm
    _ = rowForward 387 p := by fin_cases p <;> decide +kernel

private theorem transition_check_387 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 387) (generatorPermutation s p) =
      generatorPermutation s (rowForward 387 p) := by
  decide +kernel

private theorem code_encoding_387 :
    code 387 = ∑ p : Fin 12, (rowForward 387 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_387 : code 387 < code 388 := by
  decide +kernel

private theorem row_image_388 (p : Fin 12) :
    (rows 388).val p = rowForward 388 p := by
  calc
    (rows 388).val p = rowPoint 388 p := (rowPoint_eq 388 p).symm
    _ = rowForward 388 p := by fin_cases p <;> decide +kernel

private theorem transition_check_388 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 388) (generatorPermutation s p) =
      generatorPermutation s (rowForward 388 p) := by
  decide +kernel

private theorem code_encoding_388 :
    code 388 = ∑ p : Fin 12, (rowForward 388 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_388 : code 388 < code 389 := by
  decide +kernel

private theorem row_image_389 (p : Fin 12) :
    (rows 389).val p = rowForward 389 p := by
  calc
    (rows 389).val p = rowPoint 389 p := (rowPoint_eq 389 p).symm
    _ = rowForward 389 p := by fin_cases p <;> decide +kernel

private theorem transition_check_389 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 389) (generatorPermutation s p) =
      generatorPermutation s (rowForward 389 p) := by
  decide +kernel

private theorem code_encoding_389 :
    code 389 = ∑ p : Fin 12, (rowForward 389 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_389 : code 389 < code 390 := by
  decide +kernel

private theorem row_image_390 (p : Fin 12) :
    (rows 390).val p = rowForward 390 p := by
  calc
    (rows 390).val p = rowPoint 390 p := (rowPoint_eq 390 p).symm
    _ = rowForward 390 p := by fin_cases p <;> decide +kernel

private theorem transition_check_390 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 390) (generatorPermutation s p) =
      generatorPermutation s (rowForward 390 p) := by
  decide +kernel

private theorem code_encoding_390 :
    code 390 = ∑ p : Fin 12, (rowForward 390 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_390 : code 390 < code 391 := by
  decide +kernel

private theorem row_image_391 (p : Fin 12) :
    (rows 391).val p = rowForward 391 p := by
  calc
    (rows 391).val p = rowPoint 391 p := (rowPoint_eq 391 p).symm
    _ = rowForward 391 p := by fin_cases p <;> decide +kernel

private theorem transition_check_391 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 391) (generatorPermutation s p) =
      generatorPermutation s (rowForward 391 p) := by
  decide +kernel

private theorem code_encoding_391 :
    code 391 = ∑ p : Fin 12, (rowForward 391 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_391 : code 391 < code 392 := by
  decide +kernel

private theorem row_image_392 (p : Fin 12) :
    (rows 392).val p = rowForward 392 p := by
  calc
    (rows 392).val p = rowPoint 392 p := (rowPoint_eq 392 p).symm
    _ = rowForward 392 p := by fin_cases p <;> decide +kernel

private theorem transition_check_392 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 392) (generatorPermutation s p) =
      generatorPermutation s (rowForward 392 p) := by
  decide +kernel

private theorem code_encoding_392 :
    code 392 = ∑ p : Fin 12, (rowForward 392 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_392 : code 392 < code 393 := by
  decide +kernel

private theorem row_image_393 (p : Fin 12) :
    (rows 393).val p = rowForward 393 p := by
  calc
    (rows 393).val p = rowPoint 393 p := (rowPoint_eq 393 p).symm
    _ = rowForward 393 p := by fin_cases p <;> decide +kernel

private theorem transition_check_393 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 393) (generatorPermutation s p) =
      generatorPermutation s (rowForward 393 p) := by
  decide +kernel

private theorem code_encoding_393 :
    code 393 = ∑ p : Fin 12, (rowForward 393 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_393 : code 393 < code 394 := by
  decide +kernel

private theorem row_image_394 (p : Fin 12) :
    (rows 394).val p = rowForward 394 p := by
  calc
    (rows 394).val p = rowPoint 394 p := (rowPoint_eq 394 p).symm
    _ = rowForward 394 p := by fin_cases p <;> decide +kernel

private theorem transition_check_394 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 394) (generatorPermutation s p) =
      generatorPermutation s (rowForward 394 p) := by
  decide +kernel

private theorem code_encoding_394 :
    code 394 = ∑ p : Fin 12, (rowForward 394 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_394 : code 394 < code 395 := by
  decide +kernel

private theorem row_image_395 (p : Fin 12) :
    (rows 395).val p = rowForward 395 p := by
  calc
    (rows 395).val p = rowPoint 395 p := (rowPoint_eq 395 p).symm
    _ = rowForward 395 p := by fin_cases p <;> decide +kernel

private theorem transition_check_395 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 395) (generatorPermutation s p) =
      generatorPermutation s (rowForward 395 p) := by
  decide +kernel

private theorem code_encoding_395 :
    code 395 = ∑ p : Fin 12, (rowForward 395 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_395 : code 395 < code 396 := by
  decide +kernel

private theorem row_image_396 (p : Fin 12) :
    (rows 396).val p = rowForward 396 p := by
  calc
    (rows 396).val p = rowPoint 396 p := (rowPoint_eq 396 p).symm
    _ = rowForward 396 p := by fin_cases p <;> decide +kernel

private theorem transition_check_396 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 396) (generatorPermutation s p) =
      generatorPermutation s (rowForward 396 p) := by
  decide +kernel

private theorem code_encoding_396 :
    code 396 = ∑ p : Fin 12, (rowForward 396 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_396 : code 396 < code 397 := by
  decide +kernel

private theorem row_image_397 (p : Fin 12) :
    (rows 397).val p = rowForward 397 p := by
  calc
    (rows 397).val p = rowPoint 397 p := (rowPoint_eq 397 p).symm
    _ = rowForward 397 p := by fin_cases p <;> decide +kernel

private theorem transition_check_397 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 397) (generatorPermutation s p) =
      generatorPermutation s (rowForward 397 p) := by
  decide +kernel

private theorem code_encoding_397 :
    code 397 = ∑ p : Fin 12, (rowForward 397 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_397 : code 397 < code 398 := by
  decide +kernel

private theorem row_image_398 (p : Fin 12) :
    (rows 398).val p = rowForward 398 p := by
  calc
    (rows 398).val p = rowPoint 398 p := (rowPoint_eq 398 p).symm
    _ = rowForward 398 p := by fin_cases p <;> decide +kernel

private theorem transition_check_398 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 398) (generatorPermutation s p) =
      generatorPermutation s (rowForward 398 p) := by
  decide +kernel

private theorem code_encoding_398 :
    code 398 = ∑ p : Fin 12, (rowForward 398 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_398 : code 398 < code 399 := by
  decide +kernel

private theorem row_image_399 (p : Fin 12) :
    (rows 399).val p = rowForward 399 p := by
  calc
    (rows 399).val p = rowPoint 399 p := (rowPoint_eq 399 p).symm
    _ = rowForward 399 p := by fin_cases p <;> decide +kernel

private theorem transition_check_399 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 399) (generatorPermutation s p) =
      generatorPermutation s (rowForward 399 p) := by
  decide +kernel

private theorem code_encoding_399 :
    code 399 = ∑ p : Fin 12, (rowForward 399 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_399 : code 399 < code 400 := by
  decide +kernel

private theorem row_image_400 (p : Fin 12) :
    (rows 400).val p = rowForward 400 p := by
  calc
    (rows 400).val p = rowPoint 400 p := (rowPoint_eq 400 p).symm
    _ = rowForward 400 p := by fin_cases p <;> decide +kernel

private theorem transition_check_400 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 400) (generatorPermutation s p) =
      generatorPermutation s (rowForward 400 p) := by
  decide +kernel

private theorem code_encoding_400 :
    code 400 = ∑ p : Fin 12, (rowForward 400 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_400 : code 400 < code 401 := by
  decide +kernel

private theorem row_image_401 (p : Fin 12) :
    (rows 401).val p = rowForward 401 p := by
  calc
    (rows 401).val p = rowPoint 401 p := (rowPoint_eq 401 p).symm
    _ = rowForward 401 p := by fin_cases p <;> decide +kernel

private theorem transition_check_401 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 401) (generatorPermutation s p) =
      generatorPermutation s (rowForward 401 p) := by
  decide +kernel

private theorem code_encoding_401 :
    code 401 = ∑ p : Fin 12, (rowForward 401 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_401 : code 401 < code 402 := by
  decide +kernel

private theorem row_image_402 (p : Fin 12) :
    (rows 402).val p = rowForward 402 p := by
  calc
    (rows 402).val p = rowPoint 402 p := (rowPoint_eq 402 p).symm
    _ = rowForward 402 p := by fin_cases p <;> decide +kernel

private theorem transition_check_402 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 402) (generatorPermutation s p) =
      generatorPermutation s (rowForward 402 p) := by
  decide +kernel

private theorem code_encoding_402 :
    code 402 = ∑ p : Fin 12, (rowForward 402 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_402 : code 402 < code 403 := by
  decide +kernel

private theorem row_image_403 (p : Fin 12) :
    (rows 403).val p = rowForward 403 p := by
  calc
    (rows 403).val p = rowPoint 403 p := (rowPoint_eq 403 p).symm
    _ = rowForward 403 p := by fin_cases p <;> decide +kernel

private theorem transition_check_403 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 403) (generatorPermutation s p) =
      generatorPermutation s (rowForward 403 p) := by
  decide +kernel

private theorem code_encoding_403 :
    code 403 = ∑ p : Fin 12, (rowForward 403 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_403 : code 403 < code 404 := by
  decide +kernel

private theorem row_image_404 (p : Fin 12) :
    (rows 404).val p = rowForward 404 p := by
  calc
    (rows 404).val p = rowPoint 404 p := (rowPoint_eq 404 p).symm
    _ = rowForward 404 p := by fin_cases p <;> decide +kernel

private theorem transition_check_404 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 404) (generatorPermutation s p) =
      generatorPermutation s (rowForward 404 p) := by
  decide +kernel

private theorem code_encoding_404 :
    code 404 = ∑ p : Fin 12, (rowForward 404 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_404 : code 404 < code 405 := by
  decide +kernel

private theorem row_image_405 (p : Fin 12) :
    (rows 405).val p = rowForward 405 p := by
  calc
    (rows 405).val p = rowPoint 405 p := (rowPoint_eq 405 p).symm
    _ = rowForward 405 p := by fin_cases p <;> decide +kernel

private theorem transition_check_405 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 405) (generatorPermutation s p) =
      generatorPermutation s (rowForward 405 p) := by
  decide +kernel

private theorem code_encoding_405 :
    code 405 = ∑ p : Fin 12, (rowForward 405 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_405 : code 405 < code 406 := by
  decide +kernel

private theorem row_image_406 (p : Fin 12) :
    (rows 406).val p = rowForward 406 p := by
  calc
    (rows 406).val p = rowPoint 406 p := (rowPoint_eq 406 p).symm
    _ = rowForward 406 p := by fin_cases p <;> decide +kernel

private theorem transition_check_406 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 406) (generatorPermutation s p) =
      generatorPermutation s (rowForward 406 p) := by
  decide +kernel

private theorem code_encoding_406 :
    code 406 = ∑ p : Fin 12, (rowForward 406 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_406 : code 406 < code 407 := by
  decide +kernel

private theorem row_image_407 (p : Fin 12) :
    (rows 407).val p = rowForward 407 p := by
  calc
    (rows 407).val p = rowPoint 407 p := (rowPoint_eq 407 p).symm
    _ = rowForward 407 p := by fin_cases p <;> decide +kernel

private theorem transition_check_407 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 407) (generatorPermutation s p) =
      generatorPermutation s (rowForward 407 p) := by
  decide +kernel

private theorem code_encoding_407 :
    code 407 = ∑ p : Fin 12, (rowForward 407 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_407 : code 407 < code 408 := by
  decide +kernel

private theorem row_image_408 (p : Fin 12) :
    (rows 408).val p = rowForward 408 p := by
  calc
    (rows 408).val p = rowPoint 408 p := (rowPoint_eq 408 p).symm
    _ = rowForward 408 p := by fin_cases p <;> decide +kernel

private theorem transition_check_408 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 408) (generatorPermutation s p) =
      generatorPermutation s (rowForward 408 p) := by
  decide +kernel

private theorem code_encoding_408 :
    code 408 = ∑ p : Fin 12, (rowForward 408 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_408 : code 408 < code 409 := by
  decide +kernel

private theorem row_image_409 (p : Fin 12) :
    (rows 409).val p = rowForward 409 p := by
  calc
    (rows 409).val p = rowPoint 409 p := (rowPoint_eq 409 p).symm
    _ = rowForward 409 p := by fin_cases p <;> decide +kernel

private theorem transition_check_409 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 409) (generatorPermutation s p) =
      generatorPermutation s (rowForward 409 p) := by
  decide +kernel

private theorem code_encoding_409 :
    code 409 = ∑ p : Fin 12, (rowForward 409 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_409 : code 409 < code 410 := by
  decide +kernel

private theorem row_image_410 (p : Fin 12) :
    (rows 410).val p = rowForward 410 p := by
  calc
    (rows 410).val p = rowPoint 410 p := (rowPoint_eq 410 p).symm
    _ = rowForward 410 p := by fin_cases p <;> decide +kernel

private theorem transition_check_410 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 410) (generatorPermutation s p) =
      generatorPermutation s (rowForward 410 p) := by
  decide +kernel

private theorem code_encoding_410 :
    code 410 = ∑ p : Fin 12, (rowForward 410 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_410 : code 410 < code 411 := by
  decide +kernel

private theorem row_image_411 (p : Fin 12) :
    (rows 411).val p = rowForward 411 p := by
  calc
    (rows 411).val p = rowPoint 411 p := (rowPoint_eq 411 p).symm
    _ = rowForward 411 p := by fin_cases p <;> decide +kernel

private theorem transition_check_411 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 411) (generatorPermutation s p) =
      generatorPermutation s (rowForward 411 p) := by
  decide +kernel

private theorem code_encoding_411 :
    code 411 = ∑ p : Fin 12, (rowForward 411 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_411 : code 411 < code 412 := by
  decide +kernel

private theorem row_image_412 (p : Fin 12) :
    (rows 412).val p = rowForward 412 p := by
  calc
    (rows 412).val p = rowPoint 412 p := (rowPoint_eq 412 p).symm
    _ = rowForward 412 p := by fin_cases p <;> decide +kernel

private theorem transition_check_412 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 412) (generatorPermutation s p) =
      generatorPermutation s (rowForward 412 p) := by
  decide +kernel

private theorem code_encoding_412 :
    code 412 = ∑ p : Fin 12, (rowForward 412 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_412 : code 412 < code 413 := by
  decide +kernel

private theorem row_image_413 (p : Fin 12) :
    (rows 413).val p = rowForward 413 p := by
  calc
    (rows 413).val p = rowPoint 413 p := (rowPoint_eq 413 p).symm
    _ = rowForward 413 p := by fin_cases p <;> decide +kernel

private theorem transition_check_413 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 413) (generatorPermutation s p) =
      generatorPermutation s (rowForward 413 p) := by
  decide +kernel

private theorem code_encoding_413 :
    code 413 = ∑ p : Fin 12, (rowForward 413 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_413 : code 413 < code 414 := by
  decide +kernel

private theorem row_image_414 (p : Fin 12) :
    (rows 414).val p = rowForward 414 p := by
  calc
    (rows 414).val p = rowPoint 414 p := (rowPoint_eq 414 p).symm
    _ = rowForward 414 p := by fin_cases p <;> decide +kernel

private theorem transition_check_414 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 414) (generatorPermutation s p) =
      generatorPermutation s (rowForward 414 p) := by
  decide +kernel

private theorem code_encoding_414 :
    code 414 = ∑ p : Fin 12, (rowForward 414 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_414 : code 414 < code 415 := by
  decide +kernel

private theorem row_image_415 (p : Fin 12) :
    (rows 415).val p = rowForward 415 p := by
  calc
    (rows 415).val p = rowPoint 415 p := (rowPoint_eq 415 p).symm
    _ = rowForward 415 p := by fin_cases p <;> decide +kernel

private theorem transition_check_415 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 415) (generatorPermutation s p) =
      generatorPermutation s (rowForward 415 p) := by
  decide +kernel

private theorem code_encoding_415 :
    code 415 = ∑ p : Fin 12, (rowForward 415 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_415 : code 415 < code 416 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (384 : Fin 495) from rfl))
      (row_image_384 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (385 : Fin 495) from rfl))
      (row_image_385 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (386 : Fin 495) from rfl))
      (row_image_386 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (387 : Fin 495) from rfl))
      (row_image_387 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (388 : Fin 495) from rfl))
      (row_image_388 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (389 : Fin 495) from rfl))
      (row_image_389 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (390 : Fin 495) from rfl))
      (row_image_390 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (391 : Fin 495) from rfl))
      (row_image_391 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (392 : Fin 495) from rfl))
      (row_image_392 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (393 : Fin 495) from rfl))
      (row_image_393 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (394 : Fin 495) from rfl))
      (row_image_394 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (395 : Fin 495) from rfl))
      (row_image_395 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (396 : Fin 495) from rfl))
      (row_image_396 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (397 : Fin 495) from rfl))
      (row_image_397 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (398 : Fin 495) from rfl))
      (row_image_398 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (399 : Fin 495) from rfl))
      (row_image_399 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (400 : Fin 495) from rfl))
      (row_image_400 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (401 : Fin 495) from rfl))
      (row_image_401 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (402 : Fin 495) from rfl))
      (row_image_402 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (403 : Fin 495) from rfl))
      (row_image_403 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (404 : Fin 495) from rfl))
      (row_image_404 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (405 : Fin 495) from rfl))
      (row_image_405 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (406 : Fin 495) from rfl))
      (row_image_406 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (407 : Fin 495) from rfl))
      (row_image_407 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (408 : Fin 495) from rfl))
      (row_image_408 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (409 : Fin 495) from rfl))
      (row_image_409 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (410 : Fin 495) from rfl))
      (row_image_410 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (411 : Fin 495) from rfl))
      (row_image_411 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (412 : Fin 495) from rfl))
      (row_image_412 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (413 : Fin 495) from rfl))
      (row_image_413 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (414 : Fin 495) from rfl))
      (row_image_414 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (415 : Fin 495) from rfl))
      (row_image_415 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (384 : Fin 495) from rfl))
      (transition_check_384 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (385 : Fin 495) from rfl))
      (transition_check_385 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (386 : Fin 495) from rfl))
      (transition_check_386 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (387 : Fin 495) from rfl))
      (transition_check_387 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (388 : Fin 495) from rfl))
      (transition_check_388 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (389 : Fin 495) from rfl))
      (transition_check_389 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (390 : Fin 495) from rfl))
      (transition_check_390 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (391 : Fin 495) from rfl))
      (transition_check_391 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (392 : Fin 495) from rfl))
      (transition_check_392 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (393 : Fin 495) from rfl))
      (transition_check_393 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (394 : Fin 495) from rfl))
      (transition_check_394 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (395 : Fin 495) from rfl))
      (transition_check_395 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (396 : Fin 495) from rfl))
      (transition_check_396 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (397 : Fin 495) from rfl))
      (transition_check_397 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (398 : Fin 495) from rfl))
      (transition_check_398 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (399 : Fin 495) from rfl))
      (transition_check_399 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (400 : Fin 495) from rfl))
      (transition_check_400 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (401 : Fin 495) from rfl))
      (transition_check_401 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (402 : Fin 495) from rfl))
      (transition_check_402 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (403 : Fin 495) from rfl))
      (transition_check_403 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (404 : Fin 495) from rfl))
      (transition_check_404 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (405 : Fin 495) from rfl))
      (transition_check_405 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (406 : Fin 495) from rfl))
      (transition_check_406 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (407 : Fin 495) from rfl))
      (transition_check_407 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (408 : Fin 495) from rfl))
      (transition_check_408 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (409 : Fin 495) from rfl))
      (transition_check_409 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (410 : Fin 495) from rfl))
      (transition_check_410 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (411 : Fin 495) from rfl))
      (transition_check_411 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (412 : Fin 495) from rfl))
      (transition_check_412 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (413 : Fin 495) from rfl))
      (transition_check_413 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (414 : Fin 495) from rfl))
      (transition_check_414 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (415 : Fin 495) from rfl))
      (transition_check_415 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (384 : Fin 495) from rfl))
      code_encoding_384
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (385 : Fin 495) from rfl))
      code_encoding_385
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (386 : Fin 495) from rfl))
      code_encoding_386
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (387 : Fin 495) from rfl))
      code_encoding_387
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (388 : Fin 495) from rfl))
      code_encoding_388
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (389 : Fin 495) from rfl))
      code_encoding_389
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (390 : Fin 495) from rfl))
      code_encoding_390
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (391 : Fin 495) from rfl))
      code_encoding_391
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (392 : Fin 495) from rfl))
      code_encoding_392
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (393 : Fin 495) from rfl))
      code_encoding_393
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (394 : Fin 495) from rfl))
      code_encoding_394
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (395 : Fin 495) from rfl))
      code_encoding_395
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (396 : Fin 495) from rfl))
      code_encoding_396
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (397 : Fin 495) from rfl))
      code_encoding_397
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (398 : Fin 495) from rfl))
      code_encoding_398
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (399 : Fin 495) from rfl))
      code_encoding_399
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (400 : Fin 495) from rfl))
      code_encoding_400
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (401 : Fin 495) from rfl))
      code_encoding_401
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (402 : Fin 495) from rfl))
      code_encoding_402
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (403 : Fin 495) from rfl))
      code_encoding_403
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (404 : Fin 495) from rfl))
      code_encoding_404
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (405 : Fin 495) from rfl))
      code_encoding_405
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (406 : Fin 495) from rfl))
      code_encoding_406
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (407 : Fin 495) from rfl))
      code_encoding_407
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (408 : Fin 495) from rfl))
      code_encoding_408
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (409 : Fin 495) from rfl))
      code_encoding_409
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (410 : Fin 495) from rfl))
      code_encoding_410
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (411 : Fin 495) from rfl))
      code_encoding_411
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (412 : Fin 495) from rfl))
      code_encoding_412
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (413 : Fin 495) from rfl))
      code_encoding_413
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (414 : Fin 495) from rfl))
      code_encoding_414
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (415 : Fin 495) from rfl))
      code_encoding_415

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (384 : Fin 495) from rfl))
    intro h
    exact code_adjacent_384
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (385 : Fin 495) from rfl))
    intro h
    exact code_adjacent_385
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (386 : Fin 495) from rfl))
    intro h
    exact code_adjacent_386
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (387 : Fin 495) from rfl))
    intro h
    exact code_adjacent_387
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (388 : Fin 495) from rfl))
    intro h
    exact code_adjacent_388
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (389 : Fin 495) from rfl))
    intro h
    exact code_adjacent_389
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (390 : Fin 495) from rfl))
    intro h
    exact code_adjacent_390
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (391 : Fin 495) from rfl))
    intro h
    exact code_adjacent_391
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (392 : Fin 495) from rfl))
    intro h
    exact code_adjacent_392
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (393 : Fin 495) from rfl))
    intro h
    exact code_adjacent_393
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (394 : Fin 495) from rfl))
    intro h
    exact code_adjacent_394
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (395 : Fin 495) from rfl))
    intro h
    exact code_adjacent_395
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (396 : Fin 495) from rfl))
    intro h
    exact code_adjacent_396
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (397 : Fin 495) from rfl))
    intro h
    exact code_adjacent_397
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (398 : Fin 495) from rfl))
    intro h
    exact code_adjacent_398
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (399 : Fin 495) from rfl))
    intro h
    exact code_adjacent_399
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (400 : Fin 495) from rfl))
    intro h
    exact code_adjacent_400
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (401 : Fin 495) from rfl))
    intro h
    exact code_adjacent_401
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (402 : Fin 495) from rfl))
    intro h
    exact code_adjacent_402
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (403 : Fin 495) from rfl))
    intro h
    exact code_adjacent_403
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (404 : Fin 495) from rfl))
    intro h
    exact code_adjacent_404
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (405 : Fin 495) from rfl))
    intro h
    exact code_adjacent_405
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (406 : Fin 495) from rfl))
    intro h
    exact code_adjacent_406
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (407 : Fin 495) from rfl))
    intro h
    exact code_adjacent_407
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (408 : Fin 495) from rfl))
    intro h
    exact code_adjacent_408
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (409 : Fin 495) from rfl))
    intro h
    exact code_adjacent_409
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (410 : Fin 495) from rfl))
    intro h
    exact code_adjacent_410
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (411 : Fin 495) from rfl))
    intro h
    exact code_adjacent_411
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (412 : Fin 495) from rfl))
    intro h
    exact code_adjacent_412
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (413 : Fin 495) from rfl))
    intro h
    exact code_adjacent_413
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (414 : Fin 495) from rfl))
    intro h
    exact code_adjacent_414
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (415 : Fin 495) from rfl))
    intro h
    exact code_adjacent_415

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock12

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows416..447.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock13
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨416+i.val,by omega⟩

private theorem row_image_416 (p : Fin 12) :
    (rows 416).val p = rowForward 416 p := by
  calc
    (rows 416).val p = rowPoint 416 p := (rowPoint_eq 416 p).symm
    _ = rowForward 416 p := by fin_cases p <;> decide +kernel

private theorem transition_check_416 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 416) (generatorPermutation s p) =
      generatorPermutation s (rowForward 416 p) := by
  decide +kernel

private theorem code_encoding_416 :
    code 416 = ∑ p : Fin 12, (rowForward 416 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_416 : code 416 < code 417 := by
  decide +kernel

private theorem row_image_417 (p : Fin 12) :
    (rows 417).val p = rowForward 417 p := by
  calc
    (rows 417).val p = rowPoint 417 p := (rowPoint_eq 417 p).symm
    _ = rowForward 417 p := by fin_cases p <;> decide +kernel

private theorem transition_check_417 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 417) (generatorPermutation s p) =
      generatorPermutation s (rowForward 417 p) := by
  decide +kernel

private theorem code_encoding_417 :
    code 417 = ∑ p : Fin 12, (rowForward 417 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_417 : code 417 < code 418 := by
  decide +kernel

private theorem row_image_418 (p : Fin 12) :
    (rows 418).val p = rowForward 418 p := by
  calc
    (rows 418).val p = rowPoint 418 p := (rowPoint_eq 418 p).symm
    _ = rowForward 418 p := by fin_cases p <;> decide +kernel

private theorem transition_check_418 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 418) (generatorPermutation s p) =
      generatorPermutation s (rowForward 418 p) := by
  decide +kernel

private theorem code_encoding_418 :
    code 418 = ∑ p : Fin 12, (rowForward 418 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_418 : code 418 < code 419 := by
  decide +kernel

private theorem row_image_419 (p : Fin 12) :
    (rows 419).val p = rowForward 419 p := by
  calc
    (rows 419).val p = rowPoint 419 p := (rowPoint_eq 419 p).symm
    _ = rowForward 419 p := by fin_cases p <;> decide +kernel

private theorem transition_check_419 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 419) (generatorPermutation s p) =
      generatorPermutation s (rowForward 419 p) := by
  decide +kernel

private theorem code_encoding_419 :
    code 419 = ∑ p : Fin 12, (rowForward 419 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_419 : code 419 < code 420 := by
  decide +kernel

private theorem row_image_420 (p : Fin 12) :
    (rows 420).val p = rowForward 420 p := by
  calc
    (rows 420).val p = rowPoint 420 p := (rowPoint_eq 420 p).symm
    _ = rowForward 420 p := by fin_cases p <;> decide +kernel

private theorem transition_check_420 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 420) (generatorPermutation s p) =
      generatorPermutation s (rowForward 420 p) := by
  decide +kernel

private theorem code_encoding_420 :
    code 420 = ∑ p : Fin 12, (rowForward 420 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_420 : code 420 < code 421 := by
  decide +kernel

private theorem row_image_421 (p : Fin 12) :
    (rows 421).val p = rowForward 421 p := by
  calc
    (rows 421).val p = rowPoint 421 p := (rowPoint_eq 421 p).symm
    _ = rowForward 421 p := by fin_cases p <;> decide +kernel

private theorem transition_check_421 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 421) (generatorPermutation s p) =
      generatorPermutation s (rowForward 421 p) := by
  decide +kernel

private theorem code_encoding_421 :
    code 421 = ∑ p : Fin 12, (rowForward 421 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_421 : code 421 < code 422 := by
  decide +kernel

private theorem row_image_422 (p : Fin 12) :
    (rows 422).val p = rowForward 422 p := by
  calc
    (rows 422).val p = rowPoint 422 p := (rowPoint_eq 422 p).symm
    _ = rowForward 422 p := by fin_cases p <;> decide +kernel

private theorem transition_check_422 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 422) (generatorPermutation s p) =
      generatorPermutation s (rowForward 422 p) := by
  decide +kernel

private theorem code_encoding_422 :
    code 422 = ∑ p : Fin 12, (rowForward 422 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_422 : code 422 < code 423 := by
  decide +kernel

private theorem row_image_423 (p : Fin 12) :
    (rows 423).val p = rowForward 423 p := by
  calc
    (rows 423).val p = rowPoint 423 p := (rowPoint_eq 423 p).symm
    _ = rowForward 423 p := by fin_cases p <;> decide +kernel

private theorem transition_check_423 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 423) (generatorPermutation s p) =
      generatorPermutation s (rowForward 423 p) := by
  decide +kernel

private theorem code_encoding_423 :
    code 423 = ∑ p : Fin 12, (rowForward 423 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_423 : code 423 < code 424 := by
  decide +kernel

private theorem row_image_424 (p : Fin 12) :
    (rows 424).val p = rowForward 424 p := by
  calc
    (rows 424).val p = rowPoint 424 p := (rowPoint_eq 424 p).symm
    _ = rowForward 424 p := by fin_cases p <;> decide +kernel

private theorem transition_check_424 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 424) (generatorPermutation s p) =
      generatorPermutation s (rowForward 424 p) := by
  decide +kernel

private theorem code_encoding_424 :
    code 424 = ∑ p : Fin 12, (rowForward 424 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_424 : code 424 < code 425 := by
  decide +kernel

private theorem row_image_425 (p : Fin 12) :
    (rows 425).val p = rowForward 425 p := by
  calc
    (rows 425).val p = rowPoint 425 p := (rowPoint_eq 425 p).symm
    _ = rowForward 425 p := by fin_cases p <;> decide +kernel

private theorem transition_check_425 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 425) (generatorPermutation s p) =
      generatorPermutation s (rowForward 425 p) := by
  decide +kernel

private theorem code_encoding_425 :
    code 425 = ∑ p : Fin 12, (rowForward 425 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_425 : code 425 < code 426 := by
  decide +kernel

private theorem row_image_426 (p : Fin 12) :
    (rows 426).val p = rowForward 426 p := by
  calc
    (rows 426).val p = rowPoint 426 p := (rowPoint_eq 426 p).symm
    _ = rowForward 426 p := by fin_cases p <;> decide +kernel

private theorem transition_check_426 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 426) (generatorPermutation s p) =
      generatorPermutation s (rowForward 426 p) := by
  decide +kernel

private theorem code_encoding_426 :
    code 426 = ∑ p : Fin 12, (rowForward 426 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_426 : code 426 < code 427 := by
  decide +kernel

private theorem row_image_427 (p : Fin 12) :
    (rows 427).val p = rowForward 427 p := by
  calc
    (rows 427).val p = rowPoint 427 p := (rowPoint_eq 427 p).symm
    _ = rowForward 427 p := by fin_cases p <;> decide +kernel

private theorem transition_check_427 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 427) (generatorPermutation s p) =
      generatorPermutation s (rowForward 427 p) := by
  decide +kernel

private theorem code_encoding_427 :
    code 427 = ∑ p : Fin 12, (rowForward 427 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_427 : code 427 < code 428 := by
  decide +kernel

private theorem row_image_428 (p : Fin 12) :
    (rows 428).val p = rowForward 428 p := by
  calc
    (rows 428).val p = rowPoint 428 p := (rowPoint_eq 428 p).symm
    _ = rowForward 428 p := by fin_cases p <;> decide +kernel

private theorem transition_check_428 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 428) (generatorPermutation s p) =
      generatorPermutation s (rowForward 428 p) := by
  decide +kernel

private theorem code_encoding_428 :
    code 428 = ∑ p : Fin 12, (rowForward 428 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_428 : code 428 < code 429 := by
  decide +kernel

private theorem row_image_429 (p : Fin 12) :
    (rows 429).val p = rowForward 429 p := by
  calc
    (rows 429).val p = rowPoint 429 p := (rowPoint_eq 429 p).symm
    _ = rowForward 429 p := by fin_cases p <;> decide +kernel

private theorem transition_check_429 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 429) (generatorPermutation s p) =
      generatorPermutation s (rowForward 429 p) := by
  decide +kernel

private theorem code_encoding_429 :
    code 429 = ∑ p : Fin 12, (rowForward 429 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_429 : code 429 < code 430 := by
  decide +kernel

private theorem row_image_430 (p : Fin 12) :
    (rows 430).val p = rowForward 430 p := by
  calc
    (rows 430).val p = rowPoint 430 p := (rowPoint_eq 430 p).symm
    _ = rowForward 430 p := by fin_cases p <;> decide +kernel

private theorem transition_check_430 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 430) (generatorPermutation s p) =
      generatorPermutation s (rowForward 430 p) := by
  decide +kernel

private theorem code_encoding_430 :
    code 430 = ∑ p : Fin 12, (rowForward 430 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_430 : code 430 < code 431 := by
  decide +kernel

private theorem row_image_431 (p : Fin 12) :
    (rows 431).val p = rowForward 431 p := by
  calc
    (rows 431).val p = rowPoint 431 p := (rowPoint_eq 431 p).symm
    _ = rowForward 431 p := by fin_cases p <;> decide +kernel

private theorem transition_check_431 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 431) (generatorPermutation s p) =
      generatorPermutation s (rowForward 431 p) := by
  decide +kernel

private theorem code_encoding_431 :
    code 431 = ∑ p : Fin 12, (rowForward 431 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_431 : code 431 < code 432 := by
  decide +kernel

private theorem row_image_432 (p : Fin 12) :
    (rows 432).val p = rowForward 432 p := by
  calc
    (rows 432).val p = rowPoint 432 p := (rowPoint_eq 432 p).symm
    _ = rowForward 432 p := by fin_cases p <;> decide +kernel

private theorem transition_check_432 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 432) (generatorPermutation s p) =
      generatorPermutation s (rowForward 432 p) := by
  decide +kernel

private theorem code_encoding_432 :
    code 432 = ∑ p : Fin 12, (rowForward 432 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_432 : code 432 < code 433 := by
  decide +kernel

private theorem row_image_433 (p : Fin 12) :
    (rows 433).val p = rowForward 433 p := by
  calc
    (rows 433).val p = rowPoint 433 p := (rowPoint_eq 433 p).symm
    _ = rowForward 433 p := by fin_cases p <;> decide +kernel

private theorem transition_check_433 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 433) (generatorPermutation s p) =
      generatorPermutation s (rowForward 433 p) := by
  decide +kernel

private theorem code_encoding_433 :
    code 433 = ∑ p : Fin 12, (rowForward 433 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_433 : code 433 < code 434 := by
  decide +kernel

private theorem row_image_434 (p : Fin 12) :
    (rows 434).val p = rowForward 434 p := by
  calc
    (rows 434).val p = rowPoint 434 p := (rowPoint_eq 434 p).symm
    _ = rowForward 434 p := by fin_cases p <;> decide +kernel

private theorem transition_check_434 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 434) (generatorPermutation s p) =
      generatorPermutation s (rowForward 434 p) := by
  decide +kernel

private theorem code_encoding_434 :
    code 434 = ∑ p : Fin 12, (rowForward 434 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_434 : code 434 < code 435 := by
  decide +kernel

private theorem row_image_435 (p : Fin 12) :
    (rows 435).val p = rowForward 435 p := by
  calc
    (rows 435).val p = rowPoint 435 p := (rowPoint_eq 435 p).symm
    _ = rowForward 435 p := by fin_cases p <;> decide +kernel

private theorem transition_check_435 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 435) (generatorPermutation s p) =
      generatorPermutation s (rowForward 435 p) := by
  decide +kernel

private theorem code_encoding_435 :
    code 435 = ∑ p : Fin 12, (rowForward 435 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_435 : code 435 < code 436 := by
  decide +kernel

private theorem row_image_436 (p : Fin 12) :
    (rows 436).val p = rowForward 436 p := by
  calc
    (rows 436).val p = rowPoint 436 p := (rowPoint_eq 436 p).symm
    _ = rowForward 436 p := by fin_cases p <;> decide +kernel

private theorem transition_check_436 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 436) (generatorPermutation s p) =
      generatorPermutation s (rowForward 436 p) := by
  decide +kernel

private theorem code_encoding_436 :
    code 436 = ∑ p : Fin 12, (rowForward 436 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_436 : code 436 < code 437 := by
  decide +kernel

private theorem row_image_437 (p : Fin 12) :
    (rows 437).val p = rowForward 437 p := by
  calc
    (rows 437).val p = rowPoint 437 p := (rowPoint_eq 437 p).symm
    _ = rowForward 437 p := by fin_cases p <;> decide +kernel

private theorem transition_check_437 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 437) (generatorPermutation s p) =
      generatorPermutation s (rowForward 437 p) := by
  decide +kernel

private theorem code_encoding_437 :
    code 437 = ∑ p : Fin 12, (rowForward 437 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_437 : code 437 < code 438 := by
  decide +kernel

private theorem row_image_438 (p : Fin 12) :
    (rows 438).val p = rowForward 438 p := by
  calc
    (rows 438).val p = rowPoint 438 p := (rowPoint_eq 438 p).symm
    _ = rowForward 438 p := by fin_cases p <;> decide +kernel

private theorem transition_check_438 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 438) (generatorPermutation s p) =
      generatorPermutation s (rowForward 438 p) := by
  decide +kernel

private theorem code_encoding_438 :
    code 438 = ∑ p : Fin 12, (rowForward 438 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_438 : code 438 < code 439 := by
  decide +kernel

private theorem row_image_439 (p : Fin 12) :
    (rows 439).val p = rowForward 439 p := by
  calc
    (rows 439).val p = rowPoint 439 p := (rowPoint_eq 439 p).symm
    _ = rowForward 439 p := by fin_cases p <;> decide +kernel

private theorem transition_check_439 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 439) (generatorPermutation s p) =
      generatorPermutation s (rowForward 439 p) := by
  decide +kernel

private theorem code_encoding_439 :
    code 439 = ∑ p : Fin 12, (rowForward 439 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_439 : code 439 < code 440 := by
  decide +kernel

private theorem row_image_440 (p : Fin 12) :
    (rows 440).val p = rowForward 440 p := by
  calc
    (rows 440).val p = rowPoint 440 p := (rowPoint_eq 440 p).symm
    _ = rowForward 440 p := by fin_cases p <;> decide +kernel

private theorem transition_check_440 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 440) (generatorPermutation s p) =
      generatorPermutation s (rowForward 440 p) := by
  decide +kernel

private theorem code_encoding_440 :
    code 440 = ∑ p : Fin 12, (rowForward 440 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_440 : code 440 < code 441 := by
  decide +kernel

private theorem row_image_441 (p : Fin 12) :
    (rows 441).val p = rowForward 441 p := by
  calc
    (rows 441).val p = rowPoint 441 p := (rowPoint_eq 441 p).symm
    _ = rowForward 441 p := by fin_cases p <;> decide +kernel

private theorem transition_check_441 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 441) (generatorPermutation s p) =
      generatorPermutation s (rowForward 441 p) := by
  decide +kernel

private theorem code_encoding_441 :
    code 441 = ∑ p : Fin 12, (rowForward 441 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_441 : code 441 < code 442 := by
  decide +kernel

private theorem row_image_442 (p : Fin 12) :
    (rows 442).val p = rowForward 442 p := by
  calc
    (rows 442).val p = rowPoint 442 p := (rowPoint_eq 442 p).symm
    _ = rowForward 442 p := by fin_cases p <;> decide +kernel

private theorem transition_check_442 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 442) (generatorPermutation s p) =
      generatorPermutation s (rowForward 442 p) := by
  decide +kernel

private theorem code_encoding_442 :
    code 442 = ∑ p : Fin 12, (rowForward 442 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_442 : code 442 < code 443 := by
  decide +kernel

private theorem row_image_443 (p : Fin 12) :
    (rows 443).val p = rowForward 443 p := by
  calc
    (rows 443).val p = rowPoint 443 p := (rowPoint_eq 443 p).symm
    _ = rowForward 443 p := by fin_cases p <;> decide +kernel

private theorem transition_check_443 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 443) (generatorPermutation s p) =
      generatorPermutation s (rowForward 443 p) := by
  decide +kernel

private theorem code_encoding_443 :
    code 443 = ∑ p : Fin 12, (rowForward 443 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_443 : code 443 < code 444 := by
  decide +kernel

private theorem row_image_444 (p : Fin 12) :
    (rows 444).val p = rowForward 444 p := by
  calc
    (rows 444).val p = rowPoint 444 p := (rowPoint_eq 444 p).symm
    _ = rowForward 444 p := by fin_cases p <;> decide +kernel

private theorem transition_check_444 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 444) (generatorPermutation s p) =
      generatorPermutation s (rowForward 444 p) := by
  decide +kernel

private theorem code_encoding_444 :
    code 444 = ∑ p : Fin 12, (rowForward 444 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_444 : code 444 < code 445 := by
  decide +kernel

private theorem row_image_445 (p : Fin 12) :
    (rows 445).val p = rowForward 445 p := by
  calc
    (rows 445).val p = rowPoint 445 p := (rowPoint_eq 445 p).symm
    _ = rowForward 445 p := by fin_cases p <;> decide +kernel

private theorem transition_check_445 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 445) (generatorPermutation s p) =
      generatorPermutation s (rowForward 445 p) := by
  decide +kernel

private theorem code_encoding_445 :
    code 445 = ∑ p : Fin 12, (rowForward 445 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_445 : code 445 < code 446 := by
  decide +kernel

private theorem row_image_446 (p : Fin 12) :
    (rows 446).val p = rowForward 446 p := by
  calc
    (rows 446).val p = rowPoint 446 p := (rowPoint_eq 446 p).symm
    _ = rowForward 446 p := by fin_cases p <;> decide +kernel

private theorem transition_check_446 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 446) (generatorPermutation s p) =
      generatorPermutation s (rowForward 446 p) := by
  decide +kernel

private theorem code_encoding_446 :
    code 446 = ∑ p : Fin 12, (rowForward 446 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_446 : code 446 < code 447 := by
  decide +kernel

private theorem row_image_447 (p : Fin 12) :
    (rows 447).val p = rowForward 447 p := by
  calc
    (rows 447).val p = rowPoint 447 p := (rowPoint_eq 447 p).symm
    _ = rowForward 447 p := by fin_cases p <;> decide +kernel

private theorem transition_check_447 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 447) (generatorPermutation s p) =
      generatorPermutation s (rowForward 447 p) := by
  decide +kernel

private theorem code_encoding_447 :
    code 447 = ∑ p : Fin 12, (rowForward 447 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_447 : code 447 < code 448 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (416 : Fin 495) from rfl))
      (row_image_416 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (417 : Fin 495) from rfl))
      (row_image_417 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (418 : Fin 495) from rfl))
      (row_image_418 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (419 : Fin 495) from rfl))
      (row_image_419 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (420 : Fin 495) from rfl))
      (row_image_420 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (421 : Fin 495) from rfl))
      (row_image_421 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (422 : Fin 495) from rfl))
      (row_image_422 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (423 : Fin 495) from rfl))
      (row_image_423 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (424 : Fin 495) from rfl))
      (row_image_424 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (425 : Fin 495) from rfl))
      (row_image_425 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (426 : Fin 495) from rfl))
      (row_image_426 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (427 : Fin 495) from rfl))
      (row_image_427 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (428 : Fin 495) from rfl))
      (row_image_428 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (429 : Fin 495) from rfl))
      (row_image_429 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (430 : Fin 495) from rfl))
      (row_image_430 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (431 : Fin 495) from rfl))
      (row_image_431 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (432 : Fin 495) from rfl))
      (row_image_432 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (433 : Fin 495) from rfl))
      (row_image_433 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (434 : Fin 495) from rfl))
      (row_image_434 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (435 : Fin 495) from rfl))
      (row_image_435 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (436 : Fin 495) from rfl))
      (row_image_436 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (437 : Fin 495) from rfl))
      (row_image_437 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (438 : Fin 495) from rfl))
      (row_image_438 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (439 : Fin 495) from rfl))
      (row_image_439 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (440 : Fin 495) from rfl))
      (row_image_440 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (441 : Fin 495) from rfl))
      (row_image_441 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (442 : Fin 495) from rfl))
      (row_image_442 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (443 : Fin 495) from rfl))
      (row_image_443 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (444 : Fin 495) from rfl))
      (row_image_444 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (445 : Fin 495) from rfl))
      (row_image_445 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (446 : Fin 495) from rfl))
      (row_image_446 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (447 : Fin 495) from rfl))
      (row_image_447 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (416 : Fin 495) from rfl))
      (transition_check_416 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (417 : Fin 495) from rfl))
      (transition_check_417 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (418 : Fin 495) from rfl))
      (transition_check_418 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (419 : Fin 495) from rfl))
      (transition_check_419 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (420 : Fin 495) from rfl))
      (transition_check_420 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (421 : Fin 495) from rfl))
      (transition_check_421 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (422 : Fin 495) from rfl))
      (transition_check_422 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (423 : Fin 495) from rfl))
      (transition_check_423 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (424 : Fin 495) from rfl))
      (transition_check_424 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (425 : Fin 495) from rfl))
      (transition_check_425 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (426 : Fin 495) from rfl))
      (transition_check_426 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (427 : Fin 495) from rfl))
      (transition_check_427 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (428 : Fin 495) from rfl))
      (transition_check_428 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (429 : Fin 495) from rfl))
      (transition_check_429 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (430 : Fin 495) from rfl))
      (transition_check_430 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (431 : Fin 495) from rfl))
      (transition_check_431 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (432 : Fin 495) from rfl))
      (transition_check_432 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (433 : Fin 495) from rfl))
      (transition_check_433 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (434 : Fin 495) from rfl))
      (transition_check_434 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (435 : Fin 495) from rfl))
      (transition_check_435 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (436 : Fin 495) from rfl))
      (transition_check_436 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (437 : Fin 495) from rfl))
      (transition_check_437 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (438 : Fin 495) from rfl))
      (transition_check_438 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (439 : Fin 495) from rfl))
      (transition_check_439 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (440 : Fin 495) from rfl))
      (transition_check_440 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (441 : Fin 495) from rfl))
      (transition_check_441 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (442 : Fin 495) from rfl))
      (transition_check_442 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (443 : Fin 495) from rfl))
      (transition_check_443 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (444 : Fin 495) from rfl))
      (transition_check_444 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (445 : Fin 495) from rfl))
      (transition_check_445 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (446 : Fin 495) from rfl))
      (transition_check_446 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (447 : Fin 495) from rfl))
      (transition_check_447 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (416 : Fin 495) from rfl))
      code_encoding_416
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (417 : Fin 495) from rfl))
      code_encoding_417
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (418 : Fin 495) from rfl))
      code_encoding_418
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (419 : Fin 495) from rfl))
      code_encoding_419
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (420 : Fin 495) from rfl))
      code_encoding_420
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (421 : Fin 495) from rfl))
      code_encoding_421
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (422 : Fin 495) from rfl))
      code_encoding_422
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (423 : Fin 495) from rfl))
      code_encoding_423
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (424 : Fin 495) from rfl))
      code_encoding_424
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (425 : Fin 495) from rfl))
      code_encoding_425
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (426 : Fin 495) from rfl))
      code_encoding_426
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (427 : Fin 495) from rfl))
      code_encoding_427
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (428 : Fin 495) from rfl))
      code_encoding_428
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (429 : Fin 495) from rfl))
      code_encoding_429
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (430 : Fin 495) from rfl))
      code_encoding_430
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (431 : Fin 495) from rfl))
      code_encoding_431
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (432 : Fin 495) from rfl))
      code_encoding_432
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (433 : Fin 495) from rfl))
      code_encoding_433
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (434 : Fin 495) from rfl))
      code_encoding_434
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (435 : Fin 495) from rfl))
      code_encoding_435
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (436 : Fin 495) from rfl))
      code_encoding_436
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (437 : Fin 495) from rfl))
      code_encoding_437
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (438 : Fin 495) from rfl))
      code_encoding_438
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (439 : Fin 495) from rfl))
      code_encoding_439
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (440 : Fin 495) from rfl))
      code_encoding_440
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (441 : Fin 495) from rfl))
      code_encoding_441
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (442 : Fin 495) from rfl))
      code_encoding_442
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (443 : Fin 495) from rfl))
      code_encoding_443
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (444 : Fin 495) from rfl))
      code_encoding_444
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (445 : Fin 495) from rfl))
      code_encoding_445
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (446 : Fin 495) from rfl))
      code_encoding_446
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (447 : Fin 495) from rfl))
      code_encoding_447

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (416 : Fin 495) from rfl))
    intro h
    exact code_adjacent_416
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (417 : Fin 495) from rfl))
    intro h
    exact code_adjacent_417
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (418 : Fin 495) from rfl))
    intro h
    exact code_adjacent_418
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (419 : Fin 495) from rfl))
    intro h
    exact code_adjacent_419
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (420 : Fin 495) from rfl))
    intro h
    exact code_adjacent_420
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (421 : Fin 495) from rfl))
    intro h
    exact code_adjacent_421
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (422 : Fin 495) from rfl))
    intro h
    exact code_adjacent_422
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (423 : Fin 495) from rfl))
    intro h
    exact code_adjacent_423
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (424 : Fin 495) from rfl))
    intro h
    exact code_adjacent_424
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (425 : Fin 495) from rfl))
    intro h
    exact code_adjacent_425
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (426 : Fin 495) from rfl))
    intro h
    exact code_adjacent_426
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (427 : Fin 495) from rfl))
    intro h
    exact code_adjacent_427
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (428 : Fin 495) from rfl))
    intro h
    exact code_adjacent_428
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (429 : Fin 495) from rfl))
    intro h
    exact code_adjacent_429
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (430 : Fin 495) from rfl))
    intro h
    exact code_adjacent_430
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (431 : Fin 495) from rfl))
    intro h
    exact code_adjacent_431
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (432 : Fin 495) from rfl))
    intro h
    exact code_adjacent_432
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (433 : Fin 495) from rfl))
    intro h
    exact code_adjacent_433
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (434 : Fin 495) from rfl))
    intro h
    exact code_adjacent_434
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (435 : Fin 495) from rfl))
    intro h
    exact code_adjacent_435
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (436 : Fin 495) from rfl))
    intro h
    exact code_adjacent_436
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (437 : Fin 495) from rfl))
    intro h
    exact code_adjacent_437
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (438 : Fin 495) from rfl))
    intro h
    exact code_adjacent_438
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (439 : Fin 495) from rfl))
    intro h
    exact code_adjacent_439
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (440 : Fin 495) from rfl))
    intro h
    exact code_adjacent_440
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (441 : Fin 495) from rfl))
    intro h
    exact code_adjacent_441
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (442 : Fin 495) from rfl))
    intro h
    exact code_adjacent_442
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (443 : Fin 495) from rfl))
    intro h
    exact code_adjacent_443
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (444 : Fin 495) from rfl))
    intro h
    exact code_adjacent_444
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (445 : Fin 495) from rfl))
    intro h
    exact code_adjacent_445
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (446 : Fin 495) from rfl))
    intro h
    exact code_adjacent_446
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (447 : Fin 495) from rfl))
    intro h
    exact code_adjacent_447

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock13

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows448..479.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock14
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 32) : Fin 495 := ⟨448+i.val,by omega⟩

private theorem row_image_448 (p : Fin 12) :
    (rows 448).val p = rowForward 448 p := by
  calc
    (rows 448).val p = rowPoint 448 p := (rowPoint_eq 448 p).symm
    _ = rowForward 448 p := by fin_cases p <;> decide +kernel

private theorem transition_check_448 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 448) (generatorPermutation s p) =
      generatorPermutation s (rowForward 448 p) := by
  decide +kernel

private theorem code_encoding_448 :
    code 448 = ∑ p : Fin 12, (rowForward 448 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_448 : code 448 < code 449 := by
  decide +kernel

private theorem row_image_449 (p : Fin 12) :
    (rows 449).val p = rowForward 449 p := by
  calc
    (rows 449).val p = rowPoint 449 p := (rowPoint_eq 449 p).symm
    _ = rowForward 449 p := by fin_cases p <;> decide +kernel

private theorem transition_check_449 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 449) (generatorPermutation s p) =
      generatorPermutation s (rowForward 449 p) := by
  decide +kernel

private theorem code_encoding_449 :
    code 449 = ∑ p : Fin 12, (rowForward 449 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_449 : code 449 < code 450 := by
  decide +kernel

private theorem row_image_450 (p : Fin 12) :
    (rows 450).val p = rowForward 450 p := by
  calc
    (rows 450).val p = rowPoint 450 p := (rowPoint_eq 450 p).symm
    _ = rowForward 450 p := by fin_cases p <;> decide +kernel

private theorem transition_check_450 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 450) (generatorPermutation s p) =
      generatorPermutation s (rowForward 450 p) := by
  decide +kernel

private theorem code_encoding_450 :
    code 450 = ∑ p : Fin 12, (rowForward 450 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_450 : code 450 < code 451 := by
  decide +kernel

private theorem row_image_451 (p : Fin 12) :
    (rows 451).val p = rowForward 451 p := by
  calc
    (rows 451).val p = rowPoint 451 p := (rowPoint_eq 451 p).symm
    _ = rowForward 451 p := by fin_cases p <;> decide +kernel

private theorem transition_check_451 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 451) (generatorPermutation s p) =
      generatorPermutation s (rowForward 451 p) := by
  decide +kernel

private theorem code_encoding_451 :
    code 451 = ∑ p : Fin 12, (rowForward 451 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_451 : code 451 < code 452 := by
  decide +kernel

private theorem row_image_452 (p : Fin 12) :
    (rows 452).val p = rowForward 452 p := by
  calc
    (rows 452).val p = rowPoint 452 p := (rowPoint_eq 452 p).symm
    _ = rowForward 452 p := by fin_cases p <;> decide +kernel

private theorem transition_check_452 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 452) (generatorPermutation s p) =
      generatorPermutation s (rowForward 452 p) := by
  decide +kernel

private theorem code_encoding_452 :
    code 452 = ∑ p : Fin 12, (rowForward 452 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_452 : code 452 < code 453 := by
  decide +kernel

private theorem row_image_453 (p : Fin 12) :
    (rows 453).val p = rowForward 453 p := by
  calc
    (rows 453).val p = rowPoint 453 p := (rowPoint_eq 453 p).symm
    _ = rowForward 453 p := by fin_cases p <;> decide +kernel

private theorem transition_check_453 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 453) (generatorPermutation s p) =
      generatorPermutation s (rowForward 453 p) := by
  decide +kernel

private theorem code_encoding_453 :
    code 453 = ∑ p : Fin 12, (rowForward 453 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_453 : code 453 < code 454 := by
  decide +kernel

private theorem row_image_454 (p : Fin 12) :
    (rows 454).val p = rowForward 454 p := by
  calc
    (rows 454).val p = rowPoint 454 p := (rowPoint_eq 454 p).symm
    _ = rowForward 454 p := by fin_cases p <;> decide +kernel

private theorem transition_check_454 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 454) (generatorPermutation s p) =
      generatorPermutation s (rowForward 454 p) := by
  decide +kernel

private theorem code_encoding_454 :
    code 454 = ∑ p : Fin 12, (rowForward 454 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_454 : code 454 < code 455 := by
  decide +kernel

private theorem row_image_455 (p : Fin 12) :
    (rows 455).val p = rowForward 455 p := by
  calc
    (rows 455).val p = rowPoint 455 p := (rowPoint_eq 455 p).symm
    _ = rowForward 455 p := by fin_cases p <;> decide +kernel

private theorem transition_check_455 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 455) (generatorPermutation s p) =
      generatorPermutation s (rowForward 455 p) := by
  decide +kernel

private theorem code_encoding_455 :
    code 455 = ∑ p : Fin 12, (rowForward 455 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_455 : code 455 < code 456 := by
  decide +kernel

private theorem row_image_456 (p : Fin 12) :
    (rows 456).val p = rowForward 456 p := by
  calc
    (rows 456).val p = rowPoint 456 p := (rowPoint_eq 456 p).symm
    _ = rowForward 456 p := by fin_cases p <;> decide +kernel

private theorem transition_check_456 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 456) (generatorPermutation s p) =
      generatorPermutation s (rowForward 456 p) := by
  decide +kernel

private theorem code_encoding_456 :
    code 456 = ∑ p : Fin 12, (rowForward 456 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_456 : code 456 < code 457 := by
  decide +kernel

private theorem row_image_457 (p : Fin 12) :
    (rows 457).val p = rowForward 457 p := by
  calc
    (rows 457).val p = rowPoint 457 p := (rowPoint_eq 457 p).symm
    _ = rowForward 457 p := by fin_cases p <;> decide +kernel

private theorem transition_check_457 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 457) (generatorPermutation s p) =
      generatorPermutation s (rowForward 457 p) := by
  decide +kernel

private theorem code_encoding_457 :
    code 457 = ∑ p : Fin 12, (rowForward 457 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_457 : code 457 < code 458 := by
  decide +kernel

private theorem row_image_458 (p : Fin 12) :
    (rows 458).val p = rowForward 458 p := by
  calc
    (rows 458).val p = rowPoint 458 p := (rowPoint_eq 458 p).symm
    _ = rowForward 458 p := by fin_cases p <;> decide +kernel

private theorem transition_check_458 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 458) (generatorPermutation s p) =
      generatorPermutation s (rowForward 458 p) := by
  decide +kernel

private theorem code_encoding_458 :
    code 458 = ∑ p : Fin 12, (rowForward 458 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_458 : code 458 < code 459 := by
  decide +kernel

private theorem row_image_459 (p : Fin 12) :
    (rows 459).val p = rowForward 459 p := by
  calc
    (rows 459).val p = rowPoint 459 p := (rowPoint_eq 459 p).symm
    _ = rowForward 459 p := by fin_cases p <;> decide +kernel

private theorem transition_check_459 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 459) (generatorPermutation s p) =
      generatorPermutation s (rowForward 459 p) := by
  decide +kernel

private theorem code_encoding_459 :
    code 459 = ∑ p : Fin 12, (rowForward 459 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_459 : code 459 < code 460 := by
  decide +kernel

private theorem row_image_460 (p : Fin 12) :
    (rows 460).val p = rowForward 460 p := by
  calc
    (rows 460).val p = rowPoint 460 p := (rowPoint_eq 460 p).symm
    _ = rowForward 460 p := by fin_cases p <;> decide +kernel

private theorem transition_check_460 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 460) (generatorPermutation s p) =
      generatorPermutation s (rowForward 460 p) := by
  decide +kernel

private theorem code_encoding_460 :
    code 460 = ∑ p : Fin 12, (rowForward 460 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_460 : code 460 < code 461 := by
  decide +kernel

private theorem row_image_461 (p : Fin 12) :
    (rows 461).val p = rowForward 461 p := by
  calc
    (rows 461).val p = rowPoint 461 p := (rowPoint_eq 461 p).symm
    _ = rowForward 461 p := by fin_cases p <;> decide +kernel

private theorem transition_check_461 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 461) (generatorPermutation s p) =
      generatorPermutation s (rowForward 461 p) := by
  decide +kernel

private theorem code_encoding_461 :
    code 461 = ∑ p : Fin 12, (rowForward 461 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_461 : code 461 < code 462 := by
  decide +kernel

private theorem row_image_462 (p : Fin 12) :
    (rows 462).val p = rowForward 462 p := by
  calc
    (rows 462).val p = rowPoint 462 p := (rowPoint_eq 462 p).symm
    _ = rowForward 462 p := by fin_cases p <;> decide +kernel

private theorem transition_check_462 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 462) (generatorPermutation s p) =
      generatorPermutation s (rowForward 462 p) := by
  decide +kernel

private theorem code_encoding_462 :
    code 462 = ∑ p : Fin 12, (rowForward 462 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_462 : code 462 < code 463 := by
  decide +kernel

private theorem row_image_463 (p : Fin 12) :
    (rows 463).val p = rowForward 463 p := by
  calc
    (rows 463).val p = rowPoint 463 p := (rowPoint_eq 463 p).symm
    _ = rowForward 463 p := by fin_cases p <;> decide +kernel

private theorem transition_check_463 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 463) (generatorPermutation s p) =
      generatorPermutation s (rowForward 463 p) := by
  decide +kernel

private theorem code_encoding_463 :
    code 463 = ∑ p : Fin 12, (rowForward 463 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_463 : code 463 < code 464 := by
  decide +kernel

private theorem row_image_464 (p : Fin 12) :
    (rows 464).val p = rowForward 464 p := by
  calc
    (rows 464).val p = rowPoint 464 p := (rowPoint_eq 464 p).symm
    _ = rowForward 464 p := by fin_cases p <;> decide +kernel

private theorem transition_check_464 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 464) (generatorPermutation s p) =
      generatorPermutation s (rowForward 464 p) := by
  decide +kernel

private theorem code_encoding_464 :
    code 464 = ∑ p : Fin 12, (rowForward 464 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_464 : code 464 < code 465 := by
  decide +kernel

private theorem row_image_465 (p : Fin 12) :
    (rows 465).val p = rowForward 465 p := by
  calc
    (rows 465).val p = rowPoint 465 p := (rowPoint_eq 465 p).symm
    _ = rowForward 465 p := by fin_cases p <;> decide +kernel

private theorem transition_check_465 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 465) (generatorPermutation s p) =
      generatorPermutation s (rowForward 465 p) := by
  decide +kernel

private theorem code_encoding_465 :
    code 465 = ∑ p : Fin 12, (rowForward 465 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_465 : code 465 < code 466 := by
  decide +kernel

private theorem row_image_466 (p : Fin 12) :
    (rows 466).val p = rowForward 466 p := by
  calc
    (rows 466).val p = rowPoint 466 p := (rowPoint_eq 466 p).symm
    _ = rowForward 466 p := by fin_cases p <;> decide +kernel

private theorem transition_check_466 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 466) (generatorPermutation s p) =
      generatorPermutation s (rowForward 466 p) := by
  decide +kernel

private theorem code_encoding_466 :
    code 466 = ∑ p : Fin 12, (rowForward 466 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_466 : code 466 < code 467 := by
  decide +kernel

private theorem row_image_467 (p : Fin 12) :
    (rows 467).val p = rowForward 467 p := by
  calc
    (rows 467).val p = rowPoint 467 p := (rowPoint_eq 467 p).symm
    _ = rowForward 467 p := by fin_cases p <;> decide +kernel

private theorem transition_check_467 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 467) (generatorPermutation s p) =
      generatorPermutation s (rowForward 467 p) := by
  decide +kernel

private theorem code_encoding_467 :
    code 467 = ∑ p : Fin 12, (rowForward 467 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_467 : code 467 < code 468 := by
  decide +kernel

private theorem row_image_468 (p : Fin 12) :
    (rows 468).val p = rowForward 468 p := by
  calc
    (rows 468).val p = rowPoint 468 p := (rowPoint_eq 468 p).symm
    _ = rowForward 468 p := by fin_cases p <;> decide +kernel

private theorem transition_check_468 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 468) (generatorPermutation s p) =
      generatorPermutation s (rowForward 468 p) := by
  decide +kernel

private theorem code_encoding_468 :
    code 468 = ∑ p : Fin 12, (rowForward 468 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_468 : code 468 < code 469 := by
  decide +kernel

private theorem row_image_469 (p : Fin 12) :
    (rows 469).val p = rowForward 469 p := by
  calc
    (rows 469).val p = rowPoint 469 p := (rowPoint_eq 469 p).symm
    _ = rowForward 469 p := by fin_cases p <;> decide +kernel

private theorem transition_check_469 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 469) (generatorPermutation s p) =
      generatorPermutation s (rowForward 469 p) := by
  decide +kernel

private theorem code_encoding_469 :
    code 469 = ∑ p : Fin 12, (rowForward 469 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_469 : code 469 < code 470 := by
  decide +kernel

private theorem row_image_470 (p : Fin 12) :
    (rows 470).val p = rowForward 470 p := by
  calc
    (rows 470).val p = rowPoint 470 p := (rowPoint_eq 470 p).symm
    _ = rowForward 470 p := by fin_cases p <;> decide +kernel

private theorem transition_check_470 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 470) (generatorPermutation s p) =
      generatorPermutation s (rowForward 470 p) := by
  decide +kernel

private theorem code_encoding_470 :
    code 470 = ∑ p : Fin 12, (rowForward 470 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_470 : code 470 < code 471 := by
  decide +kernel

private theorem row_image_471 (p : Fin 12) :
    (rows 471).val p = rowForward 471 p := by
  calc
    (rows 471).val p = rowPoint 471 p := (rowPoint_eq 471 p).symm
    _ = rowForward 471 p := by fin_cases p <;> decide +kernel

private theorem transition_check_471 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 471) (generatorPermutation s p) =
      generatorPermutation s (rowForward 471 p) := by
  decide +kernel

private theorem code_encoding_471 :
    code 471 = ∑ p : Fin 12, (rowForward 471 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_471 : code 471 < code 472 := by
  decide +kernel

private theorem row_image_472 (p : Fin 12) :
    (rows 472).val p = rowForward 472 p := by
  calc
    (rows 472).val p = rowPoint 472 p := (rowPoint_eq 472 p).symm
    _ = rowForward 472 p := by fin_cases p <;> decide +kernel

private theorem transition_check_472 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 472) (generatorPermutation s p) =
      generatorPermutation s (rowForward 472 p) := by
  decide +kernel

private theorem code_encoding_472 :
    code 472 = ∑ p : Fin 12, (rowForward 472 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_472 : code 472 < code 473 := by
  decide +kernel

private theorem row_image_473 (p : Fin 12) :
    (rows 473).val p = rowForward 473 p := by
  calc
    (rows 473).val p = rowPoint 473 p := (rowPoint_eq 473 p).symm
    _ = rowForward 473 p := by fin_cases p <;> decide +kernel

private theorem transition_check_473 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 473) (generatorPermutation s p) =
      generatorPermutation s (rowForward 473 p) := by
  decide +kernel

private theorem code_encoding_473 :
    code 473 = ∑ p : Fin 12, (rowForward 473 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_473 : code 473 < code 474 := by
  decide +kernel

private theorem row_image_474 (p : Fin 12) :
    (rows 474).val p = rowForward 474 p := by
  calc
    (rows 474).val p = rowPoint 474 p := (rowPoint_eq 474 p).symm
    _ = rowForward 474 p := by fin_cases p <;> decide +kernel

private theorem transition_check_474 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 474) (generatorPermutation s p) =
      generatorPermutation s (rowForward 474 p) := by
  decide +kernel

private theorem code_encoding_474 :
    code 474 = ∑ p : Fin 12, (rowForward 474 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_474 : code 474 < code 475 := by
  decide +kernel

private theorem row_image_475 (p : Fin 12) :
    (rows 475).val p = rowForward 475 p := by
  calc
    (rows 475).val p = rowPoint 475 p := (rowPoint_eq 475 p).symm
    _ = rowForward 475 p := by fin_cases p <;> decide +kernel

private theorem transition_check_475 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 475) (generatorPermutation s p) =
      generatorPermutation s (rowForward 475 p) := by
  decide +kernel

private theorem code_encoding_475 :
    code 475 = ∑ p : Fin 12, (rowForward 475 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_475 : code 475 < code 476 := by
  decide +kernel

private theorem row_image_476 (p : Fin 12) :
    (rows 476).val p = rowForward 476 p := by
  calc
    (rows 476).val p = rowPoint 476 p := (rowPoint_eq 476 p).symm
    _ = rowForward 476 p := by fin_cases p <;> decide +kernel

private theorem transition_check_476 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 476) (generatorPermutation s p) =
      generatorPermutation s (rowForward 476 p) := by
  decide +kernel

private theorem code_encoding_476 :
    code 476 = ∑ p : Fin 12, (rowForward 476 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_476 : code 476 < code 477 := by
  decide +kernel

private theorem row_image_477 (p : Fin 12) :
    (rows 477).val p = rowForward 477 p := by
  calc
    (rows 477).val p = rowPoint 477 p := (rowPoint_eq 477 p).symm
    _ = rowForward 477 p := by fin_cases p <;> decide +kernel

private theorem transition_check_477 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 477) (generatorPermutation s p) =
      generatorPermutation s (rowForward 477 p) := by
  decide +kernel

private theorem code_encoding_477 :
    code 477 = ∑ p : Fin 12, (rowForward 477 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_477 : code 477 < code 478 := by
  decide +kernel

private theorem row_image_478 (p : Fin 12) :
    (rows 478).val p = rowForward 478 p := by
  calc
    (rows 478).val p = rowPoint 478 p := (rowPoint_eq 478 p).symm
    _ = rowForward 478 p := by fin_cases p <;> decide +kernel

private theorem transition_check_478 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 478) (generatorPermutation s p) =
      generatorPermutation s (rowForward 478 p) := by
  decide +kernel

private theorem code_encoding_478 :
    code 478 = ∑ p : Fin 12, (rowForward 478 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_478 : code 478 < code 479 := by
  decide +kernel

private theorem row_image_479 (p : Fin 12) :
    (rows 479).val p = rowForward 479 p := by
  calc
    (rows 479).val p = rowPoint 479 p := (rowPoint_eq 479 p).symm
    _ = rowForward 479 p := by fin_cases p <;> decide +kernel

private theorem transition_check_479 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 479) (generatorPermutation s p) =
      generatorPermutation s (rowForward 479 p) := by
  decide +kernel

private theorem code_encoding_479 :
    code 479 = ∑ p : Fin 12, (rowForward 479 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_479 : code 479 < code 480 := by
  decide +kernel

theorem row_image (i : Fin 32) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (448 : Fin 495) from rfl))
      (row_image_448 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (449 : Fin 495) from rfl))
      (row_image_449 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (450 : Fin 495) from rfl))
      (row_image_450 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (451 : Fin 495) from rfl))
      (row_image_451 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (452 : Fin 495) from rfl))
      (row_image_452 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (453 : Fin 495) from rfl))
      (row_image_453 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (454 : Fin 495) from rfl))
      (row_image_454 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (455 : Fin 495) from rfl))
      (row_image_455 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (456 : Fin 495) from rfl))
      (row_image_456 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (457 : Fin 495) from rfl))
      (row_image_457 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (458 : Fin 495) from rfl))
      (row_image_458 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (459 : Fin 495) from rfl))
      (row_image_459 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (460 : Fin 495) from rfl))
      (row_image_460 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (461 : Fin 495) from rfl))
      (row_image_461 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (462 : Fin 495) from rfl))
      (row_image_462 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (463 : Fin 495) from rfl))
      (row_image_463 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (464 : Fin 495) from rfl))
      (row_image_464 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (465 : Fin 495) from rfl))
      (row_image_465 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (466 : Fin 495) from rfl))
      (row_image_466 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (467 : Fin 495) from rfl))
      (row_image_467 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (468 : Fin 495) from rfl))
      (row_image_468 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (469 : Fin 495) from rfl))
      (row_image_469 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (470 : Fin 495) from rfl))
      (row_image_470 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (471 : Fin 495) from rfl))
      (row_image_471 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (472 : Fin 495) from rfl))
      (row_image_472 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (473 : Fin 495) from rfl))
      (row_image_473 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (474 : Fin 495) from rfl))
      (row_image_474 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (475 : Fin 495) from rfl))
      (row_image_475 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (476 : Fin 495) from rfl))
      (row_image_476 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (477 : Fin 495) from rfl))
      (row_image_477 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (478 : Fin 495) from rfl))
      (row_image_478 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (479 : Fin 495) from rfl))
      (row_image_479 p)

theorem transition_check (s : Fin 4) (i : Fin 32) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (448 : Fin 495) from rfl))
      (transition_check_448 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (449 : Fin 495) from rfl))
      (transition_check_449 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (450 : Fin 495) from rfl))
      (transition_check_450 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (451 : Fin 495) from rfl))
      (transition_check_451 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (452 : Fin 495) from rfl))
      (transition_check_452 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (453 : Fin 495) from rfl))
      (transition_check_453 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (454 : Fin 495) from rfl))
      (transition_check_454 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (455 : Fin 495) from rfl))
      (transition_check_455 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (456 : Fin 495) from rfl))
      (transition_check_456 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (457 : Fin 495) from rfl))
      (transition_check_457 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (458 : Fin 495) from rfl))
      (transition_check_458 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (459 : Fin 495) from rfl))
      (transition_check_459 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (460 : Fin 495) from rfl))
      (transition_check_460 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (461 : Fin 495) from rfl))
      (transition_check_461 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (462 : Fin 495) from rfl))
      (transition_check_462 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (463 : Fin 495) from rfl))
      (transition_check_463 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (464 : Fin 495) from rfl))
      (transition_check_464 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (465 : Fin 495) from rfl))
      (transition_check_465 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (466 : Fin 495) from rfl))
      (transition_check_466 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (467 : Fin 495) from rfl))
      (transition_check_467 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (468 : Fin 495) from rfl))
      (transition_check_468 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (469 : Fin 495) from rfl))
      (transition_check_469 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (470 : Fin 495) from rfl))
      (transition_check_470 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (471 : Fin 495) from rfl))
      (transition_check_471 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (472 : Fin 495) from rfl))
      (transition_check_472 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (473 : Fin 495) from rfl))
      (transition_check_473 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (474 : Fin 495) from rfl))
      (transition_check_474 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (475 : Fin 495) from rfl))
      (transition_check_475 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (476 : Fin 495) from rfl))
      (transition_check_476 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (477 : Fin 495) from rfl))
      (transition_check_477 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (478 : Fin 495) from rfl))
      (transition_check_478 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (479 : Fin 495) from rfl))
      (transition_check_479 s p)

theorem code_encoding (i : Fin 32) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (448 : Fin 495) from rfl))
      code_encoding_448
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (449 : Fin 495) from rfl))
      code_encoding_449
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (450 : Fin 495) from rfl))
      code_encoding_450
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (451 : Fin 495) from rfl))
      code_encoding_451
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (452 : Fin 495) from rfl))
      code_encoding_452
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (453 : Fin 495) from rfl))
      code_encoding_453
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (454 : Fin 495) from rfl))
      code_encoding_454
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (455 : Fin 495) from rfl))
      code_encoding_455
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (456 : Fin 495) from rfl))
      code_encoding_456
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (457 : Fin 495) from rfl))
      code_encoding_457
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (458 : Fin 495) from rfl))
      code_encoding_458
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (459 : Fin 495) from rfl))
      code_encoding_459
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (460 : Fin 495) from rfl))
      code_encoding_460
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (461 : Fin 495) from rfl))
      code_encoding_461
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (462 : Fin 495) from rfl))
      code_encoding_462
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (463 : Fin 495) from rfl))
      code_encoding_463
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (464 : Fin 495) from rfl))
      code_encoding_464
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (465 : Fin 495) from rfl))
      code_encoding_465
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (466 : Fin 495) from rfl))
      code_encoding_466
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (467 : Fin 495) from rfl))
      code_encoding_467
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (468 : Fin 495) from rfl))
      code_encoding_468
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (469 : Fin 495) from rfl))
      code_encoding_469
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (470 : Fin 495) from rfl))
      code_encoding_470
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (471 : Fin 495) from rfl))
      code_encoding_471
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (472 : Fin 495) from rfl))
      code_encoding_472
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (473 : Fin 495) from rfl))
      code_encoding_473
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (474 : Fin 495) from rfl))
      code_encoding_474
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (475 : Fin 495) from rfl))
      code_encoding_475
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (476 : Fin 495) from rfl))
      code_encoding_476
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (477 : Fin 495) from rfl))
      code_encoding_477
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (478 : Fin 495) from rfl))
      code_encoding_478
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (479 : Fin 495) from rfl))
      code_encoding_479

theorem code_adjacent (i : Fin 32) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 32) = (448 : Fin 495) from rfl))
    intro h
    exact code_adjacent_448
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 32) = (449 : Fin 495) from rfl))
    intro h
    exact code_adjacent_449
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 32) = (450 : Fin 495) from rfl))
    intro h
    exact code_adjacent_450
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 32) = (451 : Fin 495) from rfl))
    intro h
    exact code_adjacent_451
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 32) = (452 : Fin 495) from rfl))
    intro h
    exact code_adjacent_452
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 32) = (453 : Fin 495) from rfl))
    intro h
    exact code_adjacent_453
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 32) = (454 : Fin 495) from rfl))
    intro h
    exact code_adjacent_454
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 32) = (455 : Fin 495) from rfl))
    intro h
    exact code_adjacent_455
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 32) = (456 : Fin 495) from rfl))
    intro h
    exact code_adjacent_456
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 32) = (457 : Fin 495) from rfl))
    intro h
    exact code_adjacent_457
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 32) = (458 : Fin 495) from rfl))
    intro h
    exact code_adjacent_458
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 32) = (459 : Fin 495) from rfl))
    intro h
    exact code_adjacent_459
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 32) = (460 : Fin 495) from rfl))
    intro h
    exact code_adjacent_460
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 32) = (461 : Fin 495) from rfl))
    intro h
    exact code_adjacent_461
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 32) = (462 : Fin 495) from rfl))
    intro h
    exact code_adjacent_462
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨15,by omega⟩ : Fin 32) = (463 : Fin 495) from rfl))
    intro h
    exact code_adjacent_463
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨16,by omega⟩ : Fin 32) = (464 : Fin 495) from rfl))
    intro h
    exact code_adjacent_464
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨17,by omega⟩ : Fin 32) = (465 : Fin 495) from rfl))
    intro h
    exact code_adjacent_465
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨18,by omega⟩ : Fin 32) = (466 : Fin 495) from rfl))
    intro h
    exact code_adjacent_466
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨19,by omega⟩ : Fin 32) = (467 : Fin 495) from rfl))
    intro h
    exact code_adjacent_467
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨20,by omega⟩ : Fin 32) = (468 : Fin 495) from rfl))
    intro h
    exact code_adjacent_468
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨21,by omega⟩ : Fin 32) = (469 : Fin 495) from rfl))
    intro h
    exact code_adjacent_469
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨22,by omega⟩ : Fin 32) = (470 : Fin 495) from rfl))
    intro h
    exact code_adjacent_470
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨23,by omega⟩ : Fin 32) = (471 : Fin 495) from rfl))
    intro h
    exact code_adjacent_471
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨24,by omega⟩ : Fin 32) = (472 : Fin 495) from rfl))
    intro h
    exact code_adjacent_472
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨25,by omega⟩ : Fin 32) = (473 : Fin 495) from rfl))
    intro h
    exact code_adjacent_473
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨26,by omega⟩ : Fin 32) = (474 : Fin 495) from rfl))
    intro h
    exact code_adjacent_474
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨27,by omega⟩ : Fin 32) = (475 : Fin 495) from rfl))
    intro h
    exact code_adjacent_475
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨28,by omega⟩ : Fin 32) = (476 : Fin 495) from rfl))
    intro h
    exact code_adjacent_476
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨29,by omega⟩ : Fin 32) = (477 : Fin 495) from rfl))
    intro h
    exact code_adjacent_477
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨30,by omega⟩ : Fin 32) = (478 : Fin 495) from rfl))
    intro h
    exact code_adjacent_478
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨31,by omega⟩ : Fin 32) = (479 : Fin 495) from rfl))
    intro h
    exact code_adjacent_479

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock14

end

end

section

/-! ONE fixed proof block of the SAME original x495 orbit: rows480..494.
No fresh data, orbit search, capacity premise or full-class claim. Every
numerical command is independent per row; wrappers use explicit index transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock15
open CFSG.Certificates.Mathieu12 CFSGMathieuTwelvePresentationWords
open CFSGMathieuTwelveSelectedInvolutionOrbitData

def blockIndex (i : Fin 15) : Fin 495 := ⟨480+i.val,by omega⟩

private theorem row_image_480 (p : Fin 12) :
    (rows 480).val p = rowForward 480 p := by
  calc
    (rows 480).val p = rowPoint 480 p := (rowPoint_eq 480 p).symm
    _ = rowForward 480 p := by fin_cases p <;> decide +kernel

private theorem transition_check_480 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 480) (generatorPermutation s p) =
      generatorPermutation s (rowForward 480 p) := by
  decide +kernel

private theorem code_encoding_480 :
    code 480 = ∑ p : Fin 12, (rowForward 480 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_480 : code 480 < code 481 := by
  decide +kernel

private theorem row_image_481 (p : Fin 12) :
    (rows 481).val p = rowForward 481 p := by
  calc
    (rows 481).val p = rowPoint 481 p := (rowPoint_eq 481 p).symm
    _ = rowForward 481 p := by fin_cases p <;> decide +kernel

private theorem transition_check_481 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 481) (generatorPermutation s p) =
      generatorPermutation s (rowForward 481 p) := by
  decide +kernel

private theorem code_encoding_481 :
    code 481 = ∑ p : Fin 12, (rowForward 481 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_481 : code 481 < code 482 := by
  decide +kernel

private theorem row_image_482 (p : Fin 12) :
    (rows 482).val p = rowForward 482 p := by
  calc
    (rows 482).val p = rowPoint 482 p := (rowPoint_eq 482 p).symm
    _ = rowForward 482 p := by fin_cases p <;> decide +kernel

private theorem transition_check_482 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 482) (generatorPermutation s p) =
      generatorPermutation s (rowForward 482 p) := by
  decide +kernel

private theorem code_encoding_482 :
    code 482 = ∑ p : Fin 12, (rowForward 482 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_482 : code 482 < code 483 := by
  decide +kernel

private theorem row_image_483 (p : Fin 12) :
    (rows 483).val p = rowForward 483 p := by
  calc
    (rows 483).val p = rowPoint 483 p := (rowPoint_eq 483 p).symm
    _ = rowForward 483 p := by fin_cases p <;> decide +kernel

private theorem transition_check_483 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 483) (generatorPermutation s p) =
      generatorPermutation s (rowForward 483 p) := by
  decide +kernel

private theorem code_encoding_483 :
    code 483 = ∑ p : Fin 12, (rowForward 483 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_483 : code 483 < code 484 := by
  decide +kernel

private theorem row_image_484 (p : Fin 12) :
    (rows 484).val p = rowForward 484 p := by
  calc
    (rows 484).val p = rowPoint 484 p := (rowPoint_eq 484 p).symm
    _ = rowForward 484 p := by fin_cases p <;> decide +kernel

private theorem transition_check_484 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 484) (generatorPermutation s p) =
      generatorPermutation s (rowForward 484 p) := by
  decide +kernel

private theorem code_encoding_484 :
    code 484 = ∑ p : Fin 12, (rowForward 484 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_484 : code 484 < code 485 := by
  decide +kernel

private theorem row_image_485 (p : Fin 12) :
    (rows 485).val p = rowForward 485 p := by
  calc
    (rows 485).val p = rowPoint 485 p := (rowPoint_eq 485 p).symm
    _ = rowForward 485 p := by fin_cases p <;> decide +kernel

private theorem transition_check_485 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 485) (generatorPermutation s p) =
      generatorPermutation s (rowForward 485 p) := by
  decide +kernel

private theorem code_encoding_485 :
    code 485 = ∑ p : Fin 12, (rowForward 485 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_485 : code 485 < code 486 := by
  decide +kernel

private theorem row_image_486 (p : Fin 12) :
    (rows 486).val p = rowForward 486 p := by
  calc
    (rows 486).val p = rowPoint 486 p := (rowPoint_eq 486 p).symm
    _ = rowForward 486 p := by fin_cases p <;> decide +kernel

private theorem transition_check_486 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 486) (generatorPermutation s p) =
      generatorPermutation s (rowForward 486 p) := by
  decide +kernel

private theorem code_encoding_486 :
    code 486 = ∑ p : Fin 12, (rowForward 486 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_486 : code 486 < code 487 := by
  decide +kernel

private theorem row_image_487 (p : Fin 12) :
    (rows 487).val p = rowForward 487 p := by
  calc
    (rows 487).val p = rowPoint 487 p := (rowPoint_eq 487 p).symm
    _ = rowForward 487 p := by fin_cases p <;> decide +kernel

private theorem transition_check_487 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 487) (generatorPermutation s p) =
      generatorPermutation s (rowForward 487 p) := by
  decide +kernel

private theorem code_encoding_487 :
    code 487 = ∑ p : Fin 12, (rowForward 487 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_487 : code 487 < code 488 := by
  decide +kernel

private theorem row_image_488 (p : Fin 12) :
    (rows 488).val p = rowForward 488 p := by
  calc
    (rows 488).val p = rowPoint 488 p := (rowPoint_eq 488 p).symm
    _ = rowForward 488 p := by fin_cases p <;> decide +kernel

private theorem transition_check_488 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 488) (generatorPermutation s p) =
      generatorPermutation s (rowForward 488 p) := by
  decide +kernel

private theorem code_encoding_488 :
    code 488 = ∑ p : Fin 12, (rowForward 488 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_488 : code 488 < code 489 := by
  decide +kernel

private theorem row_image_489 (p : Fin 12) :
    (rows 489).val p = rowForward 489 p := by
  calc
    (rows 489).val p = rowPoint 489 p := (rowPoint_eq 489 p).symm
    _ = rowForward 489 p := by fin_cases p <;> decide +kernel

private theorem transition_check_489 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 489) (generatorPermutation s p) =
      generatorPermutation s (rowForward 489 p) := by
  decide +kernel

private theorem code_encoding_489 :
    code 489 = ∑ p : Fin 12, (rowForward 489 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_489 : code 489 < code 490 := by
  decide +kernel

private theorem row_image_490 (p : Fin 12) :
    (rows 490).val p = rowForward 490 p := by
  calc
    (rows 490).val p = rowPoint 490 p := (rowPoint_eq 490 p).symm
    _ = rowForward 490 p := by fin_cases p <;> decide +kernel

private theorem transition_check_490 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 490) (generatorPermutation s p) =
      generatorPermutation s (rowForward 490 p) := by
  decide +kernel

private theorem code_encoding_490 :
    code 490 = ∑ p : Fin 12, (rowForward 490 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_490 : code 490 < code 491 := by
  decide +kernel

private theorem row_image_491 (p : Fin 12) :
    (rows 491).val p = rowForward 491 p := by
  calc
    (rows 491).val p = rowPoint 491 p := (rowPoint_eq 491 p).symm
    _ = rowForward 491 p := by fin_cases p <;> decide +kernel

private theorem transition_check_491 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 491) (generatorPermutation s p) =
      generatorPermutation s (rowForward 491 p) := by
  decide +kernel

private theorem code_encoding_491 :
    code 491 = ∑ p : Fin 12, (rowForward 491 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_491 : code 491 < code 492 := by
  decide +kernel

private theorem row_image_492 (p : Fin 12) :
    (rows 492).val p = rowForward 492 p := by
  calc
    (rows 492).val p = rowPoint 492 p := (rowPoint_eq 492 p).symm
    _ = rowForward 492 p := by fin_cases p <;> decide +kernel

private theorem transition_check_492 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 492) (generatorPermutation s p) =
      generatorPermutation s (rowForward 492 p) := by
  decide +kernel

private theorem code_encoding_492 :
    code 492 = ∑ p : Fin 12, (rowForward 492 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_492 : code 492 < code 493 := by
  decide +kernel

private theorem row_image_493 (p : Fin 12) :
    (rows 493).val p = rowForward 493 p := by
  calc
    (rows 493).val p = rowPoint 493 p := (rowPoint_eq 493 p).symm
    _ = rowForward 493 p := by fin_cases p <;> decide +kernel

private theorem transition_check_493 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 493) (generatorPermutation s p) =
      generatorPermutation s (rowForward 493 p) := by
  decide +kernel

private theorem code_encoding_493 :
    code 493 = ∑ p : Fin 12, (rowForward 493 p).val * 2^(4*p.val) := by
  decide +kernel

private theorem code_adjacent_493 : code 493 < code 494 := by
  decide +kernel

private theorem row_image_494 (p : Fin 12) :
    (rows 494).val p = rowForward 494 p := by
  calc
    (rows 494).val p = rowPoint 494 p := (rowPoint_eq 494 p).symm
    _ = rowForward 494 p := by fin_cases p <;> decide +kernel

private theorem transition_check_494 : ∀ (s : Fin 4) (p : Fin 12),
    rowForward (nextIndex s 494) (generatorPermutation s p) =
      generatorPermutation s (rowForward 494 p) := by
  decide +kernel

private theorem code_encoding_494 :
    code 494 = ∑ p : Fin 12, (rowForward 494 p).val * 2^(4*p.val) := by
  decide +kernel

theorem row_image (i : Fin 15) (p : Fin 12) :
    (rows (blockIndex i)).val p = rowForward (blockIndex i) p := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨0,by omega⟩ : Fin 15) = (480 : Fin 495) from rfl))
      (row_image_480 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨1,by omega⟩ : Fin 15) = (481 : Fin 495) from rfl))
      (row_image_481 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨2,by omega⟩ : Fin 15) = (482 : Fin 495) from rfl))
      (row_image_482 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨3,by omega⟩ : Fin 15) = (483 : Fin 495) from rfl))
      (row_image_483 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨4,by omega⟩ : Fin 15) = (484 : Fin 495) from rfl))
      (row_image_484 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨5,by omega⟩ : Fin 15) = (485 : Fin 495) from rfl))
      (row_image_485 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨6,by omega⟩ : Fin 15) = (486 : Fin 495) from rfl))
      (row_image_486 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨7,by omega⟩ : Fin 15) = (487 : Fin 495) from rfl))
      (row_image_487 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨8,by omega⟩ : Fin 15) = (488 : Fin 495) from rfl))
      (row_image_488 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨9,by omega⟩ : Fin 15) = (489 : Fin 495) from rfl))
      (row_image_489 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨10,by omega⟩ : Fin 15) = (490 : Fin 495) from rfl))
      (row_image_490 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨11,by omega⟩ : Fin 15) = (491 : Fin 495) from rfl))
      (row_image_491 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨12,by omega⟩ : Fin 15) = (492 : Fin 495) from rfl))
      (row_image_492 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨13,by omega⟩ : Fin 15) = (493 : Fin 495) from rfl))
      (row_image_493 p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => (rows j).val p = rowForward j p)
        (show blockIndex (⟨14,by omega⟩ : Fin 15) = (494 : Fin 495) from rfl))
      (row_image_494 p)

theorem transition_check (s : Fin 4) (i : Fin 15) (p : Fin 12) :
    rowForward (nextIndex s (blockIndex i)) (generatorPermutation s p) =
      generatorPermutation s (rowForward (blockIndex i) p) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨0,by omega⟩ : Fin 15) = (480 : Fin 495) from rfl))
      (transition_check_480 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨1,by omega⟩ : Fin 15) = (481 : Fin 495) from rfl))
      (transition_check_481 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨2,by omega⟩ : Fin 15) = (482 : Fin 495) from rfl))
      (transition_check_482 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨3,by omega⟩ : Fin 15) = (483 : Fin 495) from rfl))
      (transition_check_483 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨4,by omega⟩ : Fin 15) = (484 : Fin 495) from rfl))
      (transition_check_484 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨5,by omega⟩ : Fin 15) = (485 : Fin 495) from rfl))
      (transition_check_485 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨6,by omega⟩ : Fin 15) = (486 : Fin 495) from rfl))
      (transition_check_486 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨7,by omega⟩ : Fin 15) = (487 : Fin 495) from rfl))
      (transition_check_487 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨8,by omega⟩ : Fin 15) = (488 : Fin 495) from rfl))
      (transition_check_488 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨9,by omega⟩ : Fin 15) = (489 : Fin 495) from rfl))
      (transition_check_489 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨10,by omega⟩ : Fin 15) = (490 : Fin 495) from rfl))
      (transition_check_490 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨11,by omega⟩ : Fin 15) = (491 : Fin 495) from rfl))
      (transition_check_491 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨12,by omega⟩ : Fin 15) = (492 : Fin 495) from rfl))
      (transition_check_492 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨13,by omega⟩ : Fin 15) = (493 : Fin 495) from rfl))
      (transition_check_493 s p)
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => rowForward (nextIndex s j) (generatorPermutation s p) = generatorPermutation s (rowForward j p))
        (show blockIndex (⟨14,by omega⟩ : Fin 15) = (494 : Fin 495) from rfl))
      (transition_check_494 s p)

theorem code_encoding (i : Fin 15) :
    code (blockIndex i) = ∑ p : Fin 12, (rowForward (blockIndex i) p).val * 2^(4*p.val) := by
  fin_cases i <;> dsimp only
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨0,by omega⟩ : Fin 15) = (480 : Fin 495) from rfl))
      code_encoding_480
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨1,by omega⟩ : Fin 15) = (481 : Fin 495) from rfl))
      code_encoding_481
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨2,by omega⟩ : Fin 15) = (482 : Fin 495) from rfl))
      code_encoding_482
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨3,by omega⟩ : Fin 15) = (483 : Fin 495) from rfl))
      code_encoding_483
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨4,by omega⟩ : Fin 15) = (484 : Fin 495) from rfl))
      code_encoding_484
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨5,by omega⟩ : Fin 15) = (485 : Fin 495) from rfl))
      code_encoding_485
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨6,by omega⟩ : Fin 15) = (486 : Fin 495) from rfl))
      code_encoding_486
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨7,by omega⟩ : Fin 15) = (487 : Fin 495) from rfl))
      code_encoding_487
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨8,by omega⟩ : Fin 15) = (488 : Fin 495) from rfl))
      code_encoding_488
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨9,by omega⟩ : Fin 15) = (489 : Fin 495) from rfl))
      code_encoding_489
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨10,by omega⟩ : Fin 15) = (490 : Fin 495) from rfl))
      code_encoding_490
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨11,by omega⟩ : Fin 15) = (491 : Fin 495) from rfl))
      code_encoding_491
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨12,by omega⟩ : Fin 15) = (492 : Fin 495) from rfl))
      code_encoding_492
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨13,by omega⟩ : Fin 15) = (493 : Fin 495) from rfl))
      code_encoding_493
  · exact Eq.mpr
      (congrArg (fun j : Fin 495 => code j = ∑ p : Fin 12, (rowForward j p).val * 2^(4*p.val))
        (show blockIndex (⟨14,by omega⟩ : Fin 15) = (494 : Fin 495) from rfl))
      code_encoding_494

theorem code_adjacent (i : Fin 15) :
    ∀ h : (blockIndex i).val+1 < 495,
      code (blockIndex i) < code ⟨(blockIndex i).val+1,h⟩ := by
  fin_cases i <;> dsimp only
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨0,by omega⟩ : Fin 15) = (480 : Fin 495) from rfl))
    intro h
    exact code_adjacent_480
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨1,by omega⟩ : Fin 15) = (481 : Fin 495) from rfl))
    intro h
    exact code_adjacent_481
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨2,by omega⟩ : Fin 15) = (482 : Fin 495) from rfl))
    intro h
    exact code_adjacent_482
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨3,by omega⟩ : Fin 15) = (483 : Fin 495) from rfl))
    intro h
    exact code_adjacent_483
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨4,by omega⟩ : Fin 15) = (484 : Fin 495) from rfl))
    intro h
    exact code_adjacent_484
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨5,by omega⟩ : Fin 15) = (485 : Fin 495) from rfl))
    intro h
    exact code_adjacent_485
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨6,by omega⟩ : Fin 15) = (486 : Fin 495) from rfl))
    intro h
    exact code_adjacent_486
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨7,by omega⟩ : Fin 15) = (487 : Fin 495) from rfl))
    intro h
    exact code_adjacent_487
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨8,by omega⟩ : Fin 15) = (488 : Fin 495) from rfl))
    intro h
    exact code_adjacent_488
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨9,by omega⟩ : Fin 15) = (489 : Fin 495) from rfl))
    intro h
    exact code_adjacent_489
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨10,by omega⟩ : Fin 15) = (490 : Fin 495) from rfl))
    intro h
    exact code_adjacent_490
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨11,by omega⟩ : Fin 15) = (491 : Fin 495) from rfl))
    intro h
    exact code_adjacent_491
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨12,by omega⟩ : Fin 15) = (492 : Fin 495) from rfl))
    intro h
    exact code_adjacent_492
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨13,by omega⟩ : Fin 15) = (493 : Fin 495) from rfl))
    intro h
    exact code_adjacent_493
  · apply Eq.mpr
      (congrArg (fun j : Fin 495 => ∀ h : j.val+1 < 495, code j < code ⟨j.val+1,h⟩)
        (show blockIndex (⟨14,by omega⟩ : Fin 15) = (494 : Fin 495) from rfl))
    intro h
    omega

end SymmetricSubgroupAsymptotics.CFSGMathieuTwelveSelectedInvolutionOrbitBlock15

end

end
