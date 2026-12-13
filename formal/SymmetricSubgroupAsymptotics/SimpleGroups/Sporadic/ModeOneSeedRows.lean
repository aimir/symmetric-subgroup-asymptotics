import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ModeOneSeedStream

/-! SOURCE ONLY. Row-wise semantic certificates for the actual decoder.
A concrete caller checks one String decomposition and bounded row identities.
No flattened n²-entry equality needs computational reduction. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ModeOneSeedRows
open ActualNativeModeOneMatrixEquivalence ModeOneSeedStream

def rowStream : List String → String
  | [] => ""
  | row :: rows => row ++ "\n" ++ rowStream rows

theorem entries_rowStream (rows : List String) :
    entries (rowStream rows).toList =
      (rows.map fun row => entries row.toList).flatten := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have hnewline : entries "\n".toList = [] := rfl
    simp only [rowStream, String.toList_append, entries_append, hnewline,
      List.append_nil, List.map_cons, List.flatten_cons, ih]

theorem expected_as_rows (n : ℕ) (hn : 0 < n) (rows : Array String) :
    expectedEntries n rows =
      (List.ofFn fun i : Fin n =>
        List.ofFn fun j : Fin n => nativeEntry rows i.val j.val).flatten := by
  unfold expectedEntries
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn,
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val :=
    Nat.mul_add_mod_of_lt j.isLt
  exact congrArg₂ (nativeEntry rows) hdiv hmod

theorem entries_of_rows (n : ℕ) (hn : 0 < n) (s header : String)
    (literalRows : Fin n → String) (oldRows : Array String)
    (hs : s = header ++ "\n" ++ rowStream (List.ofFn literalRows) ++ "")
    (hh : ∀ c ∈ header.toList, c ≠ '\n')
    (hrows : ∀ i : Fin n, entries (literalRows i).toList =
      List.ofFn fun j : Fin n => nativeEntry oldRows i.val j.val) :
    modeOneEntries s = expectedEntries n oldRows := by
  rw [parse_split s header (rowStream (List.ofFn literalRows)) "" hs hh]
  have hempty : entries "".toList = [] := rfl
  rw [hempty, List.append_nil, entries_rowStream, List.map_ofFn]
  change (List.ofFn (fun i : Fin n => entries (literalRows i).toList)).flatten =
    expectedEntries n oldRows
  rw [show (List.ofFn fun i : Fin n => entries (literalRows i).toList) =
      List.ofFn (fun i : Fin n => List.ofFn fun j : Fin n =>
        nativeEntry oldRows i.val j.val) from congrArg List.ofFn (funext hrows)]
  exact (expected_as_rows n hn oldRows).symm

theorem matrix_eq_of_rows (p n : ℕ) (hn : 0 < n) (s header : String)
    (literalRows : Fin n → String) (oldRows : Array String)
    (hs : s = header ++ "\n" ++ rowStream (List.ofFn literalRows) ++ "")
    (hh : ∀ c ∈ header.toList, c ≠ '\n')
    (hrows : ∀ i : Fin n, entries (literalRows i).toList =
      List.ofFn fun j : Fin n => nativeEntry oldRows i.val j.val) :
    CFSG.Blueprint.NativeSporadic.decode p n 1 s =
      CFSG.Models.MatrixData.matrix p n oldRows :=
  matrix_eq_of_entries p n s oldRows
    (entries_of_rows n hn s header literalRows oldRows hs hh hrows)
end SymmetricSubgroupAsymptotics.ModeOneSeedRows
