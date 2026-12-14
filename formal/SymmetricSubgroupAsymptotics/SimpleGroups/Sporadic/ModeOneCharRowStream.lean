import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ModeOneSeedRows
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ModeOneCharRowStream
def chars : List (List Char) → List Char
  | [] => []
  | row :: rows => row ++ ['\n'] ++ chars rows

theorem ofList_chars (rows : List (List Char)) :
    String.ofList (chars rows) = ModeOneSeedRows.rowStream (rows.map String.ofList) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [chars, List.map_cons, ModeOneSeedRows.rowStream, String.ofList_append, ih]

theorem seed_eq (seed header : String) (rows : List String)
    (cs ch : List Char) (cr : List (List Char))
    (hs : seed = String.ofList cs) (hh : header = String.ofList ch)
    (hr : rows = cr.map String.ofList)
    (hc : cs = ch ++ ['\n'] ++ chars cr) :
    seed = header ++ "\n" ++ ModeOneSeedRows.rowStream rows ++ "" := by
  rw [String.append_empty, hs, hh, hr, hc]
  simp only [String.ofList_append, ofList_chars]
end SymmetricSubgroupAsymptotics.ModeOneCharRowStream
