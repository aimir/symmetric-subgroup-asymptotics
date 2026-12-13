import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ActualNativeModeOneMatrixEquivalence

/-! SOURCE ONLY. Parse a bounded piece while leaving the remaining literal
opaque. Concrete callers must prove their exact String decomposition; these
lemmas neither replace the native decoder nor assume any data identity. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ModeOneSeedStream
open CFSG.Blueprint.NativeSporadic
open ActualNativeModeOneMatrixEquivalence

def entries (cs : List Char) : List ℕ :=
  (cs.filter fun c => !asciiWhitespace c).map fun c =>
    if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat else 0

theorem entries_append (a b : List Char) :
    entries (a ++ b) = entries a ++ entries b := by
  simp only [entries, List.filter_append, List.map_append]

theorem skip_header (header tail : List Char)
    (h : ∀ c ∈ header, c ≠ '\n') :
    (header ++ '\n' :: tail).dropWhile (· != '\n') = '\n' :: tail := by
  revert h
  induction header with
  | nil => intro h; simp
  | cons c cs ih =>
    intro h
    have hc : c ≠ '\n' := h c (by simp)
    have hs : ∀ d ∈ cs, d ≠ '\n' := by
      intro d hd
      exact h d (by simp [hd])
    simpa [List.dropWhile, hc] using ih hs

theorem parse_split (s header piece tail : String)
    (hs : s = header ++ "\n" ++ piece ++ tail)
    (hh : ∀ c ∈ header.toList, c ≠ '\n') :
    modeOneEntries s = entries piece.toList ++ entries tail.toList := by
  subst s
  unfold modeOneEntries
  rw [show ((header ++ "\n" ++ piece ++ tail).toList) =
      header.toList ++ '\n' :: (piece.toList ++ tail.toList) by
        simp only [String.toList_append, List.append_assoc]
        rfl]
  rw [skip_header _ _ hh]
  change entries (piece.toList ++ tail.toList) = _
  exact entries_append _ _

theorem parse_prefix (s header piece tail : String) (n : ℕ)
    (hs : s = header ++ "\n" ++ piece ++ tail)
    (hh : ∀ c ∈ header.toList, c ≠ '\n')
    (hn : (entries piece.toList).length = n) :
    (modeOneEntries s).take n = entries piece.toList := by
  rw [parse_split s header piece tail hs hh, ← hn]
  exact List.take_left
end SymmetricSubgroupAsymptotics.ModeOneSeedStream
