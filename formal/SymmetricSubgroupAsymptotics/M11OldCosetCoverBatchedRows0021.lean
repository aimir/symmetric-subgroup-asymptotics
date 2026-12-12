import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0094
import Mathlib.Tactic.FinCases

set_option maxRecDepth 4096

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
open FinitePresentationCosetLink
theorem row0672_letter3 : Link H generators (reps 672 ++ [(0, true)]) (reps 589) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link009786
theorem row0672_letter1 : Link H generators (reps 672 ++ [(0, false)]) (reps 589) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link009785
theorem row0672_letter4 : Link H generators (reps 672 ++ [(1, true)]) (reps 704) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link023012
theorem row0672_letter0 : Link H generators (reps 672 ++ [(1, false)]) (reps 708) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link013186
theorem row0672_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 672 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨589, row0672_letter1⟩
  · exact ⟨589, row0672_letter3⟩
  · exact ⟨708, row0672_letter0⟩
  · exact ⟨704, row0672_letter4⟩


open FinitePresentationCosetLink
theorem row0673_letter3 : Link H generators (reps 673 ++ [(0, true)]) (reps 592) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link009924
theorem row0673_letter1 : Link H generators (reps 673 ++ [(0, false)]) (reps 592) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link009923
theorem row0673_letter4 : Link H generators (reps 673 ++ [(1, true)]) (reps 667) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link022412
theorem row0673_letter0 : Link H generators (reps 673 ++ [(1, false)]) (reps 706) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link023134
theorem row0673_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 673 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨592, row0673_letter1⟩
  · exact ⟨592, row0673_letter3⟩
  · exact ⟨706, row0673_letter0⟩
  · exact ⟨667, row0673_letter4⟩


open FinitePresentationCosetLink
theorem row0674_letter3 : Link H generators (reps 674 ++ [(0, true)]) (reps 594) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link009957
theorem row0674_letter1 : Link H generators (reps 674 ++ [(0, false)]) (reps 594) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link009956
theorem row0674_letter4 : Link H generators (reps 674 ++ [(1, true)]) (reps 615) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link023803
theorem row0674_letter0 : Link H generators (reps 674 ++ [(1, false)]) (reps 624) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link023132
theorem row0674_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 674 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨594, row0674_letter1⟩
  · exact ⟨594, row0674_letter3⟩
  · exact ⟨624, row0674_letter0⟩
  · exact ⟨615, row0674_letter4⟩


open FinitePresentationCosetLink
theorem row0675_letter3 : Link H generators (reps 675 ++ [(0, true)]) (reps 599) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link010228
theorem row0675_letter1 : Link H generators (reps 675 ++ [(0, false)]) (reps 599) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link010227
theorem row0675_letter4 : Link H generators (reps 675 ++ [(1, true)]) (reps 709) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link013456
theorem row0675_letter0 : Link H generators (reps 675 ++ [(1, false)]) (reps 710) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link013459
theorem row0675_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 675 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨599, row0675_letter1⟩
  · exact ⟨599, row0675_letter3⟩
  · exact ⟨710, row0675_letter0⟩
  · exact ⟨709, row0675_letter4⟩


open FinitePresentationCosetLink
theorem row0676_letter3 : Link H generators (reps 676 ++ [(0, true)]) (reps 603) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link010287
theorem row0676_letter1 : Link H generators (reps 676 ++ [(0, false)]) (reps 603) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link010286
theorem row0676_letter4 : Link H generators (reps 676 ++ [(1, true)]) (reps 666) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link023044
theorem row0676_letter0 : Link H generators (reps 676 ++ [(1, false)]) (reps 699) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link023348
theorem row0676_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 676 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨603, row0676_letter1⟩
  · exact ⟨603, row0676_letter3⟩
  · exact ⟨699, row0676_letter0⟩
  · exact ⟨666, row0676_letter4⟩


open FinitePresentationCosetLink
theorem row0677_letter3 : Link H generators (reps 677 ++ [(0, true)]) (reps 634) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link010318
theorem row0677_letter1 : Link H generators (reps 677 ++ [(0, false)]) (reps 634) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link010327
theorem row0677_letter4 : Link H generators (reps 677 ++ [(1, true)]) (reps 691) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link020930
theorem row0677_letter0 : Link H generators (reps 677 ++ [(1, false)]) (reps 663) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link020113
theorem row0677_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 677 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨634, row0677_letter1⟩
  · exact ⟨634, row0677_letter3⟩
  · exact ⟨663, row0677_letter0⟩
  · exact ⟨691, row0677_letter4⟩


open FinitePresentationCosetLink
theorem row0678_letter3 : Link H generators (reps 678 ++ [(0, true)]) (reps 604) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link010339
theorem row0678_letter1 : Link H generators (reps 678 ++ [(0, false)]) (reps 604) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link010338
theorem row0678_letter4 : Link H generators (reps 678 ++ [(1, true)]) (reps 670) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link023883
theorem row0678_letter0 : Link H generators (reps 678 ++ [(1, false)]) (reps 668) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link023821
theorem row0678_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 678 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨604, row0678_letter1⟩
  · exact ⟨604, row0678_letter3⟩
  · exact ⟨668, row0678_letter0⟩
  · exact ⟨670, row0678_letter4⟩


open FinitePresentationCosetLink
theorem row0679_letter3 : Link H generators (reps 679 ++ [(0, true)]) (reps 605) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link010346
theorem row0679_letter1 : Link H generators (reps 679 ++ [(0, false)]) (reps 605) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link010345
theorem row0679_letter4 : Link H generators (reps 679 ++ [(1, true)]) (reps 680) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link010350
theorem row0679_letter0 : Link H generators (reps 679 ++ [(1, false)]) (reps 711) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link013489
theorem row0679_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 679 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨605, row0679_letter1⟩
  · exact ⟨605, row0679_letter3⟩
  · exact ⟨711, row0679_letter0⟩
  · exact ⟨680, row0679_letter4⟩


open FinitePresentationCosetLink
theorem row0680_letter3 : Link H generators (reps 680 ++ [(0, true)]) (reps 630) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link010381
theorem row0680_letter1 : Link H generators (reps 680 ++ [(0, false)]) (reps 630) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link010419
theorem row0680_letter4 : Link H generators (reps 680 ++ [(1, true)]) (reps 712) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link013504
theorem row0680_letter0 : Link H generators (reps 680 ++ [(1, false)]) (reps 679) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link010352
theorem row0680_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 680 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨630, row0680_letter1⟩
  · exact ⟨630, row0680_letter3⟩
  · exact ⟨679, row0680_letter0⟩
  · exact ⟨712, row0680_letter4⟩


open FinitePresentationCosetLink
theorem row0681_letter3 : Link H generators (reps 681 ++ [(0, true)]) (reps 608) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link010553
theorem row0681_letter1 : Link H generators (reps 681 ++ [(0, false)]) (reps 608) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link010552
theorem row0681_letter4 : Link H generators (reps 681 ++ [(1, true)]) (reps 708) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link023627
theorem row0681_letter0 : Link H generators (reps 681 ++ [(1, false)]) (reps 704) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link023174
theorem row0681_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 681 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨608, row0681_letter1⟩
  · exact ⟨608, row0681_letter3⟩
  · exact ⟨704, row0681_letter0⟩
  · exact ⟨708, row0681_letter4⟩


open FinitePresentationCosetLink
theorem row0682_letter3 : Link H generators (reps 682 ++ [(0, true)]) (reps 611) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link010564
theorem row0682_letter1 : Link H generators (reps 682 ++ [(0, false)]) (reps 611) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link010563
theorem row0682_letter4 : Link H generators (reps 682 ++ [(1, true)]) (reps 713) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link013593
theorem row0682_letter0 : Link H generators (reps 682 ++ [(1, false)]) (reps 714) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link013596
theorem row0682_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 682 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨611, row0682_letter1⟩
  · exact ⟨611, row0682_letter3⟩
  · exact ⟨714, row0682_letter0⟩
  · exact ⟨713, row0682_letter4⟩


open FinitePresentationCosetLink
theorem row0683_letter3 : Link H generators (reps 683 ++ [(0, true)]) (reps 643) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link023687
theorem row0683_letter1 : Link H generators (reps 683 ++ [(0, false)]) (reps 643) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link023490
theorem row0683_letter4 : Link H generators (reps 683 ++ [(1, true)]) (reps 671) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link010732
theorem row0683_letter0 : Link H generators (reps 683 ++ [(1, false)]) (reps 656) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link023594
theorem row0683_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 683 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨643, row0683_letter1⟩
  · exact ⟨643, row0683_letter3⟩
  · exact ⟨656, row0683_letter0⟩
  · exact ⟨671, row0683_letter4⟩


open FinitePresentationCosetLink
theorem row0684_letter3 : Link H generators (reps 684 ++ [(0, true)]) (reps 618) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link023899
theorem row0684_letter1 : Link H generators (reps 684 ++ [(0, false)]) (reps 618) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link023993
theorem row0684_letter4 : Link H generators (reps 684 ++ [(1, true)]) (reps 624) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link023938
theorem row0684_letter0 : Link H generators (reps 684 ++ [(1, false)]) (reps 615) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link010738
theorem row0684_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 684 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨618, row0684_letter1⟩
  · exact ⟨618, row0684_letter3⟩
  · exact ⟨615, row0684_letter0⟩
  · exact ⟨624, row0684_letter4⟩


open FinitePresentationCosetLink
theorem row0685_letter3 : Link H generators (reps 685 ++ [(0, true)]) (reps 707) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link022203
theorem row0685_letter1 : Link H generators (reps 685 ++ [(0, false)]) (reps 707) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link022218
theorem row0685_letter4 : Link H generators (reps 685 ++ [(1, true)]) (reps 616) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link010839
theorem row0685_letter0 : Link H generators (reps 685 ++ [(1, false)]) (reps 686) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link010840
theorem row0685_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 685 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨707, row0685_letter1⟩
  · exact ⟨707, row0685_letter3⟩
  · exact ⟨686, row0685_letter0⟩
  · exact ⟨616, row0685_letter4⟩


open FinitePresentationCosetLink
theorem row0686_letter3 : Link H generators (reps 686 ++ [(0, true)]) (reps 626) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link022206
theorem row0686_letter1 : Link H generators (reps 686 ++ [(0, false)]) (reps 626) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link022205
theorem row0686_letter4 : Link H generators (reps 686 ++ [(1, true)]) (reps 685) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link010842
theorem row0686_letter0 : Link H generators (reps 686 ++ [(1, false)]) (reps 669) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link021541
theorem row0686_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 686 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨626, row0686_letter1⟩
  · exact ⟨626, row0686_letter3⟩
  · exact ⟨669, row0686_letter0⟩
  · exact ⟨685, row0686_letter4⟩


open FinitePresentationCosetLink
theorem row0687_letter3 : Link H generators (reps 687 ++ [(0, true)]) (reps 623) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link011299
theorem row0687_letter1 : Link H generators (reps 687 ++ [(0, false)]) (reps 623) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link011298
theorem row0687_letter4 : Link H generators (reps 687 ++ [(1, true)]) (reps 715) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link014010
theorem row0687_letter0 : Link H generators (reps 687 ++ [(1, false)]) (reps 716) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link014013
theorem row0687_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 687 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨623, row0687_letter1⟩
  · exact ⟨623, row0687_letter3⟩
  · exact ⟨716, row0687_letter0⟩
  · exact ⟨715, row0687_letter4⟩


open FinitePresentationCosetLink
theorem row0688_letter3 : Link H generators (reps 688 ++ [(0, true)]) (reps 627) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link011354
theorem row0688_letter1 : Link H generators (reps 688 ++ [(0, false)]) (reps 627) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link011353
theorem row0688_letter4 : Link H generators (reps 688 ++ [(1, true)]) (reps 656) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link023379
theorem row0688_letter0 : Link H generators (reps 688 ++ [(1, false)]) (reps 671) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link021947
theorem row0688_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 688 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨627, row0688_letter1⟩
  · exact ⟨627, row0688_letter3⟩
  · exact ⟨671, row0688_letter0⟩
  · exact ⟨656, row0688_letter4⟩


open FinitePresentationCosetLink
theorem row0689_letter3 : Link H generators (reps 689 ++ [(0, true)]) (reps 629) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link011432
theorem row0689_letter1 : Link H generators (reps 689 ++ [(0, false)]) (reps 629) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link011431
theorem row0689_letter4 : Link H generators (reps 689 ++ [(1, true)]) (reps 697) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link011870
theorem row0689_letter0 : Link H generators (reps 689 ++ [(1, false)]) (reps 694) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link024139
theorem row0689_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 689 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨629, row0689_letter1⟩
  · exact ⟨629, row0689_letter3⟩
  · exact ⟨694, row0689_letter0⟩
  · exact ⟨697, row0689_letter4⟩


open FinitePresentationCosetLink
theorem row0690_letter3 : Link H generators (reps 690 ++ [(0, true)]) (reps 631) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link011443
theorem row0690_letter1 : Link H generators (reps 690 ++ [(0, false)]) (reps 631) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link011442
theorem row0690_letter4 : Link H generators (reps 690 ++ [(1, true)]) (reps 702) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link023979
theorem row0690_letter0 : Link H generators (reps 690 ++ [(1, false)]) (reps 657) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link023860
theorem row0690_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 690 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨631, row0690_letter1⟩
  · exact ⟨631, row0690_letter3⟩
  · exact ⟨657, row0690_letter0⟩
  · exact ⟨702, row0690_letter4⟩


open FinitePresentationCosetLink
theorem row0691_letter3 : Link H generators (reps 691 ++ [(0, true)]) (reps 632) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link011450
theorem row0691_letter1 : Link H generators (reps 691 ++ [(0, false)]) (reps 632) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link011449
theorem row0691_letter4 : Link H generators (reps 691 ++ [(1, true)]) (reps 692) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link011627
theorem row0691_letter0 : Link H generators (reps 691 ++ [(1, false)]) (reps 677) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link020923
theorem row0691_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 691 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨632, row0691_letter1⟩
  · exact ⟨632, row0691_letter3⟩
  · exact ⟨677, row0691_letter0⟩
  · exact ⟨692, row0691_letter4⟩


open FinitePresentationCosetLink
theorem row0692_letter3 : Link H generators (reps 692 ++ [(0, true)]) (reps 709) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link023661
theorem row0692_letter1 : Link H generators (reps 692 ++ [(0, false)]) (reps 709) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link023848
theorem row0692_letter4 : Link H generators (reps 692 ++ [(1, true)]) (reps 663) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link020928
theorem row0692_letter0 : Link H generators (reps 692 ++ [(1, false)]) (reps 691) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link011624
theorem row0692_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 692 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨709, row0692_letter1⟩
  · exact ⟨709, row0692_letter3⟩
  · exact ⟨691, row0692_letter0⟩
  · exact ⟨663, row0692_letter4⟩


open FinitePresentationCosetLink
theorem row0693_letter3 : Link H generators (reps 693 ++ [(0, true)]) (reps 633) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link011678
theorem row0693_letter1 : Link H generators (reps 693 ++ [(0, false)]) (reps 633) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link011677
theorem row0693_letter4 : Link H generators (reps 693 ++ [(1, true)]) (reps 718) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link014311
theorem row0693_letter0 : Link H generators (reps 693 ++ [(1, false)]) (reps 700) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link024109
theorem row0693_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 693 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨633, row0693_letter1⟩
  · exact ⟨633, row0693_letter3⟩
  · exact ⟨700, row0693_letter0⟩
  · exact ⟨718, row0693_letter4⟩


open FinitePresentationCosetLink
theorem row0694_letter3 : Link H generators (reps 694 ++ [(0, true)]) (reps 635) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link011685
theorem row0694_letter1 : Link H generators (reps 694 ++ [(0, false)]) (reps 635) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link011684
theorem row0694_letter4 : Link H generators (reps 694 ++ [(1, true)]) (reps 689) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link024132
theorem row0694_letter0 : Link H generators (reps 694 ++ [(1, false)]) (reps 707) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link024136
theorem row0694_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 694 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨635, row0694_letter1⟩
  · exact ⟨635, row0694_letter3⟩
  · exact ⟨707, row0694_letter0⟩
  · exact ⟨689, row0694_letter4⟩


open FinitePresentationCosetLink
theorem row0695_letter3 : Link H generators (reps 695 ++ [(0, true)]) (reps 636) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link011735
theorem row0695_letter1 : Link H generators (reps 695 ++ [(0, false)]) (reps 636) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link011734
theorem row0695_letter4 : Link H generators (reps 695 ++ [(1, true)]) (reps 699) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link023027
theorem row0695_letter0 : Link H generators (reps 695 ++ [(1, false)]) (reps 666) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link023025
theorem row0695_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 695 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨636, row0695_letter1⟩
  · exact ⟨636, row0695_letter3⟩
  · exact ⟨666, row0695_letter0⟩
  · exact ⟨699, row0695_letter4⟩


open FinitePresentationCosetLink
theorem row0696_letter3 : Link H generators (reps 696 ++ [(0, true)]) (reps 640) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link011794
theorem row0696_letter1 : Link H generators (reps 696 ++ [(0, false)]) (reps 640) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link011793
theorem row0696_letter4 : Link H generators (reps 696 ++ [(1, true)]) (reps 714) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link024043
theorem row0696_letter0 : Link H generators (reps 696 ++ [(1, false)]) (reps 713) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link024041
theorem row0696_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 696 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨640, row0696_letter1⟩
  · exact ⟨640, row0696_letter3⟩
  · exact ⟨713, row0696_letter0⟩
  · exact ⟨714, row0696_letter4⟩


open FinitePresentationCosetLink
theorem row0697_letter3 : Link H generators (reps 697 ++ [(0, true)]) (reps 658) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link023675
theorem row0697_letter1 : Link H generators (reps 697 ++ [(0, false)]) (reps 658) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link023474
theorem row0697_letter4 : Link H generators (reps 697 ++ [(1, true)]) (reps 707) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link013002
theorem row0697_letter0 : Link H generators (reps 697 ++ [(1, false)]) (reps 689) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link011867
theorem row0697_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 697 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨658, row0697_letter1⟩
  · exact ⟨658, row0697_letter3⟩
  · exact ⟨689, row0697_letter0⟩
  · exact ⟨707, row0697_letter4⟩


open FinitePresentationCosetLink
theorem row0698_letter3 : Link H generators (reps 698 ++ [(0, true)]) (reps 644) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link011911
theorem row0698_letter1 : Link H generators (reps 698 ++ [(0, false)]) (reps 644) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link011910
theorem row0698_letter4 : Link H generators (reps 698 ++ [(1, true)]) (reps 710) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link022183
theorem row0698_letter0 : Link H generators (reps 698 ++ [(1, false)]) (reps 709) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link022186
theorem row0698_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 698 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨644, row0698_letter1⟩
  · exact ⟨644, row0698_letter3⟩
  · exact ⟨709, row0698_letter0⟩
  · exact ⟨710, row0698_letter4⟩


open FinitePresentationCosetLink
theorem row0699_letter3 : Link H generators (reps 699 ++ [(0, true)]) (reps 647) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link011922
theorem row0699_letter1 : Link H generators (reps 699 ++ [(0, false)]) (reps 647) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link011921
theorem row0699_letter4 : Link H generators (reps 699 ++ [(1, true)]) (reps 676) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link023346
theorem row0699_letter0 : Link H generators (reps 699 ++ [(1, false)]) (reps 695) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link022676
theorem row0699_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 699 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨647, row0699_letter1⟩
  · exact ⟨647, row0699_letter3⟩
  · exact ⟨695, row0699_letter0⟩
  · exact ⟨676, row0699_letter4⟩


open FinitePresentationCosetLink
theorem row0700_letter3 : Link H generators (reps 700 ++ [(0, true)]) (reps 648) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link011970
theorem row0700_letter1 : Link H generators (reps 700 ++ [(0, false)]) (reps 648) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link011969
theorem row0700_letter4 : Link H generators (reps 700 ++ [(1, true)]) (reps 693) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link024080
theorem row0700_letter0 : Link H generators (reps 700 ++ [(1, false)]) (reps 719) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link024075
theorem row0700_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 700 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨648, row0700_letter1⟩
  · exact ⟨648, row0700_letter3⟩
  · exact ⟨719, row0700_letter0⟩
  · exact ⟨693, row0700_letter4⟩


open FinitePresentationCosetLink
theorem row0701_letter3 : Link H generators (reps 701 ++ [(0, true)]) (reps 703) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link012339
theorem row0701_letter1 : Link H generators (reps 701 ++ [(0, false)]) (reps 703) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link012345
theorem row0701_letter4 : Link H generators (reps 701 ++ [(1, true)]) (reps 657) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link012325
theorem row0701_letter0 : Link H generators (reps 701 ++ [(1, false)]) (reps 702) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link012326
theorem row0701_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 701 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨703, row0701_letter1⟩
  · exact ⟨703, row0701_letter3⟩
  · exact ⟨702, row0701_letter0⟩
  · exact ⟨657, row0701_letter4⟩


open FinitePresentationCosetLink
theorem row0702_letter3 : Link H generators (reps 702 ++ [(0, true)]) (reps 718) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link024051
theorem row0702_letter1 : Link H generators (reps 702 ++ [(0, false)]) (reps 718) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link024048
theorem row0702_letter4 : Link H generators (reps 702 ++ [(1, true)]) (reps 701) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link012328
theorem row0702_letter0 : Link H generators (reps 702 ++ [(1, false)]) (reps 690) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link023980
theorem row0702_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 702 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨718, row0702_letter1⟩
  · exact ⟨718, row0702_letter3⟩
  · exact ⟨690, row0702_letter0⟩
  · exact ⟨701, row0702_letter4⟩


open FinitePresentationCosetLink
theorem row0703_letter3 : Link H generators (reps 703 ++ [(0, true)]) (reps 701) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link012342
theorem row0703_letter1 : Link H generators (reps 703 ++ [(0, false)]) (reps 701) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link012341
theorem row0703_letter4 : Link H generators (reps 703 ++ [(1, true)]) (reps 668) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link012373
theorem row0703_letter0 : Link H generators (reps 703 ++ [(1, false)]) (reps 670) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link023992
theorem row0703_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 703 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨701, row0703_letter1⟩
  · exact ⟨701, row0703_letter3⟩
  · exact ⟨670, row0703_letter0⟩
  · exact ⟨668, row0703_letter4⟩


end SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
