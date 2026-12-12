import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0094
import Mathlib.Tactic.FinCases

set_option maxRecDepth 4096

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
open FinitePresentationCosetLink
theorem row0096_letter3 : Link H generators (reps 96 ++ [(0, true)]) (reps 52) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000828
theorem row0096_letter1 : Link H generators (reps 96 ++ [(0, false)]) (reps 52) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000827
theorem row0096_letter4 : Link H generators (reps 96 ++ [(1, true)]) (reps 139) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link001389
theorem row0096_letter0 : Link H generators (reps 96 ++ [(1, false)]) (reps 140) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link001392
theorem row0096_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 96 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨52, row0096_letter1⟩
  · exact ⟨52, row0096_letter3⟩
  · exact ⟨140, row0096_letter0⟩
  · exact ⟨139, row0096_letter4⟩


open FinitePresentationCosetLink
theorem row0097_letter3 : Link H generators (reps 97 ++ [(0, true)]) (reps 53) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000835
theorem row0097_letter1 : Link H generators (reps 97 ++ [(0, false)]) (reps 53) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000834
theorem row0097_letter4 : Link H generators (reps 97 ++ [(1, true)]) (reps 142) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001408
theorem row0097_letter0 : Link H generators (reps 97 ++ [(1, false)]) (reps 143) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001411
theorem row0097_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 97 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨53, row0097_letter1⟩
  · exact ⟨53, row0097_letter3⟩
  · exact ⟨143, row0097_letter0⟩
  · exact ⟨142, row0097_letter4⟩


open FinitePresentationCosetLink
theorem row0098_letter3 : Link H generators (reps 98 ++ [(0, true)]) (reps 54) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000842
theorem row0098_letter1 : Link H generators (reps 98 ++ [(0, false)]) (reps 54) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000841
theorem row0098_letter4 : Link H generators (reps 98 ++ [(1, true)]) (reps 144) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001414
theorem row0098_letter0 : Link H generators (reps 98 ++ [(1, false)]) (reps 146) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001430
theorem row0098_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 98 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨54, row0098_letter1⟩
  · exact ⟨54, row0098_letter3⟩
  · exact ⟨146, row0098_letter0⟩
  · exact ⟨144, row0098_letter4⟩


open FinitePresentationCosetLink
theorem row0099_letter3 : Link H generators (reps 99 ++ [(0, true)]) (reps 55) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000849
theorem row0099_letter1 : Link H generators (reps 99 ++ [(0, false)]) (reps 55) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000848
theorem row0099_letter4 : Link H generators (reps 99 ++ [(1, true)]) (reps 132) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001280
theorem row0099_letter0 : Link H generators (reps 99 ++ [(1, false)]) (reps 131) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001267
theorem row0099_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 99 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨55, row0099_letter1⟩
  · exact ⟨55, row0099_letter3⟩
  · exact ⟨131, row0099_letter0⟩
  · exact ⟨132, row0099_letter4⟩


open FinitePresentationCosetLink
theorem row0100_letter3 : Link H generators (reps 100 ++ [(0, true)]) (reps 56) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000856
theorem row0100_letter1 : Link H generators (reps 100 ++ [(0, false)]) (reps 56) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000855
theorem row0100_letter4 : Link H generators (reps 100 ++ [(1, true)]) (reps 109) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link020227
theorem row0100_letter0 : Link H generators (reps 100 ++ [(1, false)]) (reps 148) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001446
theorem row0100_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 100 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨56, row0100_letter1⟩
  · exact ⟨56, row0100_letter3⟩
  · exact ⟨148, row0100_letter0⟩
  · exact ⟨109, row0100_letter4⟩


open FinitePresentationCosetLink
theorem row0101_letter3 : Link H generators (reps 101 ++ [(0, true)]) (reps 57) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000863
theorem row0101_letter1 : Link H generators (reps 101 ++ [(0, false)]) (reps 57) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link000862
theorem row0101_letter4 : Link H generators (reps 101 ++ [(1, true)]) (reps 150) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link001460
theorem row0101_letter0 : Link H generators (reps 101 ++ [(1, false)]) (reps 151) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link001463
theorem row0101_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 101 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨57, row0101_letter1⟩
  · exact ⟨57, row0101_letter3⟩
  · exact ⟨151, row0101_letter0⟩
  · exact ⟨150, row0101_letter4⟩


open FinitePresentationCosetLink
theorem row0102_letter3 : Link H generators (reps 102 ++ [(0, true)]) (reps 58) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000870
theorem row0102_letter1 : Link H generators (reps 102 ++ [(0, false)]) (reps 58) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000869
theorem row0102_letter4 : Link H generators (reps 102 ++ [(1, true)]) (reps 153) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001479
theorem row0102_letter0 : Link H generators (reps 102 ++ [(1, false)]) (reps 155) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001519
theorem row0102_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 102 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨58, row0102_letter1⟩
  · exact ⟨58, row0102_letter3⟩
  · exact ⟨155, row0102_letter0⟩
  · exact ⟨153, row0102_letter4⟩


open FinitePresentationCosetLink
theorem row0103_letter3 : Link H generators (reps 103 ++ [(0, true)]) (reps 59) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000877
theorem row0103_letter1 : Link H generators (reps 103 ++ [(0, false)]) (reps 59) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000876
theorem row0103_letter4 : Link H generators (reps 103 ++ [(1, true)]) (reps 113) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001054
theorem row0103_letter0 : Link H generators (reps 103 ++ [(1, false)]) (reps 112) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001041
theorem row0103_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 103 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨59, row0103_letter1⟩
  · exact ⟨59, row0103_letter3⟩
  · exact ⟨112, row0103_letter0⟩
  · exact ⟨113, row0103_letter4⟩


open FinitePresentationCosetLink
theorem row0104_letter3 : Link H generators (reps 104 ++ [(0, true)]) (reps 60) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000884
theorem row0104_letter1 : Link H generators (reps 104 ++ [(0, false)]) (reps 60) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000883
theorem row0104_letter4 : Link H generators (reps 104 ++ [(1, true)]) (reps 157) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link001535
theorem row0104_letter0 : Link H generators (reps 104 ++ [(1, false)]) (reps 158) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link001538
theorem row0104_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 104 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨60, row0104_letter1⟩
  · exact ⟨60, row0104_letter3⟩
  · exact ⟨158, row0104_letter0⟩
  · exact ⟨157, row0104_letter4⟩


open FinitePresentationCosetLink
theorem row0105_letter3 : Link H generators (reps 105 ++ [(0, true)]) (reps 62) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000891
theorem row0105_letter1 : Link H generators (reps 105 ++ [(0, false)]) (reps 62) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000890
theorem row0105_letter4 : Link H generators (reps 105 ++ [(1, true)]) (reps 159) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001541
theorem row0105_letter0 : Link H generators (reps 105 ++ [(1, false)]) (reps 107) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000902
theorem row0105_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 105 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨62, row0105_letter1⟩
  · exact ⟨62, row0105_letter3⟩
  · exact ⟨107, row0105_letter0⟩
  · exact ⟨159, row0105_letter4⟩


open FinitePresentationCosetLink
theorem row0106_letter3 : Link H generators (reps 106 ++ [(0, true)]) (reps 64) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000898
theorem row0106_letter1 : Link H generators (reps 106 ++ [(0, false)]) (reps 64) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000897
theorem row0106_letter4 : Link H generators (reps 106 ++ [(1, true)]) (reps 163) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001603
theorem row0106_letter0 : Link H generators (reps 106 ++ [(1, false)]) (reps 164) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001606
theorem row0106_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 106 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨64, row0106_letter1⟩
  · exact ⟨64, row0106_letter3⟩
  · exact ⟨164, row0106_letter0⟩
  · exact ⟨163, row0106_letter4⟩


open FinitePresentationCosetLink
theorem row0107_letter3 : Link H generators (reps 107 ++ [(0, true)]) (reps 77) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link000938
theorem row0107_letter1 : Link H generators (reps 107 ++ [(0, false)]) (reps 77) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link000975
theorem row0107_letter4 : Link H generators (reps 107 ++ [(1, true)]) (reps 105) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000904
theorem row0107_letter0 : Link H generators (reps 107 ++ [(1, false)]) (reps 162) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link001602
theorem row0107_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 107 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨77, row0107_letter1⟩
  · exact ⟨77, row0107_letter3⟩
  · exact ⟨162, row0107_letter0⟩
  · exact ⟨105, row0107_letter4⟩


open FinitePresentationCosetLink
theorem row0108_letter3 : Link H generators (reps 108 ++ [(0, true)]) (reps 65) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000982
theorem row0108_letter1 : Link H generators (reps 108 ++ [(0, false)]) (reps 65) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000981
theorem row0108_letter4 : Link H generators (reps 108 ++ [(1, true)]) (reps 166) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001622
theorem row0108_letter0 : Link H generators (reps 108 ++ [(1, false)]) (reps 167) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001625
theorem row0108_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 108 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨65, row0108_letter1⟩
  · exact ⟨65, row0108_letter3⟩
  · exact ⟨167, row0108_letter0⟩
  · exact ⟨166, row0108_letter4⟩


open FinitePresentationCosetLink
theorem row0109_letter3 : Link H generators (reps 109 ++ [(0, true)]) (reps 66) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000989
theorem row0109_letter1 : Link H generators (reps 109 ++ [(0, false)]) (reps 66) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link000988
theorem row0109_letter4 : Link H generators (reps 109 ++ [(1, true)]) (reps 149) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link020043
theorem row0109_letter0 : Link H generators (reps 109 ++ [(1, false)]) (reps 100) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link020416
theorem row0109_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 109 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨66, row0109_letter1⟩
  · exact ⟨66, row0109_letter3⟩
  · exact ⟨100, row0109_letter0⟩
  · exact ⟨149, row0109_letter4⟩


open FinitePresentationCosetLink
theorem row0110_letter3 : Link H generators (reps 110 ++ [(0, true)]) (reps 67) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000996
theorem row0110_letter1 : Link H generators (reps 110 ++ [(0, false)]) (reps 67) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000995
theorem row0110_letter4 : Link H generators (reps 110 ++ [(1, true)]) (reps 169) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001651
theorem row0110_letter0 : Link H generators (reps 110 ++ [(1, false)]) (reps 170) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001654
theorem row0110_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 110 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨67, row0110_letter1⟩
  · exact ⟨67, row0110_letter3⟩
  · exact ⟨170, row0110_letter0⟩
  · exact ⟨169, row0110_letter4⟩


open FinitePresentationCosetLink
theorem row0111_letter3 : Link H generators (reps 111 ++ [(0, true)]) (reps 68) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link001003
theorem row0111_letter1 : Link H generators (reps 111 ++ [(0, false)]) (reps 68) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link001002
theorem row0111_letter4 : Link H generators (reps 111 ++ [(1, true)]) (reps 112) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001007
theorem row0111_letter0 : Link H generators (reps 111 ++ [(1, false)]) (reps 113) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001042
theorem row0111_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 111 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨68, row0111_letter1⟩
  · exact ⟨68, row0111_letter3⟩
  · exact ⟨113, row0111_letter0⟩
  · exact ⟨112, row0111_letter4⟩


open FinitePresentationCosetLink
theorem row0112_letter3 : Link H generators (reps 112 ++ [(0, true)]) (reps 172) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link001670
theorem row0112_letter1 : Link H generators (reps 112 ++ [(0, false)]) (reps 172) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link001676
theorem row0112_letter4 : Link H generators (reps 112 ++ [(1, true)]) (reps 103) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link001038
theorem row0112_letter0 : Link H generators (reps 112 ++ [(1, false)]) (reps 111) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link001009
theorem row0112_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 112 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨172, row0112_letter1⟩
  · exact ⟨172, row0112_letter3⟩
  · exact ⟨111, row0112_letter0⟩
  · exact ⟨103, row0112_letter4⟩


open FinitePresentationCosetLink
theorem row0113_letter3 : Link H generators (reps 113 ++ [(0, true)]) (reps 173) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link001677
theorem row0113_letter1 : Link H generators (reps 113 ++ [(0, false)]) (reps 173) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link001683
theorem row0113_letter4 : Link H generators (reps 113 ++ [(1, true)]) (reps 111) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link001044
theorem row0113_letter0 : Link H generators (reps 113 ++ [(1, false)]) (reps 103) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link001051
theorem row0113_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 113 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨173, row0113_letter1⟩
  · exact ⟨173, row0113_letter3⟩
  · exact ⟨103, row0113_letter0⟩
  · exact ⟨111, row0113_letter4⟩


open FinitePresentationCosetLink
theorem row0114_letter3 : Link H generators (reps 114 ++ [(0, true)]) (reps 69) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link001058
theorem row0114_letter1 : Link H generators (reps 114 ++ [(0, false)]) (reps 69) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link001057
theorem row0114_letter4 : Link H generators (reps 114 ++ [(1, true)]) (reps 174) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link001684
theorem row0114_letter0 : Link H generators (reps 114 ++ [(1, false)]) (reps 175) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link001687
theorem row0114_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 114 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨69, row0114_letter1⟩
  · exact ⟨69, row0114_letter3⟩
  · exact ⟨175, row0114_letter0⟩
  · exact ⟨174, row0114_letter4⟩


open FinitePresentationCosetLink
theorem row0115_letter3 : Link H generators (reps 115 ++ [(0, true)]) (reps 70) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link001065
theorem row0115_letter1 : Link H generators (reps 115 ++ [(0, false)]) (reps 70) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link001064
theorem row0115_letter4 : Link H generators (reps 115 ++ [(1, true)]) (reps 177) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001703
theorem row0115_letter0 : Link H generators (reps 115 ++ [(1, false)]) (reps 178) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001706
theorem row0115_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 115 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨70, row0115_letter1⟩
  · exact ⟨70, row0115_letter3⟩
  · exact ⟨178, row0115_letter0⟩
  · exact ⟨177, row0115_letter4⟩


open FinitePresentationCosetLink
theorem row0116_letter3 : Link H generators (reps 116 ++ [(0, true)]) (reps 71) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link001072
theorem row0116_letter1 : Link H generators (reps 116 ++ [(0, false)]) (reps 71) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link001071
theorem row0116_letter4 : Link H generators (reps 116 ++ [(1, true)]) (reps 180) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001722
theorem row0116_letter0 : Link H generators (reps 116 ++ [(1, false)]) (reps 181) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001725
theorem row0116_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 116 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨71, row0116_letter1⟩
  · exact ⟨71, row0116_letter3⟩
  · exact ⟨181, row0116_letter0⟩
  · exact ⟨180, row0116_letter4⟩


open FinitePresentationCosetLink
theorem row0117_letter3 : Link H generators (reps 117 ++ [(0, true)]) (reps 74) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link001079
theorem row0117_letter1 : Link H generators (reps 117 ++ [(0, false)]) (reps 74) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001078
theorem row0117_letter4 : Link H generators (reps 117 ++ [(1, true)]) (reps 183) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001741
theorem row0117_letter0 : Link H generators (reps 117 ++ [(1, false)]) (reps 184) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001744
theorem row0117_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 117 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨74, row0117_letter1⟩
  · exact ⟨74, row0117_letter3⟩
  · exact ⟨184, row0117_letter0⟩
  · exact ⟨183, row0117_letter4⟩


open FinitePresentationCosetLink
theorem row0118_letter3 : Link H generators (reps 118 ++ [(0, true)]) (reps 75) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link001086
theorem row0118_letter1 : Link H generators (reps 118 ++ [(0, false)]) (reps 75) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link001085
theorem row0118_letter4 : Link H generators (reps 118 ++ [(1, true)]) (reps 186) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001760
theorem row0118_letter0 : Link H generators (reps 118 ++ [(1, false)]) (reps 187) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001763
theorem row0118_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 118 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨75, row0118_letter1⟩
  · exact ⟨75, row0118_letter3⟩
  · exact ⟨187, row0118_letter0⟩
  · exact ⟨186, row0118_letter4⟩


open FinitePresentationCosetLink
theorem row0119_letter3 : Link H generators (reps 119 ++ [(0, true)]) (reps 76) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link001093
theorem row0119_letter1 : Link H generators (reps 119 ++ [(0, false)]) (reps 76) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link001092
theorem row0119_letter4 : Link H generators (reps 119 ++ [(1, true)]) (reps 188) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link001766
theorem row0119_letter0 : Link H generators (reps 119 ++ [(1, false)]) (reps 190) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link001782
theorem row0119_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 119 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨76, row0119_letter1⟩
  · exact ⟨76, row0119_letter3⟩
  · exact ⟨190, row0119_letter0⟩
  · exact ⟨188, row0119_letter4⟩


open FinitePresentationCosetLink
theorem row0120_letter3 : Link H generators (reps 120 ++ [(0, true)]) (reps 78) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link001100
theorem row0120_letter1 : Link H generators (reps 120 ++ [(0, false)]) (reps 78) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link001099
theorem row0120_letter4 : Link H generators (reps 120 ++ [(1, true)]) (reps 192) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001798
theorem row0120_letter0 : Link H generators (reps 120 ++ [(1, false)]) (reps 193) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001801
theorem row0120_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 120 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨78, row0120_letter1⟩
  · exact ⟨78, row0120_letter3⟩
  · exact ⟨193, row0120_letter0⟩
  · exact ⟨192, row0120_letter4⟩


open FinitePresentationCosetLink
theorem row0121_letter3 : Link H generators (reps 121 ++ [(0, true)]) (reps 79) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link001107
theorem row0121_letter1 : Link H generators (reps 121 ++ [(0, false)]) (reps 79) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001106
theorem row0121_letter4 : Link H generators (reps 121 ++ [(1, true)]) (reps 195) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link001817
theorem row0121_letter0 : Link H generators (reps 121 ++ [(1, false)]) (reps 196) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link001820
theorem row0121_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 121 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨79, row0121_letter1⟩
  · exact ⟨79, row0121_letter3⟩
  · exact ⟨196, row0121_letter0⟩
  · exact ⟨195, row0121_letter4⟩


open FinitePresentationCosetLink
theorem row0122_letter3 : Link H generators (reps 122 ++ [(0, true)]) (reps 80) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link001114
theorem row0122_letter1 : Link H generators (reps 122 ++ [(0, false)]) (reps 80) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001113
theorem row0122_letter4 : Link H generators (reps 122 ++ [(1, true)]) (reps 123) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001118
theorem row0122_letter0 : Link H generators (reps 122 ++ [(1, false)]) (reps 198) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001913
theorem row0122_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 122 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨80, row0122_letter1⟩
  · exact ⟨80, row0122_letter3⟩
  · exact ⟨198, row0122_letter0⟩
  · exact ⟨123, row0122_letter4⟩


open FinitePresentationCosetLink
theorem row0123_letter3 : Link H generators (reps 123 ++ [(0, true)]) (reps 82) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link001141
theorem row0123_letter1 : Link H generators (reps 123 ++ [(0, false)]) (reps 82) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link001175
theorem row0123_letter4 : Link H generators (reps 123 ++ [(1, true)]) (reps 199) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link001928
theorem row0123_letter0 : Link H generators (reps 123 ++ [(1, false)]) (reps 122) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link001120
theorem row0123_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 123 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨82, row0123_letter1⟩
  · exact ⟨82, row0123_letter3⟩
  · exact ⟨122, row0123_letter0⟩
  · exact ⟨199, row0123_letter4⟩


open FinitePresentationCosetLink
theorem row0124_letter3 : Link H generators (reps 124 ++ [(0, true)]) (reps 83) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link001186
theorem row0124_letter1 : Link H generators (reps 124 ++ [(0, false)]) (reps 83) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link001185
theorem row0124_letter4 : Link H generators (reps 124 ++ [(1, true)]) (reps 200) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001936
theorem row0124_letter0 : Link H generators (reps 124 ++ [(1, false)]) (reps 161) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001593
theorem row0124_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 124 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨83, row0124_letter1⟩
  · exact ⟨83, row0124_letter3⟩
  · exact ⟨161, row0124_letter0⟩
  · exact ⟨200, row0124_letter4⟩


open FinitePresentationCosetLink
theorem row0125_letter3 : Link H generators (reps 125 ++ [(0, true)]) (reps 84) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link001193
theorem row0125_letter1 : Link H generators (reps 125 ++ [(0, false)]) (reps 84) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001192
theorem row0125_letter4 : Link H generators (reps 125 ++ [(1, true)]) (reps 154) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link001518
theorem row0125_letter0 : Link H generators (reps 125 ++ [(1, false)]) (reps 201) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link001939
theorem row0125_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 125 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨84, row0125_letter1⟩
  · exact ⟨84, row0125_letter3⟩
  · exact ⟨201, row0125_letter0⟩
  · exact ⟨154, row0125_letter4⟩


open FinitePresentationCosetLink
theorem row0126_letter3 : Link H generators (reps 126 ++ [(0, true)]) (reps 85) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link001200
theorem row0126_letter1 : Link H generators (reps 126 ++ [(0, false)]) (reps 85) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001199
theorem row0126_letter4 : Link H generators (reps 126 ++ [(1, true)]) (reps 204) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link001966
theorem row0126_letter0 : Link H generators (reps 126 ++ [(1, false)]) (reps 205) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link001969
theorem row0126_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 126 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨85, row0126_letter1⟩
  · exact ⟨85, row0126_letter3⟩
  · exact ⟨205, row0126_letter0⟩
  · exact ⟨204, row0126_letter4⟩


open FinitePresentationCosetLink
theorem row0127_letter3 : Link H generators (reps 127 ++ [(0, true)]) (reps 86) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link001207
theorem row0127_letter1 : Link H generators (reps 127 ++ [(0, false)]) (reps 86) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link001206
theorem row0127_letter4 : Link H generators (reps 127 ++ [(1, true)]) (reps 207) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link001985
theorem row0127_letter0 : Link H generators (reps 127 ++ [(1, false)]) (reps 208) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link001988
theorem row0127_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 127 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨86, row0127_letter1⟩
  · exact ⟨86, row0127_letter3⟩
  · exact ⟨208, row0127_letter0⟩
  · exact ⟨207, row0127_letter4⟩


end SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
