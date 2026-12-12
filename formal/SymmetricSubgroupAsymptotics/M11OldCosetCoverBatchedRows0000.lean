import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0094
import Mathlib.Tactic.FinCases

set_option maxRecDepth 4096

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
open FinitePresentationCosetLink
theorem row0000_letter3 : Link H generators (reps 0 ++ [(0, true)]) (reps 1) := by
  change Link H generators [(0, true)] [(0, true)]
  exact trans (free H generators [(0, true)] [(0, true)] (by decide +kernel)) link000000
theorem row0000_letter1 : Link H generators (reps 0 ++ [(0, false)]) (reps 1) := by
  change Link H generators [(0, false)] [(0, true)]
  exact trans (free H generators [(0, false)] [(0, false)] (by decide +kernel)) link000010
theorem row0000_letter4 : Link H generators (reps 0 ++ [(1, true)]) (reps 2) := by
  change Link H generators [(1, true)] [(1, true)]
  exact trans (free H generators [(1, true)] [(1, true)] (by decide +kernel)) link000011
theorem row0000_letter0 : Link H generators (reps 0 ++ [(1, false)]) (reps 1) := by
  change Link H generators [(1, false)] [(0, true)]
  exact trans (free H generators [(1, false)] [(1, false)] (by decide +kernel)) link000006
theorem row0000_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 0 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨1, row0000_letter1⟩
  · exact ⟨1, row0000_letter3⟩
  · exact ⟨1, row0000_letter0⟩
  · exact ⟨2, row0000_letter4⟩


open FinitePresentationCosetLink
theorem row0001_letter3 : Link H generators (reps 1 ++ [(0, true)]) (reps 0) := by
  change Link H generators [(0, true),(0, true)] []
  exact trans (free H generators [(0, true),(0, true)] [(0, true),(0, true)] (by decide +kernel)) link000007
theorem row0001_letter1 : Link H generators (reps 1 ++ [(0, false)]) (reps 0) := by
  change Link H generators [(0, true),(0, false)] []
  exact trans (free H generators [(0, true),(0, false)] [] (by decide +kernel)) link000002
theorem row0001_letter4 : Link H generators (reps 1 ++ [(1, true)]) (reps 0) := by
  change Link H generators [(0, true),(1, true)] []
  exact trans (free H generators [(0, true),(1, true)] [(0, true),(1, true)] (by decide +kernel)) link000003
theorem row0001_letter0 : Link H generators (reps 1 ++ [(1, false)]) (reps 3) := by
  change Link H generators [(0, true),(1, false)] [(1, true),(1, true)]
  exact trans (free H generators [(0, true),(1, false)] [(0, true),(1, false)] (by decide +kernel)) link000023
theorem row0001_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 1 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨0, row0001_letter1⟩
  · exact ⟨0, row0001_letter3⟩
  · exact ⟨3, row0001_letter0⟩
  · exact ⟨0, row0001_letter4⟩


open FinitePresentationCosetLink
theorem row0002_letter3 : Link H generators (reps 2 ++ [(0, true)]) (reps 4) := by
  change Link H generators [(1, true),(0, true)] [(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true)] [(1, true),(0, true)] (by decide +kernel)) link000024
theorem row0002_letter1 : Link H generators (reps 2 ++ [(0, false)]) (reps 4) := by
  change Link H generators [(1, true),(0, false)] [(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, false)] [(1, true),(0, false)] (by decide +kernel)) link000030
theorem row0002_letter4 : Link H generators (reps 2 ++ [(1, true)]) (reps 3) := by
  change Link H generators [(1, true),(1, true)] [(1, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true)] [(1, true),(1, true)] (by decide +kernel)) link000014
theorem row0002_letter0 : Link H generators (reps 2 ++ [(1, false)]) (reps 0) := by
  change Link H generators [(1, true),(1, false)] []
  exact trans (free H generators [(1, true),(1, false)] [] (by decide +kernel)) link000013
theorem row0002_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 2 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨4, row0002_letter1⟩
  · exact ⟨4, row0002_letter3⟩
  · exact ⟨0, row0002_letter0⟩
  · exact ⟨3, row0002_letter4⟩


open FinitePresentationCosetLink
theorem row0003_letter3 : Link H generators (reps 3 ++ [(0, true)]) (reps 5) := by
  change Link H generators [(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true)] (by decide +kernel)) link000031
theorem row0003_letter1 : Link H generators (reps 3 ++ [(0, false)]) (reps 5) := by
  change Link H generators [(1, true),(1, true),(0, false)] [(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, false)] [(1, true),(1, true),(0, false)] (by decide +kernel)) link000037
theorem row0003_letter4 : Link H generators (reps 3 ++ [(1, true)]) (reps 1) := by
  change Link H generators [(1, true),(1, true),(1, true)] [(0, true)]
  exact trans (free H generators [(1, true),(1, true),(1, true)] [(1, true),(1, true),(1, true)] (by decide +kernel)) link000020
theorem row0003_letter0 : Link H generators (reps 3 ++ [(1, false)]) (reps 2) := by
  change Link H generators [(1, true),(1, true),(1, false)] [(1, true)]
  exact trans (free H generators [(1, true),(1, true),(1, false)] [(1, true)] (by decide +kernel)) link000016
theorem row0003_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 3 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨5, row0003_letter1⟩
  · exact ⟨5, row0003_letter3⟩
  · exact ⟨2, row0003_letter0⟩
  · exact ⟨1, row0003_letter4⟩


open FinitePresentationCosetLink
theorem row0004_letter3 : Link H generators (reps 4 ++ [(0, true)]) (reps 2) := by
  change Link H generators [(1, true),(0, true),(0, true)] [(1, true)]
  exact trans (free H generators [(1, true),(0, true),(0, true)] [(1, true),(0, true),(0, true)] (by decide +kernel)) link000027
theorem row0004_letter1 : Link H generators (reps 4 ++ [(0, false)]) (reps 2) := by
  change Link H generators [(1, true),(0, true),(0, false)] [(1, true)]
  exact trans (free H generators [(1, true),(0, true),(0, false)] [(1, true)] (by decide +kernel)) link000026
theorem row0004_letter4 : Link H generators (reps 4 ++ [(1, true)]) (reps 6) := by
  change Link H generators [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true)] (by decide +kernel)) link000038
theorem row0004_letter0 : Link H generators (reps 4 ++ [(1, false)]) (reps 7) := by
  change Link H generators [(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false)] (by decide +kernel)) link000041
theorem row0004_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 4 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨2, row0004_letter1⟩
  · exact ⟨2, row0004_letter3⟩
  · exact ⟨7, row0004_letter0⟩
  · exact ⟨6, row0004_letter4⟩


open FinitePresentationCosetLink
theorem row0005_letter3 : Link H generators (reps 5 ++ [(0, true)]) (reps 3) := by
  change Link H generators [(1, true),(1, true),(0, true),(0, true)] [(1, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000034
theorem row0005_letter1 : Link H generators (reps 5 ++ [(0, false)]) (reps 3) := by
  change Link H generators [(1, true),(1, true),(0, true),(0, false)] [(1, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(0, false)] [(1, true),(1, true)] (by decide +kernel)) link000033
theorem row0005_letter4 : Link H generators (reps 5 ++ [(1, true)]) (reps 9) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000057
theorem row0005_letter0 : Link H generators (reps 5 ++ [(1, false)]) (reps 10) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000060
theorem row0005_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 5 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨3, row0005_letter1⟩
  · exact ⟨3, row0005_letter3⟩
  · exact ⟨10, row0005_letter0⟩
  · exact ⟨9, row0005_letter4⟩


open FinitePresentationCosetLink
theorem row0006_letter3 : Link H generators (reps 6 ++ [(0, true)]) (reps 12) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000076
theorem row0006_letter1 : Link H generators (reps 6 ++ [(0, false)]) (reps 12) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link000082
theorem row0006_letter4 : Link H generators (reps 6 ++ [(1, true)]) (reps 8) := by
  change Link H generators [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link000056
theorem row0006_letter0 : Link H generators (reps 6 ++ [(1, false)]) (reps 4) := by
  change Link H generators [(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true)] (by decide +kernel)) link000040
theorem row0006_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 6 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨12, row0006_letter1⟩
  · exact ⟨12, row0006_letter3⟩
  · exact ⟨4, row0006_letter0⟩
  · exact ⟨8, row0006_letter4⟩


open FinitePresentationCosetLink
theorem row0007_letter3 : Link H generators (reps 7 ++ [(0, true)]) (reps 13) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000083
theorem row0007_letter1 : Link H generators (reps 7 ++ [(0, false)]) (reps 13) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link000089
theorem row0007_letter4 : Link H generators (reps 7 ++ [(1, true)]) (reps 4) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true)] (by decide +kernel)) link000043
theorem row0007_letter0 : Link H generators (reps 7 ++ [(1, false)]) (reps 8) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000044
theorem row0007_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 7 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨13, row0007_letter1⟩
  · exact ⟨13, row0007_letter3⟩
  · exact ⟨8, row0007_letter0⟩
  · exact ⟨4, row0007_letter4⟩


open FinitePresentationCosetLink
theorem row0008_letter3 : Link H generators (reps 8 ++ [(0, true)]) (reps 14) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000090
theorem row0008_letter1 : Link H generators (reps 8 ++ [(0, false)]) (reps 14) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000096
theorem row0008_letter4 : Link H generators (reps 8 ++ [(1, true)]) (reps 7) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false)] (by decide +kernel)) link000046
theorem row0008_letter0 : Link H generators (reps 8 ++ [(1, false)]) (reps 6) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000053
theorem row0008_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 8 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨14, row0008_letter1⟩
  · exact ⟨14, row0008_letter3⟩
  · exact ⟨6, row0008_letter0⟩
  · exact ⟨7, row0008_letter4⟩


open FinitePresentationCosetLink
theorem row0009_letter3 : Link H generators (reps 9 ++ [(0, true)]) (reps 15) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000097
theorem row0009_letter1 : Link H generators (reps 9 ++ [(0, false)]) (reps 15) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link000103
theorem row0009_letter4 : Link H generators (reps 9 ++ [(1, true)]) (reps 11) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link000075
theorem row0009_letter0 : Link H generators (reps 9 ++ [(1, false)]) (reps 5) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true)] (by decide +kernel)) link000059
theorem row0009_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 9 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨15, row0009_letter1⟩
  · exact ⟨15, row0009_letter3⟩
  · exact ⟨5, row0009_letter0⟩
  · exact ⟨11, row0009_letter4⟩


open FinitePresentationCosetLink
theorem row0010_letter3 : Link H generators (reps 10 ++ [(0, true)]) (reps 16) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000104
theorem row0010_letter1 : Link H generators (reps 10 ++ [(0, false)]) (reps 16) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link000110
theorem row0010_letter4 : Link H generators (reps 10 ++ [(1, true)]) (reps 5) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true)] (by decide +kernel)) link000062
theorem row0010_letter0 : Link H generators (reps 10 ++ [(1, false)]) (reps 11) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000063
theorem row0010_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 10 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨16, row0010_letter1⟩
  · exact ⟨16, row0010_letter3⟩
  · exact ⟨11, row0010_letter0⟩
  · exact ⟨5, row0010_letter4⟩


open FinitePresentationCosetLink
theorem row0011_letter3 : Link H generators (reps 11 ++ [(0, true)]) (reps 17) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000111
theorem row0011_letter1 : Link H generators (reps 11 ++ [(0, false)]) (reps 17) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000117
theorem row0011_letter4 : Link H generators (reps 11 ++ [(1, true)]) (reps 10) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000065
theorem row0011_letter0 : Link H generators (reps 11 ++ [(1, false)]) (reps 9) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000072
theorem row0011_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 11 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨17, row0011_letter1⟩
  · exact ⟨17, row0011_letter3⟩
  · exact ⟨9, row0011_letter0⟩
  · exact ⟨10, row0011_letter4⟩


open FinitePresentationCosetLink
theorem row0012_letter3 : Link H generators (reps 12 ++ [(0, true)]) (reps 6) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000079
theorem row0012_letter1 : Link H generators (reps 12 ++ [(0, false)]) (reps 6) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true)] (by decide +kernel)) link000078
theorem row0012_letter4 : Link H generators (reps 12 ++ [(1, true)]) (reps 18) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000118
theorem row0012_letter0 : Link H generators (reps 12 ++ [(1, false)]) (reps 19) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000121
theorem row0012_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 12 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨6, row0012_letter1⟩
  · exact ⟨6, row0012_letter3⟩
  · exact ⟨19, row0012_letter0⟩
  · exact ⟨18, row0012_letter4⟩


open FinitePresentationCosetLink
theorem row0013_letter3 : Link H generators (reps 13 ++ [(0, true)]) (reps 7) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000086
theorem row0013_letter1 : Link H generators (reps 13 ++ [(0, false)]) (reps 7) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false)] (by decide +kernel)) link000085
theorem row0013_letter4 : Link H generators (reps 13 ++ [(1, true)]) (reps 21) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000137
theorem row0013_letter0 : Link H generators (reps 13 ++ [(1, false)]) (reps 22) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000140
theorem row0013_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 13 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨7, row0013_letter1⟩
  · exact ⟨7, row0013_letter3⟩
  · exact ⟨22, row0013_letter0⟩
  · exact ⟨21, row0013_letter4⟩


open FinitePresentationCosetLink
theorem row0014_letter3 : Link H generators (reps 14 ++ [(0, true)]) (reps 8) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000093
theorem row0014_letter1 : Link H generators (reps 14 ++ [(0, false)]) (reps 8) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000092
theorem row0014_letter4 : Link H generators (reps 14 ++ [(1, true)]) (reps 24) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link000156
theorem row0014_letter0 : Link H generators (reps 14 ++ [(1, false)]) (reps 25) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000159
theorem row0014_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 14 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨8, row0014_letter1⟩
  · exact ⟨8, row0014_letter3⟩
  · exact ⟨25, row0014_letter0⟩
  · exact ⟨24, row0014_letter4⟩


open FinitePresentationCosetLink
theorem row0015_letter3 : Link H generators (reps 15 ++ [(0, true)]) (reps 9) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000100
theorem row0015_letter1 : Link H generators (reps 15 ++ [(0, false)]) (reps 9) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000099
theorem row0015_letter4 : Link H generators (reps 15 ++ [(1, true)]) (reps 26) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000162
theorem row0015_letter0 : Link H generators (reps 15 ++ [(1, false)]) (reps 28) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000178
theorem row0015_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 15 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨9, row0015_letter1⟩
  · exact ⟨9, row0015_letter3⟩
  · exact ⟨28, row0015_letter0⟩
  · exact ⟨26, row0015_letter4⟩


open FinitePresentationCosetLink
theorem row0016_letter3 : Link H generators (reps 16 ++ [(0, true)]) (reps 10) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000107
theorem row0016_letter1 : Link H generators (reps 16 ++ [(0, false)]) (reps 10) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000106
theorem row0016_letter4 : Link H generators (reps 16 ++ [(1, true)]) (reps 30) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000194
theorem row0016_letter0 : Link H generators (reps 16 ++ [(1, false)]) (reps 31) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000197
theorem row0016_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 16 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨10, row0016_letter1⟩
  · exact ⟨10, row0016_letter3⟩
  · exact ⟨31, row0016_letter0⟩
  · exact ⟨30, row0016_letter4⟩


open FinitePresentationCosetLink
theorem row0017_letter3 : Link H generators (reps 17 ++ [(0, true)]) (reps 11) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000114
theorem row0017_letter1 : Link H generators (reps 17 ++ [(0, false)]) (reps 11) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000113
theorem row0017_letter4 : Link H generators (reps 17 ++ [(1, true)]) (reps 33) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link000213
theorem row0017_letter0 : Link H generators (reps 17 ++ [(1, false)]) (reps 34) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000216
theorem row0017_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 17 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨11, row0017_letter1⟩
  · exact ⟨11, row0017_letter3⟩
  · exact ⟨34, row0017_letter0⟩
  · exact ⟨33, row0017_letter4⟩


open FinitePresentationCosetLink
theorem row0018_letter3 : Link H generators (reps 18 ++ [(0, true)]) (reps 36) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000304
theorem row0018_letter1 : Link H generators (reps 18 ++ [(0, false)]) (reps 36) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link000310
theorem row0018_letter4 : Link H generators (reps 18 ++ [(1, true)]) (reps 20) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link000136
theorem row0018_letter0 : Link H generators (reps 18 ++ [(1, false)]) (reps 12) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000120
theorem row0018_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 18 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨36, row0018_letter1⟩
  · exact ⟨36, row0018_letter3⟩
  · exact ⟨12, row0018_letter0⟩
  · exact ⟨20, row0018_letter4⟩


open FinitePresentationCosetLink
theorem row0019_letter3 : Link H generators (reps 19 ++ [(0, true)]) (reps 37) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000311
theorem row0019_letter1 : Link H generators (reps 19 ++ [(0, false)]) (reps 37) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link000317
theorem row0019_letter4 : Link H generators (reps 19 ++ [(1, true)]) (reps 12) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000123
theorem row0019_letter0 : Link H generators (reps 19 ++ [(1, false)]) (reps 20) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000124
theorem row0019_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 19 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨37, row0019_letter1⟩
  · exact ⟨37, row0019_letter3⟩
  · exact ⟨20, row0019_letter0⟩
  · exact ⟨12, row0019_letter4⟩


open FinitePresentationCosetLink
theorem row0020_letter3 : Link H generators (reps 20 ++ [(0, true)]) (reps 39) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000385
theorem row0020_letter1 : Link H generators (reps 20 ++ [(0, false)]) (reps 39) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000391
theorem row0020_letter4 : Link H generators (reps 20 ++ [(1, true)]) (reps 19) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000126
theorem row0020_letter0 : Link H generators (reps 20 ++ [(1, false)]) (reps 18) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000133
theorem row0020_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 20 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨39, row0020_letter1⟩
  · exact ⟨39, row0020_letter3⟩
  · exact ⟨18, row0020_letter0⟩
  · exact ⟨19, row0020_letter4⟩


open FinitePresentationCosetLink
theorem row0021_letter3 : Link H generators (reps 21 ++ [(0, true)]) (reps 40) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link000392
theorem row0021_letter1 : Link H generators (reps 21 ++ [(0, false)]) (reps 40) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link000398
theorem row0021_letter4 : Link H generators (reps 21 ++ [(1, true)]) (reps 23) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link000155
theorem row0021_letter0 : Link H generators (reps 21 ++ [(1, false)]) (reps 13) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000139
theorem row0021_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 21 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨40, row0021_letter1⟩
  · exact ⟨40, row0021_letter3⟩
  · exact ⟨13, row0021_letter0⟩
  · exact ⟨23, row0021_letter4⟩


open FinitePresentationCosetLink
theorem row0022_letter3 : Link H generators (reps 22 ++ [(0, true)]) (reps 41) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link000399
theorem row0022_letter1 : Link H generators (reps 22 ++ [(0, false)]) (reps 41) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link000405
theorem row0022_letter4 : Link H generators (reps 22 ++ [(1, true)]) (reps 13) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000142
theorem row0022_letter0 : Link H generators (reps 22 ++ [(1, false)]) (reps 23) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000143
theorem row0022_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 22 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨41, row0022_letter1⟩
  · exact ⟨41, row0022_letter3⟩
  · exact ⟨23, row0022_letter0⟩
  · exact ⟨13, row0022_letter4⟩


open FinitePresentationCosetLink
theorem row0023_letter3 : Link H generators (reps 23 ++ [(0, true)]) (reps 42) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000406
theorem row0023_letter1 : Link H generators (reps 23 ++ [(0, false)]) (reps 42) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000412
theorem row0023_letter4 : Link H generators (reps 23 ++ [(1, true)]) (reps 22) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000145
theorem row0023_letter0 : Link H generators (reps 23 ++ [(1, false)]) (reps 21) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000152
theorem row0023_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 23 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨42, row0023_letter1⟩
  · exact ⟨42, row0023_letter3⟩
  · exact ⟨21, row0023_letter0⟩
  · exact ⟨22, row0023_letter4⟩


open FinitePresentationCosetLink
theorem row0024_letter3 : Link H generators (reps 24 ++ [(0, true)]) (reps 43) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link000413
theorem row0024_letter1 : Link H generators (reps 24 ++ [(0, false)]) (reps 43) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link000419
theorem row0024_letter4 : Link H generators (reps 24 ++ [(1, true)]) (reps 27) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link000177
theorem row0024_letter0 : Link H generators (reps 24 ++ [(1, false)]) (reps 14) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000158
theorem row0024_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 24 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨43, row0024_letter1⟩
  · exact ⟨43, row0024_letter3⟩
  · exact ⟨14, row0024_letter0⟩
  · exact ⟨27, row0024_letter4⟩


open FinitePresentationCosetLink
theorem row0025_letter3 : Link H generators (reps 25 ++ [(0, true)]) (reps 44) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link000420
theorem row0025_letter1 : Link H generators (reps 25 ++ [(0, false)]) (reps 44) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link000426
theorem row0025_letter4 : Link H generators (reps 25 ++ [(1, true)]) (reps 14) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000161
theorem row0025_letter0 : Link H generators (reps 25 ++ [(1, false)]) (reps 27) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000165
theorem row0025_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 25 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨44, row0025_letter1⟩
  · exact ⟨44, row0025_letter3⟩
  · exact ⟨27, row0025_letter0⟩
  · exact ⟨14, row0025_letter4⟩


open FinitePresentationCosetLink
theorem row0026_letter3 : Link H generators (reps 26 ++ [(0, true)]) (reps 45) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000427
theorem row0026_letter1 : Link H generators (reps 26 ++ [(0, false)]) (reps 45) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link000433
theorem row0026_letter4 : Link H generators (reps 26 ++ [(1, true)]) (reps 29) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link000193
theorem row0026_letter0 : Link H generators (reps 26 ++ [(1, false)]) (reps 15) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000164
theorem row0026_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 26 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨45, row0026_letter1⟩
  · exact ⟨45, row0026_letter3⟩
  · exact ⟨15, row0026_letter0⟩
  · exact ⟨29, row0026_letter4⟩


open FinitePresentationCosetLink
theorem row0027_letter3 : Link H generators (reps 27 ++ [(0, true)]) (reps 35) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000265
theorem row0027_letter1 : Link H generators (reps 27 ++ [(0, false)]) (reps 35) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000300
theorem row0027_letter4 : Link H generators (reps 27 ++ [(1, true)]) (reps 25) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000167
theorem row0027_letter0 : Link H generators (reps 27 ++ [(1, false)]) (reps 24) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000174
theorem row0027_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 27 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨35, row0027_letter1⟩
  · exact ⟨35, row0027_letter3⟩
  · exact ⟨24, row0027_letter0⟩
  · exact ⟨25, row0027_letter4⟩


open FinitePresentationCosetLink
theorem row0028_letter3 : Link H generators (reps 28 ++ [(0, true)]) (reps 46) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000434
theorem row0028_letter1 : Link H generators (reps 28 ++ [(0, false)]) (reps 46) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link000440
theorem row0028_letter4 : Link H generators (reps 28 ++ [(1, true)]) (reps 15) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000180
theorem row0028_letter0 : Link H generators (reps 28 ++ [(1, false)]) (reps 29) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000181
theorem row0028_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 28 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨46, row0028_letter1⟩
  · exact ⟨46, row0028_letter3⟩
  · exact ⟨29, row0028_letter0⟩
  · exact ⟨15, row0028_letter4⟩


open FinitePresentationCosetLink
theorem row0029_letter3 : Link H generators (reps 29 ++ [(0, true)]) (reps 38) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000384
theorem row0029_letter1 : Link H generators (reps 29 ++ [(0, false)]) (reps 38) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000347
theorem row0029_letter4 : Link H generators (reps 29 ++ [(1, true)]) (reps 28) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000183
theorem row0029_letter0 : Link H generators (reps 29 ++ [(1, false)]) (reps 26) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000190
theorem row0029_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 29 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨38, row0029_letter1⟩
  · exact ⟨38, row0029_letter3⟩
  · exact ⟨26, row0029_letter0⟩
  · exact ⟨28, row0029_letter4⟩


open FinitePresentationCosetLink
theorem row0030_letter3 : Link H generators (reps 30 ++ [(0, true)]) (reps 47) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link000441
theorem row0030_letter1 : Link H generators (reps 30 ++ [(0, false)]) (reps 47) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link000447
theorem row0030_letter4 : Link H generators (reps 30 ++ [(1, true)]) (reps 32) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link000212
theorem row0030_letter0 : Link H generators (reps 30 ++ [(1, false)]) (reps 16) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000196
theorem row0030_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 30 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨47, row0030_letter1⟩
  · exact ⟨47, row0030_letter3⟩
  · exact ⟨16, row0030_letter0⟩
  · exact ⟨32, row0030_letter4⟩


open FinitePresentationCosetLink
theorem row0031_letter3 : Link H generators (reps 31 ++ [(0, true)]) (reps 48) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link000448
theorem row0031_letter1 : Link H generators (reps 31 ++ [(0, false)]) (reps 48) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link000454
theorem row0031_letter4 : Link H generators (reps 31 ++ [(1, true)]) (reps 16) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000199
theorem row0031_letter0 : Link H generators (reps 31 ++ [(1, false)]) (reps 32) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000200
theorem row0031_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 31 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨48, row0031_letter1⟩
  · exact ⟨48, row0031_letter3⟩
  · exact ⟨32, row0031_letter0⟩
  · exact ⟨16, row0031_letter4⟩


end SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
