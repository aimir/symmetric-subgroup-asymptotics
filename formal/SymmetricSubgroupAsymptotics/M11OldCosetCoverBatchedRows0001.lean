import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0094
import Mathlib.Tactic.FinCases

set_option maxRecDepth 4096

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
open FinitePresentationCosetLink
theorem row0032_letter3 : Link H generators (reps 32 ++ [(0, true)]) (reps 49) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000455
theorem row0032_letter1 : Link H generators (reps 32 ++ [(0, false)]) (reps 49) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000461
theorem row0032_letter4 : Link H generators (reps 32 ++ [(1, true)]) (reps 31) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000202
theorem row0032_letter0 : Link H generators (reps 32 ++ [(1, false)]) (reps 30) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000209
theorem row0032_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 32 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨49, row0032_letter1⟩
  · exact ⟨49, row0032_letter3⟩
  · exact ⟨30, row0032_letter0⟩
  · exact ⟨31, row0032_letter4⟩


open FinitePresentationCosetLink
theorem row0033_letter3 : Link H generators (reps 33 ++ [(0, true)]) (reps 50) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link000462
theorem row0033_letter1 : Link H generators (reps 33 ++ [(0, false)]) (reps 50) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link000468
theorem row0033_letter4 : Link H generators (reps 33 ++ [(1, true)]) (reps 35) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link000231
theorem row0033_letter0 : Link H generators (reps 33 ++ [(1, false)]) (reps 17) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000215
theorem row0033_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 33 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨50, row0033_letter1⟩
  · exact ⟨50, row0033_letter3⟩
  · exact ⟨17, row0033_letter0⟩
  · exact ⟨35, row0033_letter4⟩


open FinitePresentationCosetLink
theorem row0034_letter3 : Link H generators (reps 34 ++ [(0, true)]) (reps 51) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link000469
theorem row0034_letter1 : Link H generators (reps 34 ++ [(0, false)]) (reps 51) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link000475
theorem row0034_letter4 : Link H generators (reps 34 ++ [(1, true)]) (reps 17) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000218
theorem row0034_letter0 : Link H generators (reps 34 ++ [(1, false)]) (reps 35) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000219
theorem row0034_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 34 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨51, row0034_letter1⟩
  · exact ⟨51, row0034_letter3⟩
  · exact ⟨35, row0034_letter0⟩
  · exact ⟨17, row0034_letter4⟩


open FinitePresentationCosetLink
theorem row0035_letter3 : Link H generators (reps 35 ++ [(0, true)]) (reps 27) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000303
theorem row0035_letter1 : Link H generators (reps 35 ++ [(0, false)]) (reps 27) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000262
theorem row0035_letter4 : Link H generators (reps 35 ++ [(1, true)]) (reps 34) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000221
theorem row0035_letter0 : Link H generators (reps 35 ++ [(1, false)]) (reps 33) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000228
theorem row0035_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 35 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨27, row0035_letter1⟩
  · exact ⟨27, row0035_letter3⟩
  · exact ⟨33, row0035_letter0⟩
  · exact ⟨34, row0035_letter4⟩


open FinitePresentationCosetLink
theorem row0036_letter3 : Link H generators (reps 36 ++ [(0, true)]) (reps 18) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000307
theorem row0036_letter1 : Link H generators (reps 36 ++ [(0, false)]) (reps 18) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000306
theorem row0036_letter4 : Link H generators (reps 36 ++ [(1, true)]) (reps 52) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000476
theorem row0036_letter0 : Link H generators (reps 36 ++ [(1, false)]) (reps 53) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000479
theorem row0036_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 36 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨18, row0036_letter1⟩
  · exact ⟨18, row0036_letter3⟩
  · exact ⟨53, row0036_letter0⟩
  · exact ⟨52, row0036_letter4⟩


open FinitePresentationCosetLink
theorem row0037_letter3 : Link H generators (reps 37 ++ [(0, true)]) (reps 19) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000314
theorem row0037_letter1 : Link H generators (reps 37 ++ [(0, false)]) (reps 19) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000313
theorem row0037_letter4 : Link H generators (reps 37 ++ [(1, true)]) (reps 38) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000318
theorem row0037_letter0 : Link H generators (reps 37 ++ [(1, false)]) (reps 55) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000495
theorem row0037_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 37 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨19, row0037_letter1⟩
  · exact ⟨19, row0037_letter3⟩
  · exact ⟨55, row0037_letter0⟩
  · exact ⟨38, row0037_letter4⟩


open FinitePresentationCosetLink
theorem row0038_letter3 : Link H generators (reps 38 ++ [(0, true)]) (reps 29) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link000344
theorem row0038_letter1 : Link H generators (reps 38 ++ [(0, false)]) (reps 29) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link000381
theorem row0038_letter4 : Link H generators (reps 38 ++ [(1, true)]) (reps 56) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link000510
theorem row0038_letter0 : Link H generators (reps 38 ++ [(1, false)]) (reps 37) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000320
theorem row0038_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 38 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨29, row0038_letter1⟩
  · exact ⟨29, row0038_letter3⟩
  · exact ⟨37, row0038_letter0⟩
  · exact ⟨56, row0038_letter4⟩


open FinitePresentationCosetLink
theorem row0039_letter3 : Link H generators (reps 39 ++ [(0, true)]) (reps 20) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000388
theorem row0039_letter1 : Link H generators (reps 39 ++ [(0, false)]) (reps 20) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000387
theorem row0039_letter4 : Link H generators (reps 39 ++ [(1, true)]) (reps 57) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link000511
theorem row0039_letter0 : Link H generators (reps 39 ++ [(1, false)]) (reps 58) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000514
theorem row0039_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 39 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨20, row0039_letter1⟩
  · exact ⟨20, row0039_letter3⟩
  · exact ⟨58, row0039_letter0⟩
  · exact ⟨57, row0039_letter4⟩


open FinitePresentationCosetLink
theorem row0040_letter3 : Link H generators (reps 40 ++ [(0, true)]) (reps 21) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000395
theorem row0040_letter1 : Link H generators (reps 40 ++ [(0, false)]) (reps 21) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000394
theorem row0040_letter4 : Link H generators (reps 40 ++ [(1, true)]) (reps 60) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000530
theorem row0040_letter0 : Link H generators (reps 40 ++ [(1, false)]) (reps 61) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000533
theorem row0040_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 40 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨21, row0040_letter1⟩
  · exact ⟨21, row0040_letter3⟩
  · exact ⟨61, row0040_letter0⟩
  · exact ⟨60, row0040_letter4⟩


open FinitePresentationCosetLink
theorem row0041_letter3 : Link H generators (reps 41 ++ [(0, true)]) (reps 22) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000402
theorem row0041_letter1 : Link H generators (reps 41 ++ [(0, false)]) (reps 22) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000401
theorem row0041_letter4 : Link H generators (reps 41 ++ [(1, true)]) (reps 63) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000580
theorem row0041_letter0 : Link H generators (reps 41 ++ [(1, false)]) (reps 64) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000581
theorem row0041_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 41 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨22, row0041_letter1⟩
  · exact ⟨22, row0041_letter3⟩
  · exact ⟨64, row0041_letter0⟩
  · exact ⟨63, row0041_letter4⟩


open FinitePresentationCosetLink
theorem row0042_letter3 : Link H generators (reps 42 ++ [(0, true)]) (reps 23) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000409
theorem row0042_letter1 : Link H generators (reps 42 ++ [(0, false)]) (reps 23) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000408
theorem row0042_letter4 : Link H generators (reps 42 ++ [(1, true)]) (reps 66) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link000598
theorem row0042_letter0 : Link H generators (reps 42 ++ [(1, false)]) (reps 67) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000601
theorem row0042_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 42 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨23, row0042_letter1⟩
  · exact ⟨23, row0042_letter3⟩
  · exact ⟨67, row0042_letter0⟩
  · exact ⟨66, row0042_letter4⟩


open FinitePresentationCosetLink
theorem row0043_letter3 : Link H generators (reps 43 ++ [(0, true)]) (reps 24) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000416
theorem row0043_letter1 : Link H generators (reps 43 ++ [(0, false)]) (reps 24) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link000415
theorem row0043_letter4 : Link H generators (reps 43 ++ [(1, true)]) (reps 69) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000617
theorem row0043_letter0 : Link H generators (reps 43 ++ [(1, false)]) (reps 70) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000620
theorem row0043_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 43 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨24, row0043_letter1⟩
  · exact ⟨24, row0043_letter3⟩
  · exact ⟨70, row0043_letter0⟩
  · exact ⟨69, row0043_letter4⟩


open FinitePresentationCosetLink
theorem row0044_letter3 : Link H generators (reps 44 ++ [(0, true)]) (reps 25) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000423
theorem row0044_letter1 : Link H generators (reps 44 ++ [(0, false)]) (reps 25) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000422
theorem row0044_letter4 : Link H generators (reps 44 ++ [(1, true)]) (reps 72) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000636
theorem row0044_letter0 : Link H generators (reps 44 ++ [(1, false)]) (reps 74) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000678
theorem row0044_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 44 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨25, row0044_letter1⟩
  · exact ⟨25, row0044_letter3⟩
  · exact ⟨74, row0044_letter0⟩
  · exact ⟨72, row0044_letter4⟩


open FinitePresentationCosetLink
theorem row0045_letter3 : Link H generators (reps 45 ++ [(0, true)]) (reps 26) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000430
theorem row0045_letter1 : Link H generators (reps 45 ++ [(0, false)]) (reps 26) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000429
theorem row0045_letter4 : Link H generators (reps 45 ++ [(1, true)]) (reps 76) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000694
theorem row0045_letter0 : Link H generators (reps 45 ++ [(1, false)]) (reps 77) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000697
theorem row0045_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 45 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨26, row0045_letter1⟩
  · exact ⟨26, row0045_letter3⟩
  · exact ⟨77, row0045_letter0⟩
  · exact ⟨76, row0045_letter4⟩


open FinitePresentationCosetLink
theorem row0046_letter3 : Link H generators (reps 46 ++ [(0, true)]) (reps 28) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000437
theorem row0046_letter1 : Link H generators (reps 46 ++ [(0, false)]) (reps 28) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000436
theorem row0046_letter4 : Link H generators (reps 46 ++ [(1, true)]) (reps 79) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000713
theorem row0046_letter0 : Link H generators (reps 46 ++ [(1, false)]) (reps 80) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000716
theorem row0046_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 46 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨28, row0046_letter1⟩
  · exact ⟨28, row0046_letter3⟩
  · exact ⟨80, row0046_letter0⟩
  · exact ⟨79, row0046_letter4⟩


open FinitePresentationCosetLink
theorem row0047_letter3 : Link H generators (reps 47 ++ [(0, true)]) (reps 30) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000444
theorem row0047_letter1 : Link H generators (reps 47 ++ [(0, false)]) (reps 30) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000443
theorem row0047_letter4 : Link H generators (reps 47 ++ [(1, true)]) (reps 73) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000677
theorem row0047_letter0 : Link H generators (reps 47 ++ [(1, false)]) (reps 82) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000732
theorem row0047_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 47 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨30, row0047_letter1⟩
  · exact ⟨30, row0047_letter3⟩
  · exact ⟨82, row0047_letter0⟩
  · exact ⟨73, row0047_letter4⟩


open FinitePresentationCosetLink
theorem row0048_letter3 : Link H generators (reps 48 ++ [(0, true)]) (reps 31) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000451
theorem row0048_letter1 : Link H generators (reps 48 ++ [(0, false)]) (reps 31) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000450
theorem row0048_letter4 : Link H generators (reps 48 ++ [(1, true)]) (reps 84) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000749
theorem row0048_letter0 : Link H generators (reps 48 ++ [(1, false)]) (reps 85) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000752
theorem row0048_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 48 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨31, row0048_letter1⟩
  · exact ⟨31, row0048_letter3⟩
  · exact ⟨85, row0048_letter0⟩
  · exact ⟨84, row0048_letter4⟩


open FinitePresentationCosetLink
theorem row0049_letter3 : Link H generators (reps 49 ++ [(0, true)]) (reps 32) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link000458
theorem row0049_letter1 : Link H generators (reps 49 ++ [(0, false)]) (reps 32) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000457
theorem row0049_letter4 : Link H generators (reps 49 ++ [(1, true)]) (reps 87) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link000768
theorem row0049_letter0 : Link H generators (reps 49 ++ [(1, false)]) (reps 88) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000771
theorem row0049_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 49 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨32, row0049_letter1⟩
  · exact ⟨32, row0049_letter3⟩
  · exact ⟨88, row0049_letter0⟩
  · exact ⟨87, row0049_letter4⟩


open FinitePresentationCosetLink
theorem row0050_letter3 : Link H generators (reps 50 ++ [(0, true)]) (reps 33) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link000465
theorem row0050_letter1 : Link H generators (reps 50 ++ [(0, false)]) (reps 33) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link000464
theorem row0050_letter4 : Link H generators (reps 50 ++ [(1, true)]) (reps 90) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link000787
theorem row0050_letter0 : Link H generators (reps 50 ++ [(1, false)]) (reps 91) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000790
theorem row0050_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 50 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨33, row0050_letter1⟩
  · exact ⟨33, row0050_letter3⟩
  · exact ⟨91, row0050_letter0⟩
  · exact ⟨90, row0050_letter4⟩


open FinitePresentationCosetLink
theorem row0051_letter3 : Link H generators (reps 51 ++ [(0, true)]) (reps 34) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000472
theorem row0051_letter1 : Link H generators (reps 51 ++ [(0, false)]) (reps 34) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000471
theorem row0051_letter4 : Link H generators (reps 51 ++ [(1, true)]) (reps 93) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000806
theorem row0051_letter0 : Link H generators (reps 51 ++ [(1, false)]) (reps 94) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000809
theorem row0051_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 51 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨34, row0051_letter1⟩
  · exact ⟨34, row0051_letter3⟩
  · exact ⟨94, row0051_letter0⟩
  · exact ⟨93, row0051_letter4⟩


open FinitePresentationCosetLink
theorem row0052_letter3 : Link H generators (reps 52 ++ [(0, true)]) (reps 96) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000825
theorem row0052_letter1 : Link H generators (reps 52 ++ [(0, false)]) (reps 96) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link000831
theorem row0052_letter4 : Link H generators (reps 52 ++ [(1, true)]) (reps 54) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link000494
theorem row0052_letter0 : Link H generators (reps 52 ++ [(1, false)]) (reps 36) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000478
theorem row0052_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 52 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨96, row0052_letter1⟩
  · exact ⟨96, row0052_letter3⟩
  · exact ⟨36, row0052_letter0⟩
  · exact ⟨54, row0052_letter4⟩


open FinitePresentationCosetLink
theorem row0053_letter3 : Link H generators (reps 53 ++ [(0, true)]) (reps 97) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000832
theorem row0053_letter1 : Link H generators (reps 53 ++ [(0, false)]) (reps 97) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link000838
theorem row0053_letter4 : Link H generators (reps 53 ++ [(1, true)]) (reps 36) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000481
theorem row0053_letter0 : Link H generators (reps 53 ++ [(1, false)]) (reps 54) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000482
theorem row0053_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 53 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨97, row0053_letter1⟩
  · exact ⟨97, row0053_letter3⟩
  · exact ⟨54, row0053_letter0⟩
  · exact ⟨36, row0053_letter4⟩


open FinitePresentationCosetLink
theorem row0054_letter3 : Link H generators (reps 54 ++ [(0, true)]) (reps 98) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000839
theorem row0054_letter1 : Link H generators (reps 54 ++ [(0, false)]) (reps 98) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000845
theorem row0054_letter4 : Link H generators (reps 54 ++ [(1, true)]) (reps 53) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000484
theorem row0054_letter0 : Link H generators (reps 54 ++ [(1, false)]) (reps 52) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000491
theorem row0054_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 54 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨98, row0054_letter1⟩
  · exact ⟨98, row0054_letter3⟩
  · exact ⟨52, row0054_letter0⟩
  · exact ⟨53, row0054_letter4⟩


open FinitePresentationCosetLink
theorem row0055_letter3 : Link H generators (reps 55 ++ [(0, true)]) (reps 99) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link000846
theorem row0055_letter1 : Link H generators (reps 55 ++ [(0, false)]) (reps 99) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link000852
theorem row0055_letter4 : Link H generators (reps 55 ++ [(1, true)]) (reps 37) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000497
theorem row0055_letter0 : Link H generators (reps 55 ++ [(1, false)]) (reps 56) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000498
theorem row0055_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 55 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨99, row0055_letter1⟩
  · exact ⟨99, row0055_letter3⟩
  · exact ⟨56, row0055_letter0⟩
  · exact ⟨37, row0055_letter4⟩


open FinitePresentationCosetLink
theorem row0056_letter3 : Link H generators (reps 56 ++ [(0, true)]) (reps 100) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000853
theorem row0056_letter1 : Link H generators (reps 56 ++ [(0, false)]) (reps 100) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000859
theorem row0056_letter4 : Link H generators (reps 56 ++ [(1, true)]) (reps 55) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000500
theorem row0056_letter0 : Link H generators (reps 56 ++ [(1, false)]) (reps 38) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000507
theorem row0056_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 56 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨100, row0056_letter1⟩
  · exact ⟨100, row0056_letter3⟩
  · exact ⟨38, row0056_letter0⟩
  · exact ⟨55, row0056_letter4⟩


open FinitePresentationCosetLink
theorem row0057_letter3 : Link H generators (reps 57 ++ [(0, true)]) (reps 101) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link000860
theorem row0057_letter1 : Link H generators (reps 57 ++ [(0, false)]) (reps 101) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link000866
theorem row0057_letter4 : Link H generators (reps 57 ++ [(1, true)]) (reps 59) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link000529
theorem row0057_letter0 : Link H generators (reps 57 ++ [(1, false)]) (reps 39) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000513
theorem row0057_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 57 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨101, row0057_letter1⟩
  · exact ⟨101, row0057_letter3⟩
  · exact ⟨39, row0057_letter0⟩
  · exact ⟨59, row0057_letter4⟩


open FinitePresentationCosetLink
theorem row0058_letter3 : Link H generators (reps 58 ++ [(0, true)]) (reps 102) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link000867
theorem row0058_letter1 : Link H generators (reps 58 ++ [(0, false)]) (reps 102) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link000873
theorem row0058_letter4 : Link H generators (reps 58 ++ [(1, true)]) (reps 39) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000516
theorem row0058_letter0 : Link H generators (reps 58 ++ [(1, false)]) (reps 59) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link000517
theorem row0058_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 58 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨102, row0058_letter1⟩
  · exact ⟨102, row0058_letter3⟩
  · exact ⟨59, row0058_letter0⟩
  · exact ⟨39, row0058_letter4⟩


open FinitePresentationCosetLink
theorem row0059_letter3 : Link H generators (reps 59 ++ [(0, true)]) (reps 103) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000874
theorem row0059_letter1 : Link H generators (reps 59 ++ [(0, false)]) (reps 103) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000880
theorem row0059_letter4 : Link H generators (reps 59 ++ [(1, true)]) (reps 58) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link000519
theorem row0059_letter0 : Link H generators (reps 59 ++ [(1, false)]) (reps 57) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000526
theorem row0059_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 59 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨103, row0059_letter1⟩
  · exact ⟨103, row0059_letter3⟩
  · exact ⟨57, row0059_letter0⟩
  · exact ⟨58, row0059_letter4⟩


open FinitePresentationCosetLink
theorem row0060_letter3 : Link H generators (reps 60 ++ [(0, true)]) (reps 104) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link000881
theorem row0060_letter1 : Link H generators (reps 60 ++ [(0, false)]) (reps 104) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link000887
theorem row0060_letter4 : Link H generators (reps 60 ++ [(1, true)]) (reps 62) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link000548
theorem row0060_letter0 : Link H generators (reps 60 ++ [(1, false)]) (reps 40) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link000532
theorem row0060_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 60 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨104, row0060_letter1⟩
  · exact ⟨104, row0060_letter3⟩
  · exact ⟨40, row0060_letter0⟩
  · exact ⟨62, row0060_letter4⟩


open FinitePresentationCosetLink
theorem row0061_letter3 : Link H generators (reps 61 ++ [(0, true)]) (reps 63) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link000549
theorem row0061_letter1 : Link H generators (reps 61 ++ [(0, false)]) (reps 63) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link000555
theorem row0061_letter4 : Link H generators (reps 61 ++ [(1, true)]) (reps 40) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link000535
theorem row0061_letter0 : Link H generators (reps 61 ++ [(1, false)]) (reps 62) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link000536
theorem row0061_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 61 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨63, row0061_letter1⟩
  · exact ⟨63, row0061_letter3⟩
  · exact ⟨62, row0061_letter0⟩
  · exact ⟨40, row0061_letter4⟩


open FinitePresentationCosetLink
theorem row0062_letter3 : Link H generators (reps 62 ++ [(0, true)]) (reps 105) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link000888
theorem row0062_letter1 : Link H generators (reps 62 ++ [(0, false)]) (reps 105) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link000894
theorem row0062_letter4 : Link H generators (reps 62 ++ [(1, true)]) (reps 61) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000538
theorem row0062_letter0 : Link H generators (reps 62 ++ [(1, false)]) (reps 60) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link000545
theorem row0062_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 62 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨105, row0062_letter1⟩
  · exact ⟨105, row0062_letter3⟩
  · exact ⟨60, row0062_letter0⟩
  · exact ⟨61, row0062_letter4⟩


open FinitePresentationCosetLink
theorem row0063_letter3 : Link H generators (reps 63 ++ [(0, true)]) (reps 61) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link000552
theorem row0063_letter1 : Link H generators (reps 63 ++ [(0, false)]) (reps 61) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link000551
theorem row0063_letter4 : Link H generators (reps 63 ++ [(1, true)]) (reps 65) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link000597
theorem row0063_letter0 : Link H generators (reps 63 ++ [(1, false)]) (reps 41) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link000577
theorem row0063_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 63 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨61, row0063_letter1⟩
  · exact ⟨61, row0063_letter3⟩
  · exact ⟨41, row0063_letter0⟩
  · exact ⟨65, row0063_letter4⟩


end SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
