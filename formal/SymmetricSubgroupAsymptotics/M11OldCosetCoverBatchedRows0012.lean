import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0094
import Mathlib.Tactic.FinCases

set_option maxRecDepth 4096

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
open FinitePresentationCosetLink
theorem row0384_letter3 : Link H generators (reps 384 ++ [(0, true)]) (reps 299) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link003903
theorem row0384_letter1 : Link H generators (reps 384 ++ [(0, false)]) (reps 299) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link003940
theorem row0384_letter4 : Link H generators (reps 384 ++ [(1, true)]) (reps 382) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link003874
theorem row0384_letter0 : Link H generators (reps 384 ++ [(1, false)]) (reps 504) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link005792
theorem row0384_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 384 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨299, row0384_letter1⟩
  · exact ⟨299, row0384_letter3⟩
  · exact ⟨504, row0384_letter0⟩
  · exact ⟨382, row0384_letter4⟩


open FinitePresentationCosetLink
theorem row0385_letter3 : Link H generators (reps 385 ++ [(0, true)]) (reps 505) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link005800
theorem row0385_letter1 : Link H generators (reps 385 ++ [(0, false)]) (reps 505) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link005806
theorem row0385_letter4 : Link H generators (reps 385 ++ [(1, true)]) (reps 387) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link003962
theorem row0385_letter0 : Link H generators (reps 385 ++ [(1, false)]) (reps 269) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link003946
theorem row0385_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 385 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨505, row0385_letter1⟩
  · exact ⟨505, row0385_letter3⟩
  · exact ⟨269, row0385_letter0⟩
  · exact ⟨387, row0385_letter4⟩


open FinitePresentationCosetLink
theorem row0386_letter3 : Link H generators (reps 386 ++ [(0, true)]) (reps 506) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link005807
theorem row0386_letter1 : Link H generators (reps 386 ++ [(0, false)]) (reps 506) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link005813
theorem row0386_letter4 : Link H generators (reps 386 ++ [(1, true)]) (reps 269) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link003949
theorem row0386_letter0 : Link H generators (reps 386 ++ [(1, false)]) (reps 387) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link003950
theorem row0386_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 386 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨506, row0386_letter1⟩
  · exact ⟨506, row0386_letter3⟩
  · exact ⟨387, row0386_letter0⟩
  · exact ⟨269, row0386_letter4⟩


open FinitePresentationCosetLink
theorem row0387_letter3 : Link H generators (reps 387 ++ [(0, true)]) (reps 351) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link022093
theorem row0387_letter1 : Link H generators (reps 387 ++ [(0, false)]) (reps 351) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link022421
theorem row0387_letter4 : Link H generators (reps 387 ++ [(1, true)]) (reps 386) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link003952
theorem row0387_letter0 : Link H generators (reps 387 ++ [(1, false)]) (reps 385) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link003959
theorem row0387_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 387 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨351, row0387_letter1⟩
  · exact ⟨351, row0387_letter3⟩
  · exact ⟨385, row0387_letter0⟩
  · exact ⟨386, row0387_letter4⟩


open FinitePresentationCosetLink
theorem row0388_letter3 : Link H generators (reps 388 ++ [(0, true)]) (reps 417) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link022855
theorem row0388_letter1 : Link H generators (reps 388 ++ [(0, false)]) (reps 417) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link023196
theorem row0388_letter4 : Link H generators (reps 388 ++ [(1, true)]) (reps 389) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link003974
theorem row0388_letter0 : Link H generators (reps 388 ++ [(1, false)]) (reps 270) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link003965
theorem row0388_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 388 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨417, row0388_letter1⟩
  · exact ⟨417, row0388_letter3⟩
  · exact ⟨270, row0388_letter0⟩
  · exact ⟨389, row0388_letter4⟩


open FinitePresentationCosetLink
theorem row0389_letter3 : Link H generators (reps 389 ++ [(0, true)]) (reps 318) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] (by decide +kernel)) link003995
theorem row0389_letter1 : Link H generators (reps 389 ++ [(0, false)]) (reps 318) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, false)] (by decide +kernel)) link004004
theorem row0389_letter4 : Link H generators (reps 389 ++ [(1, true)]) (reps 390) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] (by decide +kernel)) link004005
theorem row0389_letter0 : Link H generators (reps 389 ++ [(1, false)]) (reps 388) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link003976
theorem row0389_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 389 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨318, row0389_letter1⟩
  · exact ⟨318, row0389_letter3⟩
  · exact ⟨388, row0389_letter0⟩
  · exact ⟨390, row0389_letter4⟩


open FinitePresentationCosetLink
theorem row0390_letter3 : Link H generators (reps 390 ++ [(0, true)]) (reps 508) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)] (by decide +kernel)) link005895
theorem row0390_letter1 : Link H generators (reps 390 ++ [(0, false)]) (reps 508) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] (by decide +kernel)) link005901
theorem row0390_letter4 : Link H generators (reps 390 ++ [(1, true)]) (reps 270) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, true)] (by decide +kernel)) link004010
theorem row0390_letter0 : Link H generators (reps 390 ++ [(1, false)]) (reps 389) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link004007
theorem row0390_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 390 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨508, row0390_letter1⟩
  · exact ⟨508, row0390_letter3⟩
  · exact ⟨389, row0390_letter0⟩
  · exact ⟨270, row0390_letter4⟩


open FinitePresentationCosetLink
theorem row0391_letter3 : Link H generators (reps 391 ++ [(0, true)]) (reps 509) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link005902
theorem row0391_letter1 : Link H generators (reps 391 ++ [(0, false)]) (reps 509) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link005908
theorem row0391_letter4 : Link H generators (reps 391 ++ [(1, true)]) (reps 271) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link004016
theorem row0391_letter0 : Link H generators (reps 391 ++ [(1, false)]) (reps 392) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link004017
theorem row0391_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 391 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨509, row0391_letter1⟩
  · exact ⟨509, row0391_letter3⟩
  · exact ⟨392, row0391_letter0⟩
  · exact ⟨271, row0391_letter4⟩


open FinitePresentationCosetLink
theorem row0392_letter3 : Link H generators (reps 392 ++ [(0, true)]) (reps 407) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link018971
theorem row0392_letter1 : Link H generators (reps 392 ++ [(0, false)]) (reps 407) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link019013
theorem row0392_letter4 : Link H generators (reps 392 ++ [(1, true)]) (reps 391) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link004019
theorem row0392_letter0 : Link H generators (reps 392 ++ [(1, false)]) (reps 373) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link004027
theorem row0392_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 392 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨407, row0392_letter1⟩
  · exact ⟨407, row0392_letter3⟩
  · exact ⟨373, row0392_letter0⟩
  · exact ⟨391, row0392_letter4⟩


open FinitePresentationCosetLink
theorem row0393_letter3 : Link H generators (reps 393 ++ [(0, true)]) (reps 510) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link005917
theorem row0393_letter1 : Link H generators (reps 393 ++ [(0, false)]) (reps 510) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link005923
theorem row0393_letter4 : Link H generators (reps 393 ++ [(1, true)]) (reps 395) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link004056
theorem row0393_letter0 : Link H generators (reps 393 ++ [(1, false)]) (reps 272) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link004033
theorem row0393_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 393 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨510, row0393_letter1⟩
  · exact ⟨510, row0393_letter3⟩
  · exact ⟨272, row0393_letter0⟩
  · exact ⟨395, row0393_letter4⟩


open FinitePresentationCosetLink
theorem row0394_letter3 : Link H generators (reps 394 ++ [(0, true)]) (reps 511) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link005964
theorem row0394_letter1 : Link H generators (reps 394 ++ [(0, false)]) (reps 511) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link005970
theorem row0394_letter4 : Link H generators (reps 394 ++ [(1, true)]) (reps 272) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link004043
theorem row0394_letter0 : Link H generators (reps 394 ++ [(1, false)]) (reps 395) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link004044
theorem row0394_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 394 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨511, row0394_letter1⟩
  · exact ⟨511, row0394_letter3⟩
  · exact ⟨395, row0394_letter0⟩
  · exact ⟨272, row0394_letter4⟩


open FinitePresentationCosetLink
theorem row0395_letter3 : Link H generators (reps 395 ++ [(0, true)]) (reps 378) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link021830
theorem row0395_letter1 : Link H generators (reps 395 ++ [(0, false)]) (reps 378) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link021828
theorem row0395_letter4 : Link H generators (reps 395 ++ [(1, true)]) (reps 394) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link004046
theorem row0395_letter0 : Link H generators (reps 395 ++ [(1, false)]) (reps 393) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link004053
theorem row0395_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 395 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨378, row0395_letter1⟩
  · exact ⟨378, row0395_letter3⟩
  · exact ⟨393, row0395_letter0⟩
  · exact ⟨394, row0395_letter4⟩


open FinitePresentationCosetLink
theorem row0396_letter3 : Link H generators (reps 396 ++ [(0, true)]) (reps 323) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link021149
theorem row0396_letter1 : Link H generators (reps 396 ++ [(0, false)]) (reps 323) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link021428
theorem row0396_letter4 : Link H generators (reps 396 ++ [(1, true)]) (reps 273) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link004059
theorem row0396_letter0 : Link H generators (reps 396 ++ [(1, false)]) (reps 397) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link004060
theorem row0396_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 396 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨323, row0396_letter1⟩
  · exact ⟨323, row0396_letter3⟩
  · exact ⟨397, row0396_letter0⟩
  · exact ⟨273, row0396_letter4⟩


open FinitePresentationCosetLink
theorem row0397_letter3 : Link H generators (reps 397 ++ [(0, true)]) (reps 512) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link005979
theorem row0397_letter1 : Link H generators (reps 397 ++ [(0, false)]) (reps 512) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link005985
theorem row0397_letter4 : Link H generators (reps 397 ++ [(1, true)]) (reps 396) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link004062
theorem row0397_letter0 : Link H generators (reps 397 ++ [(1, false)]) (reps 361) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link004070
theorem row0397_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 397 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨512, row0397_letter1⟩
  · exact ⟨512, row0397_letter3⟩
  · exact ⟨361, row0397_letter0⟩
  · exact ⟨396, row0397_letter4⟩


open FinitePresentationCosetLink
theorem row0398_letter3 : Link H generators (reps 398 ++ [(0, true)]) (reps 513) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link005986
theorem row0398_letter1 : Link H generators (reps 398 ++ [(0, false)]) (reps 513) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link005992
theorem row0398_letter4 : Link H generators (reps 398 ++ [(1, true)]) (reps 275) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link004076
theorem row0398_letter0 : Link H generators (reps 398 ++ [(1, false)]) (reps 399) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link004077
theorem row0398_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 398 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨513, row0398_letter1⟩
  · exact ⟨513, row0398_letter3⟩
  · exact ⟨399, row0398_letter0⟩
  · exact ⟨275, row0398_letter4⟩


open FinitePresentationCosetLink
theorem row0399_letter3 : Link H generators (reps 399 ++ [(0, true)]) (reps 514) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link005993
theorem row0399_letter1 : Link H generators (reps 399 ++ [(0, false)]) (reps 514) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link005999
theorem row0399_letter4 : Link H generators (reps 399 ++ [(1, true)]) (reps 398) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link004079
theorem row0399_letter0 : Link H generators (reps 399 ++ [(1, false)]) (reps 332) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link004087
theorem row0399_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 399 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨514, row0399_letter1⟩
  · exact ⟨514, row0399_letter3⟩
  · exact ⟨332, row0399_letter0⟩
  · exact ⟨398, row0399_letter4⟩


open FinitePresentationCosetLink
theorem row0400_letter3 : Link H generators (reps 400 ++ [(0, true)]) (reps 516) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link006076
theorem row0400_letter1 : Link H generators (reps 400 ++ [(0, false)]) (reps 516) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link006082
theorem row0400_letter4 : Link H generators (reps 400 ++ [(1, true)]) (reps 402) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link004109
theorem row0400_letter0 : Link H generators (reps 400 ++ [(1, false)]) (reps 276) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link004093
theorem row0400_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 400 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨516, row0400_letter1⟩
  · exact ⟨516, row0400_letter3⟩
  · exact ⟨276, row0400_letter0⟩
  · exact ⟨402, row0400_letter4⟩


open FinitePresentationCosetLink
theorem row0401_letter3 : Link H generators (reps 401 ++ [(0, true)]) (reps 520) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link006223
theorem row0401_letter1 : Link H generators (reps 401 ++ [(0, false)]) (reps 520) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link006229
theorem row0401_letter4 : Link H generators (reps 401 ++ [(1, true)]) (reps 276) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link004096
theorem row0401_letter0 : Link H generators (reps 401 ++ [(1, false)]) (reps 402) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link004097
theorem row0401_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 401 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨520, row0401_letter1⟩
  · exact ⟨520, row0401_letter3⟩
  · exact ⟨402, row0401_letter0⟩
  · exact ⟨276, row0401_letter4⟩


open FinitePresentationCosetLink
theorem row0402_letter3 : Link H generators (reps 402 ++ [(0, true)]) (reps 521) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link006230
theorem row0402_letter1 : Link H generators (reps 402 ++ [(0, false)]) (reps 521) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link006236
theorem row0402_letter4 : Link H generators (reps 402 ++ [(1, true)]) (reps 401) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link004099
theorem row0402_letter0 : Link H generators (reps 402 ++ [(1, false)]) (reps 400) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link004106
theorem row0402_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 402 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨521, row0402_letter1⟩
  · exact ⟨521, row0402_letter3⟩
  · exact ⟨400, row0402_letter0⟩
  · exact ⟨401, row0402_letter4⟩


open FinitePresentationCosetLink
theorem row0403_letter3 : Link H generators (reps 403 ++ [(0, true)]) (reps 522) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link006237
theorem row0403_letter1 : Link H generators (reps 403 ++ [(0, false)]) (reps 522) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link006243
theorem row0403_letter4 : Link H generators (reps 403 ++ [(1, true)]) (reps 277) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link004112
theorem row0403_letter0 : Link H generators (reps 403 ++ [(1, false)]) (reps 404) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link004113
theorem row0403_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 403 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨522, row0403_letter1⟩
  · exact ⟨522, row0403_letter3⟩
  · exact ⟨404, row0403_letter0⟩
  · exact ⟨277, row0403_letter4⟩


open FinitePresentationCosetLink
theorem row0404_letter3 : Link H generators (reps 404 ++ [(0, true)]) (reps 428) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link004406
theorem row0404_letter1 : Link H generators (reps 404 ++ [(0, false)]) (reps 428) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link004403
theorem row0404_letter4 : Link H generators (reps 404 ++ [(1, true)]) (reps 403) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link004115
theorem row0404_letter0 : Link H generators (reps 404 ++ [(1, false)]) (reps 295) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link021910
theorem row0404_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 404 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨428, row0404_letter1⟩
  · exact ⟨428, row0404_letter3⟩
  · exact ⟨295, row0404_letter0⟩
  · exact ⟨403, row0404_letter4⟩


open FinitePresentationCosetLink
theorem row0405_letter3 : Link H generators (reps 405 ++ [(0, true)]) (reps 523) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link006244
theorem row0405_letter1 : Link H generators (reps 405 ++ [(0, false)]) (reps 523) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link006250
theorem row0405_letter4 : Link H generators (reps 405 ++ [(1, true)]) (reps 408) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link004147
theorem row0405_letter0 : Link H generators (reps 405 ++ [(1, false)]) (reps 278) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link004128
theorem row0405_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 405 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨523, row0405_letter1⟩
  · exact ⟨523, row0405_letter3⟩
  · exact ⟨278, row0405_letter0⟩
  · exact ⟨408, row0405_letter4⟩


open FinitePresentationCosetLink
theorem row0406_letter3 : Link H generators (reps 406 ++ [(0, true)]) (reps 346) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link022975
theorem row0406_letter1 : Link H generators (reps 406 ++ [(0, false)]) (reps 346) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link023296
theorem row0406_letter4 : Link H generators (reps 406 ++ [(1, true)]) (reps 278) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link004131
theorem row0406_letter0 : Link H generators (reps 406 ++ [(1, false)]) (reps 408) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link004135
theorem row0406_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 406 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨346, row0406_letter1⟩
  · exact ⟨346, row0406_letter3⟩
  · exact ⟨408, row0406_letter0⟩
  · exact ⟨278, row0406_letter4⟩


open FinitePresentationCosetLink
theorem row0407_letter3 : Link H generators (reps 407 ++ [(0, true)]) (reps 392) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link019017
theorem row0407_letter1 : Link H generators (reps 407 ++ [(0, false)]) (reps 392) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link019015
theorem row0407_letter4 : Link H generators (reps 407 ++ [(1, true)]) (reps 410) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link004163
theorem row0407_letter0 : Link H generators (reps 407 ++ [(1, false)]) (reps 279) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link004134
theorem row0407_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 407 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨392, row0407_letter1⟩
  · exact ⟨392, row0407_letter3⟩
  · exact ⟨279, row0407_letter0⟩
  · exact ⟨410, row0407_letter4⟩


open FinitePresentationCosetLink
theorem row0408_letter3 : Link H generators (reps 408 ++ [(0, true)]) (reps 329) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link022933
theorem row0408_letter1 : Link H generators (reps 408 ++ [(0, false)]) (reps 329) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link022932
theorem row0408_letter4 : Link H generators (reps 408 ++ [(1, true)]) (reps 406) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link004137
theorem row0408_letter0 : Link H generators (reps 408 ++ [(1, false)]) (reps 405) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link004144
theorem row0408_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 408 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨329, row0408_letter1⟩
  · exact ⟨329, row0408_letter3⟩
  · exact ⟨405, row0408_letter0⟩
  · exact ⟨406, row0408_letter4⟩


open FinitePresentationCosetLink
theorem row0409_letter3 : Link H generators (reps 409 ++ [(0, true)]) (reps 524) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link006420
theorem row0409_letter1 : Link H generators (reps 409 ++ [(0, false)]) (reps 524) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link006426
theorem row0409_letter4 : Link H generators (reps 409 ++ [(1, true)]) (reps 279) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link004150
theorem row0409_letter0 : Link H generators (reps 409 ++ [(1, false)]) (reps 410) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link004151
theorem row0409_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 409 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨524, row0409_letter1⟩
  · exact ⟨524, row0409_letter3⟩
  · exact ⟨410, row0409_letter0⟩
  · exact ⟨279, row0409_letter4⟩


open FinitePresentationCosetLink
theorem row0410_letter3 : Link H generators (reps 410 ++ [(0, true)]) (reps 364) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link020336
theorem row0410_letter1 : Link H generators (reps 410 ++ [(0, false)]) (reps 364) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link020515
theorem row0410_letter4 : Link H generators (reps 410 ++ [(1, true)]) (reps 409) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link004153
theorem row0410_letter0 : Link H generators (reps 410 ++ [(1, false)]) (reps 407) := by
  change Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link004160
theorem row0410_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 410 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨364, row0410_letter1⟩
  · exact ⟨364, row0410_letter3⟩
  · exact ⟨407, row0410_letter0⟩
  · exact ⟨409, row0410_letter4⟩


open FinitePresentationCosetLink
theorem row0411_letter3 : Link H generators (reps 411 ++ [(0, true)]) (reps 525) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link006431
theorem row0411_letter1 : Link H generators (reps 411 ++ [(0, false)]) (reps 525) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] (by decide +kernel)) link006437
theorem row0411_letter4 : Link H generators (reps 411 ++ [(1, true)]) (reps 280) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link004166
theorem row0411_letter0 : Link H generators (reps 411 ++ [(1, false)]) (reps 412) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link004167
theorem row0411_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 411 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨525, row0411_letter1⟩
  · exact ⟨525, row0411_letter3⟩
  · exact ⟨412, row0411_letter0⟩
  · exact ⟨280, row0411_letter4⟩


open FinitePresentationCosetLink
theorem row0412_letter3 : Link H generators (reps 412 ++ [(0, true)]) (reps 526) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link006438
theorem row0412_letter1 : Link H generators (reps 412 ++ [(0, false)]) (reps 526) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link006444
theorem row0412_letter4 : Link H generators (reps 412 ++ [(1, true)]) (reps 411) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link004169
theorem row0412_letter0 : Link H generators (reps 412 ++ [(1, false)]) (reps 365) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link004177
theorem row0412_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 412 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨526, row0412_letter1⟩
  · exact ⟨526, row0412_letter3⟩
  · exact ⟨365, row0412_letter0⟩
  · exact ⟨411, row0412_letter4⟩


open FinitePresentationCosetLink
theorem row0413_letter3 : Link H generators (reps 413 ++ [(0, true)]) (reps 325) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link022610
theorem row0413_letter1 : Link H generators (reps 413 ++ [(0, false)]) (reps 325) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link022943
theorem row0413_letter4 : Link H generators (reps 413 ++ [(1, true)]) (reps 284) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] (by decide +kernel)) link004187
theorem row0413_letter0 : Link H generators (reps 413 ++ [(1, false)]) (reps 414) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link004188
theorem row0413_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 413 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨325, row0413_letter1⟩
  · exact ⟨325, row0413_letter3⟩
  · exact ⟨414, row0413_letter0⟩
  · exact ⟨284, row0413_letter4⟩


open FinitePresentationCosetLink
theorem row0414_letter3 : Link H generators (reps 414 ++ [(0, true)]) (reps 527) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link006456
theorem row0414_letter1 : Link H generators (reps 414 ++ [(0, false)]) (reps 527) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link006462
theorem row0414_letter4 : Link H generators (reps 414 ++ [(1, true)]) (reps 413) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link004190
theorem row0414_letter0 : Link H generators (reps 414 ++ [(1, false)]) (reps 290) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link022496
theorem row0414_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 414 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨527, row0414_letter1⟩
  · exact ⟨527, row0414_letter3⟩
  · exact ⟨290, row0414_letter0⟩
  · exact ⟨413, row0414_letter4⟩


open FinitePresentationCosetLink
theorem row0415_letter3 : Link H generators (reps 415 ++ [(0, true)]) (reps 434) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link021914
theorem row0415_letter1 : Link H generators (reps 415 ++ [(0, false)]) (reps 434) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link022255
theorem row0415_letter4 : Link H generators (reps 415 ++ [(1, true)]) (reps 416) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link004202
theorem row0415_letter0 : Link H generators (reps 415 ++ [(1, false)]) (reps 285) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link004201
theorem row0415_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 415 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨434, row0415_letter1⟩
  · exact ⟨434, row0415_letter3⟩
  · exact ⟨285, row0415_letter0⟩
  · exact ⟨416, row0415_letter4⟩


end SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
