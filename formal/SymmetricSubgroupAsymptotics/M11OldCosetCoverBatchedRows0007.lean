import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0094
import Mathlib.Tactic.FinCases

set_option maxRecDepth 4096

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
open FinitePresentationCosetLink
theorem row0224_letter3 : Link H generators (reps 224 ++ [(0, true)]) (reps 310) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] (by decide +kernel)) link003103
theorem row0224_letter1 : Link H generators (reps 224 ++ [(0, false)]) (reps 310) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, false)] (by decide +kernel)) link003109
theorem row0224_letter4 : Link H generators (reps 224 ++ [(1, true)]) (reps 137) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] (by decide +kernel)) link002095
theorem row0224_letter0 : Link H generators (reps 224 ++ [(1, false)]) (reps 222) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link002092
theorem row0224_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 224 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨310, row0224_letter1⟩
  · exact ⟨310, row0224_letter3⟩
  · exact ⟨222, row0224_letter0⟩
  · exact ⟨137, row0224_letter4⟩


open FinitePresentationCosetLink
theorem row0225_letter3 : Link H generators (reps 225 ++ [(0, true)]) (reps 311) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link003110
theorem row0225_letter1 : Link H generators (reps 225 ++ [(0, false)]) (reps 311) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link003116
theorem row0225_letter4 : Link H generators (reps 225 ++ [(1, true)]) (reps 227) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link002117
theorem row0225_letter0 : Link H generators (reps 225 ++ [(1, false)]) (reps 136) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link002101
theorem row0225_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 225 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨311, row0225_letter1⟩
  · exact ⟨311, row0225_letter3⟩
  · exact ⟨136, row0225_letter0⟩
  · exact ⟨227, row0225_letter4⟩


open FinitePresentationCosetLink
theorem row0226_letter3 : Link H generators (reps 226 ++ [(0, true)]) (reps 312) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link003117
theorem row0226_letter1 : Link H generators (reps 226 ++ [(0, false)]) (reps 312) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link003123
theorem row0226_letter4 : Link H generators (reps 226 ++ [(1, true)]) (reps 136) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link002104
theorem row0226_letter0 : Link H generators (reps 226 ++ [(1, false)]) (reps 227) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link002105
theorem row0226_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 226 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨312, row0226_letter1⟩
  · exact ⟨312, row0226_letter3⟩
  · exact ⟨227, row0226_letter0⟩
  · exact ⟨136, row0226_letter4⟩


open FinitePresentationCosetLink
theorem row0227_letter3 : Link H generators (reps 227 ++ [(0, true)]) (reps 313) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link003124
theorem row0227_letter1 : Link H generators (reps 227 ++ [(0, false)]) (reps 313) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link003130
theorem row0227_letter4 : Link H generators (reps 227 ++ [(1, true)]) (reps 226) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link002107
theorem row0227_letter0 : Link H generators (reps 227 ++ [(1, false)]) (reps 225) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link002114
theorem row0227_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 227 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨313, row0227_letter1⟩
  · exact ⟨313, row0227_letter3⟩
  · exact ⟨225, row0227_letter0⟩
  · exact ⟨226, row0227_letter4⟩


open FinitePresentationCosetLink
theorem row0228_letter3 : Link H generators (reps 228 ++ [(0, true)]) (reps 314) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link003131
theorem row0228_letter1 : Link H generators (reps 228 ++ [(0, false)]) (reps 314) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link003137
theorem row0228_letter4 : Link H generators (reps 228 ++ [(1, true)]) (reps 231) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link002143
theorem row0228_letter0 : Link H generators (reps 228 ++ [(1, false)]) (reps 138) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link002120
theorem row0228_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 228 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨314, row0228_letter1⟩
  · exact ⟨314, row0228_letter3⟩
  · exact ⟨138, row0228_letter0⟩
  · exact ⟨231, row0228_letter4⟩


open FinitePresentationCosetLink
theorem row0229_letter3 : Link H generators (reps 229 ++ [(0, true)]) (reps 315) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link003138
theorem row0229_letter1 : Link H generators (reps 229 ++ [(0, false)]) (reps 315) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link003144
theorem row0229_letter4 : Link H generators (reps 229 ++ [(1, true)]) (reps 138) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link002123
theorem row0229_letter0 : Link H generators (reps 229 ++ [(1, false)]) (reps 231) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link002131
theorem row0229_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 229 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨315, row0229_letter1⟩
  · exact ⟨315, row0229_letter3⟩
  · exact ⟨231, row0229_letter0⟩
  · exact ⟨138, row0229_letter4⟩


open FinitePresentationCosetLink
theorem row0230_letter3 : Link H generators (reps 230 ++ [(0, true)]) (reps 139) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link002127
theorem row0230_letter1 : Link H generators (reps 230 ++ [(0, false)]) (reps 139) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link002126
theorem row0230_letter4 : Link H generators (reps 230 ++ [(1, true)]) (reps 232) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link002144
theorem row0230_letter0 : Link H generators (reps 230 ++ [(1, false)]) (reps 316) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link003145
theorem row0230_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 230 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨139, row0230_letter1⟩
  · exact ⟨139, row0230_letter3⟩
  · exact ⟨316, row0230_letter0⟩
  · exact ⟨232, row0230_letter4⟩


open FinitePresentationCosetLink
theorem row0231_letter3 : Link H generators (reps 231 ++ [(0, true)]) (reps 282) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link023188
theorem row0231_letter1 : Link H generators (reps 231 ++ [(0, false)]) (reps 282) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] (by decide +kernel)) link023186
theorem row0231_letter4 : Link H generators (reps 231 ++ [(1, true)]) (reps 229) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link002133
theorem row0231_letter0 : Link H generators (reps 231 ++ [(1, false)]) (reps 228) := by
  change Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] (by decide +kernel)) link002140
theorem row0231_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 231 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨282, row0231_letter1⟩
  · exact ⟨282, row0231_letter3⟩
  · exact ⟨228, row0231_letter0⟩
  · exact ⟨229, row0231_letter4⟩


open FinitePresentationCosetLink
theorem row0232_letter3 : Link H generators (reps 232 ++ [(0, true)]) (reps 205) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link002166
theorem row0232_letter1 : Link H generators (reps 232 ++ [(0, false)]) (reps 205) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link002175
theorem row0232_letter4 : Link H generators (reps 232 ++ [(1, true)]) (reps 317) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link003160
theorem row0232_letter0 : Link H generators (reps 232 ++ [(1, false)]) (reps 230) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link002146
theorem row0232_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 232 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨205, row0232_letter1⟩
  · exact ⟨205, row0232_letter3⟩
  · exact ⟨230, row0232_letter0⟩
  · exact ⟨317, row0232_letter4⟩


open FinitePresentationCosetLink
theorem row0233_letter3 : Link H generators (reps 233 ++ [(0, true)]) (reps 140) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link002179
theorem row0233_letter1 : Link H generators (reps 233 ++ [(0, false)]) (reps 140) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link002178
theorem row0233_letter4 : Link H generators (reps 233 ++ [(1, true)]) (reps 318) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link003193
theorem row0233_letter0 : Link H generators (reps 233 ++ [(1, false)]) (reps 319) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link003196
theorem row0233_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 233 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨140, row0233_letter1⟩
  · exact ⟨140, row0233_letter3⟩
  · exact ⟨319, row0233_letter0⟩
  · exact ⟨318, row0233_letter4⟩


open FinitePresentationCosetLink
theorem row0234_letter3 : Link H generators (reps 234 ++ [(0, true)]) (reps 141) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link002186
theorem row0234_letter1 : Link H generators (reps 234 ++ [(0, false)]) (reps 141) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link002185
theorem row0234_letter4 : Link H generators (reps 234 ++ [(1, true)]) (reps 321) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link003212
theorem row0234_letter0 : Link H generators (reps 234 ++ [(1, false)]) (reps 322) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link003215
theorem row0234_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 234 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨141, row0234_letter1⟩
  · exact ⟨141, row0234_letter3⟩
  · exact ⟨322, row0234_letter0⟩
  · exact ⟨321, row0234_letter4⟩


open FinitePresentationCosetLink
theorem row0235_letter3 : Link H generators (reps 235 ++ [(0, true)]) (reps 143) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link002193
theorem row0235_letter1 : Link H generators (reps 235 ++ [(0, false)]) (reps 143) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link002192
theorem row0235_letter4 : Link H generators (reps 235 ++ [(1, true)]) (reps 236) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link002197
theorem row0235_letter0 : Link H generators (reps 235 ++ [(1, false)]) (reps 324) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link003231
theorem row0235_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 235 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨143, row0235_letter1⟩
  · exact ⟨143, row0235_letter3⟩
  · exact ⟨324, row0235_letter0⟩
  · exact ⟨236, row0235_letter4⟩


open FinitePresentationCosetLink
theorem row0236_letter3 : Link H generators (reps 236 ++ [(0, true)]) (reps 218) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link002219
theorem row0236_letter1 : Link H generators (reps 236 ++ [(0, false)]) (reps 218) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link002255
theorem row0236_letter4 : Link H generators (reps 236 ++ [(1, true)]) (reps 325) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link003246
theorem row0236_letter0 : Link H generators (reps 236 ++ [(1, false)]) (reps 235) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link002199
theorem row0236_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 236 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨218, row0236_letter1⟩
  · exact ⟨218, row0236_letter3⟩
  · exact ⟨235, row0236_letter0⟩
  · exact ⟨325, row0236_letter4⟩


open FinitePresentationCosetLink
theorem row0237_letter3 : Link H generators (reps 237 ++ [(0, true)]) (reps 144) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link002262
theorem row0237_letter1 : Link H generators (reps 237 ++ [(0, false)]) (reps 144) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link002261
theorem row0237_letter4 : Link H generators (reps 237 ++ [(1, true)]) (reps 326) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link003247
theorem row0237_letter0 : Link H generators (reps 237 ++ [(1, false)]) (reps 327) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link003250
theorem row0237_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 237 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨144, row0237_letter1⟩
  · exact ⟨144, row0237_letter3⟩
  · exact ⟨327, row0237_letter0⟩
  · exact ⟨326, row0237_letter4⟩


open FinitePresentationCosetLink
theorem row0238_letter3 : Link H generators (reps 238 ++ [(0, true)]) (reps 145) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link002269
theorem row0238_letter1 : Link H generators (reps 238 ++ [(0, false)]) (reps 145) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link002268
theorem row0238_letter4 : Link H generators (reps 238 ++ [(1, true)]) (reps 256) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link021935
theorem row0238_letter0 : Link H generators (reps 238 ++ [(1, false)]) (reps 329) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link003266
theorem row0238_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 238 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨145, row0238_letter1⟩
  · exact ⟨145, row0238_letter3⟩
  · exact ⟨329, row0238_letter0⟩
  · exact ⟨256, row0238_letter4⟩


open FinitePresentationCosetLink
theorem row0239_letter3 : Link H generators (reps 239 ++ [(0, true)]) (reps 146) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link002276
theorem row0239_letter1 : Link H generators (reps 239 ++ [(0, false)]) (reps 146) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link002275
theorem row0239_letter4 : Link H generators (reps 239 ++ [(1, true)]) (reps 331) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link003282
theorem row0239_letter0 : Link H generators (reps 239 ++ [(1, false)]) (reps 333) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link003323
theorem row0239_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 239 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨146, row0239_letter1⟩
  · exact ⟨146, row0239_letter3⟩
  · exact ⟨333, row0239_letter0⟩
  · exact ⟨331, row0239_letter4⟩


open FinitePresentationCosetLink
theorem row0240_letter3 : Link H generators (reps 240 ++ [(0, true)]) (reps 147) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link002283
theorem row0240_letter1 : Link H generators (reps 240 ++ [(0, false)]) (reps 147) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link002282
theorem row0240_letter4 : Link H generators (reps 240 ++ [(1, true)]) (reps 244) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link002352
theorem row0240_letter0 : Link H generators (reps 240 ++ [(1, false)]) (reps 243) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link002339
theorem row0240_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 240 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨147, row0240_letter1⟩
  · exact ⟨147, row0240_letter3⟩
  · exact ⟨243, row0240_letter0⟩
  · exact ⟨244, row0240_letter4⟩


open FinitePresentationCosetLink
theorem row0241_letter3 : Link H generators (reps 241 ++ [(0, true)]) (reps 148) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link002294
theorem row0241_letter1 : Link H generators (reps 241 ++ [(0, false)]) (reps 148) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link002293
theorem row0241_letter4 : Link H generators (reps 241 ++ [(1, true)]) (reps 335) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link003339
theorem row0241_letter0 : Link H generators (reps 241 ++ [(1, false)]) (reps 336) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link003349
theorem row0241_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 241 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨148, row0241_letter1⟩
  · exact ⟨148, row0241_letter3⟩
  · exact ⟨336, row0241_letter0⟩
  · exact ⟨335, row0241_letter4⟩


open FinitePresentationCosetLink
theorem row0242_letter3 : Link H generators (reps 242 ++ [(0, true)]) (reps 149) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link002301
theorem row0242_letter1 : Link H generators (reps 242 ++ [(0, false)]) (reps 149) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link002300
theorem row0242_letter4 : Link H generators (reps 242 ++ [(1, true)]) (reps 243) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link002305
theorem row0242_letter0 : Link H generators (reps 242 ++ [(1, false)]) (reps 244) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link002340
theorem row0242_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 242 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨149, row0242_letter1⟩
  · exact ⟨149, row0242_letter3⟩
  · exact ⟨244, row0242_letter0⟩
  · exact ⟨243, row0242_letter4⟩


open FinitePresentationCosetLink
theorem row0243_letter3 : Link H generators (reps 243 ++ [(0, true)]) (reps 338) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] (by decide +kernel)) link003365
theorem row0243_letter1 : Link H generators (reps 243 ++ [(0, false)]) (reps 338) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] (by decide +kernel)) link003371
theorem row0243_letter4 : Link H generators (reps 243 ++ [(1, true)]) (reps 240) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link002336
theorem row0243_letter0 : Link H generators (reps 243 ++ [(1, false)]) (reps 242) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link002307
theorem row0243_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 243 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨338, row0243_letter1⟩
  · exact ⟨338, row0243_letter3⟩
  · exact ⟨242, row0243_letter0⟩
  · exact ⟨240, row0243_letter4⟩


open FinitePresentationCosetLink
theorem row0244_letter3 : Link H generators (reps 244 ++ [(0, true)]) (reps 339) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] (by decide +kernel)) link003372
theorem row0244_letter1 : Link H generators (reps 244 ++ [(0, false)]) (reps 339) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] (by decide +kernel)) link003378
theorem row0244_letter4 : Link H generators (reps 244 ++ [(1, true)]) (reps 242) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] (by decide +kernel)) link002342
theorem row0244_letter0 : Link H generators (reps 244 ++ [(1, false)]) (reps 240) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link002349
theorem row0244_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 244 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨339, row0244_letter1⟩
  · exact ⟨339, row0244_letter3⟩
  · exact ⟨240, row0244_letter0⟩
  · exact ⟨242, row0244_letter4⟩


open FinitePresentationCosetLink
theorem row0245_letter3 : Link H generators (reps 245 ++ [(0, true)]) (reps 150) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link002356
theorem row0245_letter1 : Link H generators (reps 245 ++ [(0, false)]) (reps 150) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link002355
theorem row0245_letter4 : Link H generators (reps 245 ++ [(1, true)]) (reps 340) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link003379
theorem row0245_letter0 : Link H generators (reps 245 ++ [(1, false)]) (reps 341) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link003382
theorem row0245_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 245 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨150, row0245_letter1⟩
  · exact ⟨150, row0245_letter3⟩
  · exact ⟨341, row0245_letter0⟩
  · exact ⟨340, row0245_letter4⟩


open FinitePresentationCosetLink
theorem row0246_letter3 : Link H generators (reps 246 ++ [(0, true)]) (reps 151) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link002363
theorem row0246_letter1 : Link H generators (reps 246 ++ [(0, false)]) (reps 151) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link002362
theorem row0246_letter4 : Link H generators (reps 246 ++ [(1, true)]) (reps 342) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link003385
theorem row0246_letter0 : Link H generators (reps 246 ++ [(1, false)]) (reps 345) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link003431
theorem row0246_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 246 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨151, row0246_letter1⟩
  · exact ⟨151, row0246_letter3⟩
  · exact ⟨345, row0246_letter0⟩
  · exact ⟨342, row0246_letter4⟩


open FinitePresentationCosetLink
theorem row0247_letter3 : Link H generators (reps 247 ++ [(0, true)]) (reps 152) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link002370
theorem row0247_letter1 : Link H generators (reps 247 ++ [(0, false)]) (reps 152) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link002369
theorem row0247_letter4 : Link H generators (reps 247 ++ [(1, true)]) (reps 303) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link018329
theorem row0247_letter0 : Link H generators (reps 247 ++ [(1, false)]) (reps 347) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link003447
theorem row0247_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 247 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨152, row0247_letter1⟩
  · exact ⟨152, row0247_letter3⟩
  · exact ⟨347, row0247_letter0⟩
  · exact ⟨303, row0247_letter4⟩


open FinitePresentationCosetLink
theorem row0248_letter3 : Link H generators (reps 248 ++ [(0, true)]) (reps 155) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] (by decide +kernel)) link002377
theorem row0248_letter1 : Link H generators (reps 248 ++ [(0, false)]) (reps 155) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link002376
theorem row0248_letter4 : Link H generators (reps 248 ++ [(1, true)]) (reps 349) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] (by decide +kernel)) link003463
theorem row0248_letter0 : Link H generators (reps 248 ++ [(1, false)]) (reps 350) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] (by decide +kernel)) link003466
theorem row0248_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 248 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨155, row0248_letter1⟩
  · exact ⟨155, row0248_letter3⟩
  · exact ⟨350, row0248_letter0⟩
  · exact ⟨349, row0248_letter4⟩


open FinitePresentationCosetLink
theorem row0249_letter3 : Link H generators (reps 249 ++ [(0, true)]) (reps 156) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link002384
theorem row0249_letter1 : Link H generators (reps 249 ++ [(0, false)]) (reps 156) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] (by decide +kernel)) link002383
theorem row0249_letter4 : Link H generators (reps 249 ++ [(1, true)]) (reps 352) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link003482
theorem row0249_letter0 : Link H generators (reps 249 ++ [(1, false)]) (reps 353) := by
  change Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link003485
theorem row0249_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 249 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨156, row0249_letter1⟩
  · exact ⟨156, row0249_letter3⟩
  · exact ⟨353, row0249_letter0⟩
  · exact ⟨352, row0249_letter4⟩


open FinitePresentationCosetLink
theorem row0250_letter3 : Link H generators (reps 250 ++ [(0, true)]) (reps 159) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link002395
theorem row0250_letter1 : Link H generators (reps 250 ++ [(0, false)]) (reps 159) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link002394
theorem row0250_letter4 : Link H generators (reps 250 ++ [(1, true)]) (reps 355) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link003501
theorem row0250_letter0 : Link H generators (reps 250 ++ [(1, false)]) (reps 356) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link003514
theorem row0250_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 250 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨159, row0250_letter1⟩
  · exact ⟨159, row0250_letter3⟩
  · exact ⟨356, row0250_letter0⟩
  · exact ⟨355, row0250_letter4⟩


open FinitePresentationCosetLink
theorem row0251_letter3 : Link H generators (reps 251 ++ [(0, true)]) (reps 160) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] (by decide +kernel)) link002402
theorem row0251_letter1 : Link H generators (reps 251 ++ [(0, false)]) (reps 160) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] (by decide +kernel)) link002401
theorem row0251_letter4 : Link H generators (reps 251 ++ [(1, true)]) (reps 358) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] (by decide +kernel)) link003530
theorem row0251_letter0 : Link H generators (reps 251 ++ [(1, false)]) (reps 359) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] (by decide +kernel)) link003533
theorem row0251_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 251 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨160, row0251_letter1⟩
  · exact ⟨160, row0251_letter3⟩
  · exact ⟨359, row0251_letter0⟩
  · exact ⟨358, row0251_letter4⟩


open FinitePresentationCosetLink
theorem row0252_letter3 : Link H generators (reps 252 ++ [(0, true)]) (reps 162) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(0, true)] (by decide +kernel)) link002409
theorem row0252_letter1 : Link H generators (reps 252 ++ [(0, false)]) (reps 162) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] (by decide +kernel)) link002408
theorem row0252_letter4 : Link H generators (reps 252 ++ [(1, true)]) (reps 253) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link002413
theorem row0252_letter0 : Link H generators (reps 252 ++ [(1, false)]) (reps 255) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, false)] (by decide +kernel)) link002553
theorem row0252_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 252 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨162, row0252_letter1⟩
  · exact ⟨162, row0252_letter3⟩
  · exact ⟨255, row0252_letter0⟩
  · exact ⟨253, row0252_letter4⟩


open FinitePresentationCosetLink
theorem row0253_letter3 : Link H generators (reps 253 ++ [(0, true)]) (reps 175) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true)] (by decide +kernel)) link002447
theorem row0253_letter1 : Link H generators (reps 253 ++ [(0, false)]) (reps 175) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(0, false)] (by decide +kernel)) link002483
theorem row0253_letter4 : Link H generators (reps 253 ++ [(1, true)]) (reps 254) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link002487
theorem row0253_letter0 : Link H generators (reps 253 ++ [(1, false)]) (reps 252) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true)] (by decide +kernel)) link002415
theorem row0253_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 253 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨175, row0253_letter1⟩
  · exact ⟨175, row0253_letter3⟩
  · exact ⟨252, row0253_letter0⟩
  · exact ⟨254, row0253_letter4⟩


open FinitePresentationCosetLink
theorem row0254_letter3 : Link H generators (reps 254 ++ [(0, true)]) (reps 168) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true)] (by decide +kernel)) link002504
theorem row0254_letter1 : Link H generators (reps 254 ++ [(0, false)]) (reps 168) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, false)] (by decide +kernel)) link002541
theorem row0254_letter4 : Link H generators (reps 254 ++ [(1, true)]) (reps 255) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true)] (by decide +kernel)) link002545
theorem row0254_letter0 : Link H generators (reps 254 ++ [(1, false)]) (reps 253) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true)] (by decide +kernel)) link002489
theorem row0254_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 254 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨168, row0254_letter1⟩
  · exact ⟨168, row0254_letter3⟩
  · exact ⟨253, row0254_letter0⟩
  · exact ⟨255, row0254_letter4⟩


open FinitePresentationCosetLink
theorem row0255_letter3 : Link H generators (reps 255 ++ [(0, true)]) (reps 201) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)] (by decide +kernel)) link022588
theorem row0255_letter1 : Link H generators (reps 255 ++ [(0, false)]) (reps 201) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] (by decide +kernel)) link022584
theorem row0255_letter4 : Link H generators (reps 255 ++ [(1, true)]) (reps 252) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, true)] (by decide +kernel)) link002550
theorem row0255_letter0 : Link H generators (reps 255 ++ [(1, false)]) (reps 254) := by
  change Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)]
  exact trans (free H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] (by decide +kernel)) link002547
theorem row0255_edges (a : Fin 2 × Bool) : ∃ j : Fin 720, Link H generators (reps 255 ++ [a]) (reps j) := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨201, row0255_letter1⟩
  · exact ⟨201, row0255_letter3⟩
  · exact ⟨254, row0255_letter0⟩
  · exact ⟨252, row0255_letter4⟩


end SymmetricSubgroupAsymptotics.M11OldCosetCover.BatchedRows
