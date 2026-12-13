module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourE6MiddleWeylColumnCertificate
section

@[expose] public section

/-! Selected column 1 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn01
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1},
    {1}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 1 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn01

end

end

section

@[expose] public section

/-! Selected column 2 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn02
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2},
    {2}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 2 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn02

end

end

section

@[expose] public section

/-! Selected column 3 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn03
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {3},
    {3},
    {3},
    {3},
    {3,4},
    {4},
    {4},
    {4,5},
    {5},
    {5},
    {5,6},
    {6},
    {6}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {3},
    {3},
    {3},
    {3},
    {3,4},
    {3,4,5},
    {3,5},
    {3,5},
    {3,5},
    {3,4,5,6},
    {3,5},
    {3,5},
    {3,4,5,6},
    {3,4,6},
    {3,4,6},
    {3,4,5,6},
    {3,5},
    {3,5},
    {3,4,5,6},
    {3,4,6},
    {3,4,6},
    {3,4,5,6},
    {3,5},
    {3,5},
    {3,4,5,6},
    {3,4,6},
    {3,6},
    {3,5,6},
    {3,4,5},
    {3,4},
    {3},
    {3},
    {3},
    {3},
    {3,4},
    {4},
    {4},
    {4,5},
    {5},
    {5},
    {5,6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {5,6},
    {5},
    {5},
    {5,6},
    {6},
    {6}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 3 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn03

end

end

section

@[expose] public section

/-! Selected column 4 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn04
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {4},
    {4,5},
    {5},
    {5},
    {5,6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {5,6},
    {5}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {4},
    {4,5},
    {5},
    {5},
    {5,6},
    {5,6},
    {4,5,6},
    {4,6},
    {4,5,6},
    {4,5},
    {4,5,6},
    {3,4,6},
    {3,6},
    {3,6},
    {3,6},
    {3,6},
    {3,4,6},
    {4,5,6},
    {4,5},
    {4},
    {4},
    {4,5},
    {4,5,6},
    {3,4,6},
    {3,6},
    {3,6},
    {3,4,6},
    {4,5,6},
    {4,5},
    {4},
    {4},
    {4,5},
    {5},
    {5},
    {5,6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {5,6},
    {5},
    {5},
    {4,5},
    {4},
    {4},
    {4,5},
    {5},
    {5},
    {5,6},
    {6},
    {6},
    {6},
    {6},
    {5,6},
    {5}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 4 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn04

end

end

section

@[expose] public section

/-! Selected column 5 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn05
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {5},
    {5},
    {4,5},
    {4},
    {4},
    {3,4},
    {3},
    {3},
    {3},
    {3},
    {3,4},
    {4},
    {4}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {5},
    {5},
    {4,5},
    {4},
    {4},
    {4,5},
    {5},
    {5},
    {5},
    {5,6},
    {5},
    {5},
    {5,6},
    {5,6},
    {4,5,6},
    {4,6},
    {4,6},
    {3,4,5,6},
    {3,5},
    {3,5},
    {3,4,5},
    {3,4},
    {3},
    {3},
    {3,4},
    {3,4,5},
    {3,5,6},
    {3,6},
    {3,4,6},
    {3,4,5,6},
    {3,5},
    {3,5},
    {3,4,5},
    {3,4},
    {3},
    {3},
    {3,4},
    {3,4,5},
    {3,5},
    {3,5},
    {3,4,5,6},
    {4,6},
    {4,6},
    {4,5,6},
    {5,6},
    {5,6},
    {5},
    {5},
    {4,5},
    {4},
    {4},
    {3,4},
    {3},
    {3},
    {3,4},
    {4},
    {4}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 5 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn05

end

end

section

@[expose] public section

/-! Selected column 6 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn06
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {6},
    {6},
    {6},
    {6},
    {6},
    {5,6},
    {5},
    {5},
    {4,5},
    {4},
    {4},
    {3,4},
    {3}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {6},
    {5,6},
    {5},
    {5},
    {4,5},
    {4},
    {4},
    {3,4},
    {3},
    {3},
    {3},
    {3},
    {3,4},
    {4},
    {4},
    {4,5},
    {4,5,6},
    {3,4,6},
    {3,6},
    {3,6},
    {3,4,6},
    {3,4,5,6},
    {3,5,6},
    {3,5,6},
    {3,4,5},
    {4,5},
    {4,5,6},
    {4,6},
    {4,6},
    {4,5,6},
    {4,5},
    {3,4,5},
    {3,5,6},
    {3,5,6},
    {3,4,5,6},
    {3,4,6},
    {3,6},
    {3,6},
    {3,6},
    {3,6},
    {3,4,6},
    {4,5,6},
    {4,5},
    {4},
    {4},
    {3,4},
    {3}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 6 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn06

end

end

section

@[expose] public section

/-! Selected column 7 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn07
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {7},
    {7},
    {7},
    {7},
    {7,8},
    {8},
    {8},
    {8,9},
    {9},
    {9},
    {9,10},
    {10},
    {10}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {7},
    {7},
    {7},
    {7},
    {7,8},
    {7,8,9},
    {7,9},
    {7,9},
    {7,9},
    {7,8,9,10},
    {7,9},
    {7,9},
    {7,8,9,10},
    {7,8,10},
    {7,8,10},
    {7,8,9,10},
    {7,9},
    {7,9},
    {7,8,9,10},
    {7,8,10},
    {7,8,10},
    {7,8,9,10},
    {7,9},
    {7,9},
    {7,8,9,10},
    {7,8,10},
    {7,10},
    {7,9,10},
    {7,8,9},
    {7,8},
    {7},
    {7},
    {7},
    {7},
    {7,8},
    {8},
    {8},
    {8,9},
    {9},
    {9},
    {9,10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {9,10},
    {9},
    {9},
    {9,10},
    {10},
    {10}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 7 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn07

end

end

section

@[expose] public section

/-! Selected column 8 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn08
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {8},
    {8,9},
    {9},
    {9},
    {9,10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {9,10},
    {9}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {8},
    {8,9},
    {9},
    {9},
    {9,10},
    {9,10},
    {8,9,10},
    {8,10},
    {8,9,10},
    {8,9},
    {8,9,10},
    {7,8,10},
    {7,10},
    {7,10},
    {7,10},
    {7,10},
    {7,8,10},
    {8,9,10},
    {8,9},
    {8},
    {8},
    {8,9},
    {8,9,10},
    {7,8,10},
    {7,10},
    {7,10},
    {7,8,10},
    {8,9,10},
    {8,9},
    {8},
    {8},
    {8,9},
    {9},
    {9},
    {9,10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {9,10},
    {9},
    {9},
    {8,9},
    {8},
    {8},
    {8,9},
    {9},
    {9},
    {9,10},
    {10},
    {10},
    {10},
    {10},
    {9,10},
    {9}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 8 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn08

end

end

section

@[expose] public section

/-! Selected column 9 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn09
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {9},
    {9},
    {8,9},
    {8},
    {8},
    {7,8},
    {7},
    {7},
    {7},
    {7},
    {7,8},
    {8},
    {8}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {9},
    {9},
    {8,9},
    {8},
    {8},
    {8,9},
    {9},
    {9},
    {9},
    {9,10},
    {9},
    {9},
    {9,10},
    {9,10},
    {8,9,10},
    {8,10},
    {8,10},
    {7,8,9,10},
    {7,9},
    {7,9},
    {7,8,9},
    {7,8},
    {7},
    {7},
    {7,8},
    {7,8,9},
    {7,9,10},
    {7,10},
    {7,8,10},
    {7,8,9,10},
    {7,9},
    {7,9},
    {7,8,9},
    {7,8},
    {7},
    {7},
    {7,8},
    {7,8,9},
    {7,9},
    {7,9},
    {7,8,9,10},
    {8,10},
    {8,10},
    {8,9,10},
    {9,10},
    {9,10},
    {9},
    {9},
    {8,9},
    {8},
    {8},
    {7,8},
    {7},
    {7},
    {7,8},
    {8},
    {8}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 9 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn09

end

end

section

@[expose] public section

/-! Selected column 10 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn10
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {10},
    {10},
    {10},
    {10},
    {10},
    {9,10},
    {9},
    {9},
    {8,9},
    {8},
    {8},
    {7,8},
    {7}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {10},
    {9,10},
    {9},
    {9},
    {8,9},
    {8},
    {8},
    {7,8},
    {7},
    {7},
    {7},
    {7},
    {7,8},
    {8},
    {8},
    {8,9},
    {8,9,10},
    {7,8,10},
    {7,10},
    {7,10},
    {7,8,10},
    {7,8,9,10},
    {7,9,10},
    {7,9,10},
    {7,8,9},
    {8,9},
    {8,9,10},
    {8,10},
    {8,10},
    {8,9,10},
    {8,9},
    {7,8,9},
    {7,9,10},
    {7,9,10},
    {7,8,9,10},
    {7,8,10},
    {7,10},
    {7,10},
    {7,10},
    {7,10},
    {7,8,10},
    {8,9,10},
    {8,9},
    {8},
    {8},
    {7,8},
    {7}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 10 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn10

end

end

section

@[expose] public section

/-! Selected column 11 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn11
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11},
    {11}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 11 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn11

end

end

section

@[expose] public section

/-! Selected column 12 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn12
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {12},
    {12,13},
    {13},
    {13},
    {1,13,15},
    {15},
    {15},
    {15,17},
    {17},
    {17},
    {17},
    {17},
    {17}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {12},
    {12,13},
    {13},
    {13},
    {1,13,15},
    {1,13,15,17},
    {1,12,13,17},
    {1,12,17},
    {1,12,13,17},
    {12,13,15,17},
    {1,12,13,17},
    {1,12,13,17},
    {12,13,15,17},
    {12,15},
    {12,15},
    {12,13,15,17},
    {1,12,13,17},
    {1,12,13,17},
    {12,13,15,17},
    {12,15},
    {12,15},
    {12,13,15,17},
    {1,12,13,17},
    {1,12,13,17},
    {12,13,15,17},
    {12,15},
    {12,15},
    {1,12,13,15},
    {12,13},
    {12},
    {12},
    {12,13},
    {13},
    {13},
    {1,13,15},
    {15},
    {15},
    {15,17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {15,17},
    {15},
    {15},
    {15,17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {17}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 12 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn12

end

end

section

@[expose] public section

/-! Selected column 13 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn13
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {13},
    {13},
    {12,13},
    {12},
    {12},
    {12},
    {12},
    {12,13},
    {13},
    {13},
    {1,13,15},
    {15},
    {15}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {13},
    {13},
    {12,13},
    {12},
    {12},
    {12,13},
    {13},
    {13},
    {13},
    {1,13,15},
    {13},
    {13},
    {1,13,15},
    {1,13,15,17},
    {1,12,13,17},
    {1,12,17},
    {1,12,17},
    {1,12,17},
    {1,12,17},
    {1,12,13,17},
    {1,13,15,17},
    {1,13,15},
    {13},
    {13},
    {1,13,15},
    {1,13,15,17},
    {13,17},
    {13,17},
    {1,13,15,17},
    {1,13,15},
    {13},
    {13},
    {12,13},
    {12},
    {12},
    {12},
    {12},
    {12,13},
    {13},
    {13},
    {1,13,15},
    {15},
    {15},
    {15,17},
    {17},
    {17},
    {17},
    {17},
    {15,17},
    {15},
    {15},
    {1,13,15},
    {13},
    {13},
    {1,13,15},
    {15},
    {15}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 13 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn13

end

end

section

@[expose] public section

/-! Selected column 14 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn14
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {14},
    {14},
    {14},
    {14},
    {14,16},
    {16},
    {16},
    {16,18},
    {18},
    {18},
    {18,19},
    {19},
    {19}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {14},
    {14},
    {14},
    {14},
    {14,16},
    {14,16,18},
    {14,18},
    {14,18},
    {14,18},
    {14,16,18,19},
    {14,18},
    {14,18},
    {14,16,18,19},
    {14,16,19},
    {14,16,19},
    {14,16,18,19},
    {14,18},
    {14,18},
    {14,16,18,19},
    {14,16,19},
    {14,16,19},
    {14,16,18,19},
    {14,18},
    {14,18},
    {14,16,18,19},
    {14,16,19},
    {14,19},
    {14,18,19},
    {14,16,18},
    {14,16},
    {14},
    {14},
    {14},
    {14},
    {14,16},
    {16},
    {16},
    {16,18},
    {18},
    {18},
    {18,19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {18,19},
    {18},
    {18},
    {18,19},
    {19},
    {19}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 14 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn14

end

end

section

@[expose] public section

/-! Selected column 15 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn15
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {15},
    {15,17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {15,17},
    {15},
    {15},
    {1,13,15},
    {13}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {15},
    {15,17},
    {17},
    {17},
    {17},
    {17},
    {15,17},
    {15},
    {15,17},
    {15,17},
    {15,17},
    {1,13,15,17},
    {13,17},
    {13,17},
    {12,13,15,17},
    {12,15},
    {12,15},
    {1,12,13,15},
    {12,13},
    {12},
    {12},
    {12,13},
    {1,12,13,15},
    {12,15},
    {12,15},
    {12,13,15,17},
    {1,12,13,17},
    {1,12,13,17},
    {12,13,15,17},
    {12,15},
    {12,15},
    {12,13,15,17},
    {13,17},
    {13,17},
    {1,13,15,17},
    {15,17},
    {15,17},
    {15},
    {15},
    {15,17},
    {15,17},
    {1,13,15,17},
    {13,17},
    {13,17},
    {12,13,15,17},
    {12,15},
    {12,15},
    {12,13,15,17},
    {13,17},
    {13,17},
    {1,13,15,17},
    {15,17},
    {15,17},
    {15},
    {15},
    {1,13,15},
    {13}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 15 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn15

end

end

section

@[expose] public section

/-! Selected column 16 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn16
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {16},
    {16,18},
    {18},
    {18},
    {18,19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {18,19},
    {18}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {16},
    {16,18},
    {18},
    {18},
    {18,19},
    {18,19},
    {16,18,19},
    {16,19},
    {16,18,19},
    {16,18},
    {16,18,19},
    {14,16,19},
    {14,19},
    {14,19},
    {14,19},
    {14,19},
    {14,16,19},
    {16,18,19},
    {16,18},
    {16},
    {16},
    {16,18},
    {16,18,19},
    {14,16,19},
    {14,19},
    {14,19},
    {14,16,19},
    {16,18,19},
    {16,18},
    {16},
    {16},
    {16,18},
    {18},
    {18},
    {18,19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {18,19},
    {18},
    {18},
    {16,18},
    {16},
    {16},
    {16,18},
    {18},
    {18},
    {18,19},
    {19},
    {19},
    {19},
    {19},
    {18,19},
    {18}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 16 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn16

end

end

section

@[expose] public section

/-! Selected column 17 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn17
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {17},
    {17},
    {15,17},
    {15},
    {15},
    {1,13,15},
    {13},
    {13},
    {12,13},
    {12},
    {12},
    {12},
    {12}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {17},
    {17},
    {15,17},
    {15},
    {15},
    {15,17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {17},
    {15,17},
    {15},
    {15},
    {1,13,15},
    {13},
    {13},
    {12,13},
    {12},
    {12},
    {12},
    {12},
    {12,13},
    {1,12,13,15},
    {12,15},
    {12,15},
    {12,13,15,17},
    {1,12,13,17},
    {1,12,17},
    {1,12,15,17},
    {1,12,13,15},
    {12,13},
    {12,13},
    {1,12,13,15},
    {1,12,15,17},
    {1,12,17},
    {1,12,13,17},
    {12,13,15,17},
    {1,12,15,17},
    {1,12,15,17},
    {1,12,13,15},
    {1,13,15},
    {1,13,15,17},
    {13,17},
    {13,17},
    {12,13,15,17},
    {12,15},
    {12,15},
    {1,12,13,15},
    {12,13},
    {12},
    {12},
    {12},
    {12}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 17 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn17

end

end

section

@[expose] public section

/-! Selected column 18 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn18
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {18},
    {18},
    {16,18},
    {16},
    {16},
    {14,16},
    {14},
    {14},
    {14},
    {14},
    {14,16},
    {16},
    {16}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {18},
    {18},
    {16,18},
    {16},
    {16},
    {16,18},
    {18},
    {18},
    {18},
    {18,19},
    {18},
    {18},
    {18,19},
    {18,19},
    {16,18,19},
    {16,19},
    {16,19},
    {14,16,18,19},
    {14,18},
    {14,18},
    {14,16,18},
    {14,16},
    {14},
    {14},
    {14,16},
    {14,16,18},
    {14,18,19},
    {14,19},
    {14,16,19},
    {14,16,18,19},
    {14,18},
    {14,18},
    {14,16,18},
    {14,16},
    {14},
    {14},
    {14,16},
    {14,16,18},
    {14,18},
    {14,18},
    {14,16,18,19},
    {16,19},
    {16,19},
    {16,18,19},
    {18,19},
    {18,19},
    {18},
    {18},
    {16,18},
    {16},
    {16},
    {14,16},
    {14},
    {14},
    {14,16},
    {16},
    {16}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 18 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn18

end

end

section

@[expose] public section

/-! Selected column 19 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn19
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {19},
    {19},
    {19},
    {19},
    {19},
    {18,19},
    {18},
    {18},
    {16,18},
    {16},
    {16},
    {14,16},
    {14}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {19},
    {18,19},
    {18},
    {18},
    {16,18},
    {16},
    {16},
    {14,16},
    {14},
    {14},
    {14},
    {14},
    {14,16},
    {16},
    {16},
    {16,18},
    {16,18,19},
    {14,16,19},
    {14,19},
    {14,19},
    {14,16,19},
    {14,16,18,19},
    {14,18,19},
    {14,18,19},
    {14,16,18},
    {16,18},
    {16,18,19},
    {16,19},
    {16,19},
    {16,18,19},
    {16,18},
    {14,16,18},
    {14,18,19},
    {14,18,19},
    {14,16,18,19},
    {14,16,19},
    {14,19},
    {14,19},
    {14,19},
    {14,19},
    {14,16,19},
    {16,18,19},
    {16,18},
    {16},
    {16},
    {14,16},
    {14}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 19 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn19

end

end

section

@[expose] public section

/-! Selected column 20 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn20
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20},
    {20}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 20 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn20

end

end

section

@[expose] public section

/-! Selected column 21 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn21
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {21},
    {21},
    {21},
    {21},
    {21,22},
    {22},
    {22},
    {22,23},
    {23},
    {23},
    {23,24},
    {24},
    {24}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {21},
    {21},
    {21},
    {21},
    {21,22},
    {21,22,23},
    {21,23},
    {21,23},
    {21,23},
    {21,22,23,24},
    {21,23},
    {21,23},
    {21,22,23,24},
    {21,22,24},
    {21,22,24},
    {21,22,23,24},
    {21,23},
    {21,23},
    {21,22,23,24},
    {21,22,24},
    {21,22,24},
    {21,22,23,24},
    {21,23},
    {21,23},
    {21,22,23,24},
    {21,22,24},
    {21,24},
    {21,23,24},
    {21,22,23},
    {21,22},
    {21},
    {21},
    {21},
    {21},
    {21,22},
    {22},
    {22},
    {22,23},
    {23},
    {23},
    {23,24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {23,24},
    {23},
    {23},
    {23,24},
    {24},
    {24}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 21 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn21

end

end

section

@[expose] public section

/-! Selected column 22 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn22
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {22},
    {22,23},
    {23},
    {23},
    {23,24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {23,24},
    {23}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {22},
    {22,23},
    {23},
    {23},
    {23,24},
    {23,24},
    {22,23,24},
    {22,24},
    {22,23,24},
    {22,23},
    {22,23,24},
    {21,22,24},
    {21,24},
    {21,24},
    {21,24},
    {21,24},
    {21,22,24},
    {22,23,24},
    {22,23},
    {22},
    {22},
    {22,23},
    {22,23,24},
    {21,22,24},
    {21,24},
    {21,24},
    {21,22,24},
    {22,23,24},
    {22,23},
    {22},
    {22},
    {22,23},
    {23},
    {23},
    {23,24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {23,24},
    {23},
    {23},
    {22,23},
    {22},
    {22},
    {22,23},
    {23},
    {23},
    {23,24},
    {24},
    {24},
    {24},
    {24},
    {23,24},
    {23}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 22 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn22

end

end

section

@[expose] public section

/-! Selected column 23 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn23
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {23},
    {23},
    {22,23},
    {22},
    {22},
    {21,22},
    {21},
    {21},
    {21},
    {21},
    {21,22},
    {22},
    {22}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {23},
    {23},
    {22,23},
    {22},
    {22},
    {22,23},
    {23},
    {23},
    {23},
    {23,24},
    {23},
    {23},
    {23,24},
    {23,24},
    {22,23,24},
    {22,24},
    {22,24},
    {21,22,23,24},
    {21,23},
    {21,23},
    {21,22,23},
    {21,22},
    {21},
    {21},
    {21,22},
    {21,22,23},
    {21,23,24},
    {21,24},
    {21,22,24},
    {21,22,23,24},
    {21,23},
    {21,23},
    {21,22,23},
    {21,22},
    {21},
    {21},
    {21,22},
    {21,22,23},
    {21,23},
    {21,23},
    {21,22,23,24},
    {22,24},
    {22,24},
    {22,23,24},
    {23,24},
    {23,24},
    {23},
    {23},
    {22,23},
    {22},
    {22},
    {21,22},
    {21},
    {21},
    {21,22},
    {22},
    {22}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 23 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn23

end

end

section

@[expose] public section

/-! Selected column 24 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn24
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {24},
    {24},
    {24},
    {24},
    {24},
    {23,24},
    {23},
    {23},
    {22,23},
    {22},
    {22},
    {21,22},
    {21}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {24},
    {23,24},
    {23},
    {23},
    {22,23},
    {22},
    {22},
    {21,22},
    {21},
    {21},
    {21},
    {21},
    {21,22},
    {22},
    {22},
    {22,23},
    {22,23,24},
    {21,22,24},
    {21,24},
    {21,24},
    {21,22,24},
    {21,22,23,24},
    {21,23,24},
    {21,23,24},
    {21,22,23},
    {22,23},
    {22,23,24},
    {22,24},
    {22,24},
    {22,23,24},
    {22,23},
    {21,22,23},
    {21,23,24},
    {21,23,24},
    {21,22,23,24},
    {21,22,24},
    {21,24},
    {21,24},
    {21,24},
    {21,24},
    {21,22,24},
    {22,23,24},
    {22,23},
    {22},
    {22},
    {21,22},
    {21}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 24 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn24

end

end

section

@[expose] public section

/-! Selected column 25 sparse arithmetic. Candidate states do not
establish a theorem until every finite transition below is kernel checked.
The actual original-model action is installed by the shared theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn25
open CFSGFFourE6MiddleWeylColumnPilot CFSGFFourE6MiddleWeylColumnCertificate

def leftStates : Fin 13→Finset (Fin 26) := ![
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25}]

def rightStates : Fin 57→Finset (Fin 26) := ![
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25},
    {25}]

theorem left_transition : ∀n : Fin 12,∀j : Fin 26,
    (∑r ∈ leftStates n.castSucc,oneEntry (leftActions n).1 (leftActions n).2 j r)=
      supportValue (leftStates n.succ) j := by decide +kernel

private theorem right_block_0 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 0 n).castSucc,
      oneEntry (rightActions (rightBlock 0 n)).1 (rightActions (rightBlock 0 n)).2 j r)=
      supportValue (rightStates (rightBlock 0 n).succ) j := by decide +kernel

private theorem right_block_1 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 1 n).castSucc,
      oneEntry (rightActions (rightBlock 1 n)).1 (rightActions (rightBlock 1 n)).2 j r)=
      supportValue (rightStates (rightBlock 1 n).succ) j := by decide +kernel

private theorem right_block_2 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 2 n).castSucc,
      oneEntry (rightActions (rightBlock 2 n)).1 (rightActions (rightBlock 2 n)).2 j r)=
      supportValue (rightStates (rightBlock 2 n).succ) j := by decide +kernel

private theorem right_block_3 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 3 n).castSucc,
      oneEntry (rightActions (rightBlock 3 n)).1 (rightActions (rightBlock 3 n)).2 j r)=
      supportValue (rightStates (rightBlock 3 n).succ) j := by decide +kernel

private theorem right_block_4 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 4 n).castSucc,
      oneEntry (rightActions (rightBlock 4 n)).1 (rightActions (rightBlock 4 n)).2 j r)=
      supportValue (rightStates (rightBlock 4 n).succ) j := by decide +kernel

private theorem right_block_5 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 5 n).castSucc,
      oneEntry (rightActions (rightBlock 5 n)).1 (rightActions (rightBlock 5 n)).2 j r)=
      supportValue (rightStates (rightBlock 5 n).succ) j := by decide +kernel

private theorem right_block_6 : ∀n : Fin 8,∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock 6 n).castSucc,
      oneEntry (rightActions (rightBlock 6 n)).1 (rightActions (rightBlock 6 n)).2 j r)=
      supportValue (rightStates (rightBlock 6 n).succ) j := by decide +kernel

theorem right_blocks (b : Fin 7) (n : Fin 8) : ∀j : Fin 26,
    (∑r ∈ rightStates (rightBlock b n).castSucc,
      oneEntry (rightActions (rightBlock b n)).1 (rightActions (rightBlock b n)).2 j r)=
      supportValue (rightStates (rightBlock b n).succ) j := by
  fin_cases b
  · exact right_block_0 n
  · exact right_block_1 n
  · exact right_block_2 n
  · exact right_block_3 n
  · exact right_block_4 n
  · exact right_block_5 n
  · exact right_block_6 n

def certificate : ColumnCertificate 25 where
  leftStates := leftStates
  rightStates := rightStates
  leftInitial := by decide +kernel
  rightInitial := by decide +kernel
  finalAgreement := by decide +kernel
  leftTransition := left_transition
  rightTransition := right_transitions_of_blocks rightStates right_blocks

end SymmetricSubgroupAsymptotics.CFSGFFourE6MiddleWeylColumn25

end

end
