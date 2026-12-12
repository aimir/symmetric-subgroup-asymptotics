import SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks


/-! Assembled transitions for normal state 4.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalState4TransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow6NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow6TopCertificate.group

def parentWords : Fin 9 → Fin 6 → FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords 0) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords 1) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords 2) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords 3) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords 4) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords 5) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords 6) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords 7) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords 8) (fun i => Fin.elim0 i))))))))))

def representativeWord : Fin 9 → FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWord 0) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWord 1) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWord 2) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWord 3) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWord 4) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWord 5) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWord 6) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWord 7) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWord 8) (fun i => Fin.elim0 i))))))))))

def childWords : Fin 9 → Fin 6 →
    FiniteNormalJoinWord (Fin 6) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords 0) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords 1) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords 2) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords 3) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords 4) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords 5) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords 6) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords 7) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords 8) (fun i => Fin.elim0 i))))))))))

theorem parentWords_checked : ∀ (j : Fin 9) (k : Fin 6),
    (parentWords j k).eval (PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow6NormalCore.child 4 j)) =
      PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators 4 k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords_checked 0) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords_checked 1) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords_checked 2) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords_checked 3) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords_checked 4) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords_checked 5) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords_checked 6) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords_checked 7) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.parentWords_checked 8) (fun i => Fin.elim0 i))))))))))

theorem representativeWords_checked : ∀ j : Fin 9,
    (representativeWord j).eval (PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow6NormalCore.child 4 j)) =
      PrimitiveAffineSixteenFrameRow6NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWords_checked 0) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWords_checked 1) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWords_checked 2) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWords_checked 3) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWords_checked 4) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWords_checked 5) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWords_checked 6) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWords_checked 7) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.representativeWords_checked 8) (fun i => Fin.elim0 i))))))))))

theorem childWords_checked : ∀ (j : Fin 9) (k : Fin 6),
    (childWords j k).eval (parent := PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators 4)
        (PrimitiveAffineSixteenFrameRow6NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow6NormalCore.child 4 j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords_checked 0) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords_checked 1) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords_checked 2) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords_checked 3) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords_checked 4) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords_checked 5) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords_checked 6) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords_checked 7) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4Classes0TransitionChecks.childWords_checked 8) (fun i => Fin.elim0 i))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalState4TransitionChecks

end
