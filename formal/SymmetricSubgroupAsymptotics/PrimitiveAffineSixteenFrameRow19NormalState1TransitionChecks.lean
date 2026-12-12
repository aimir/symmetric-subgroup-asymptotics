import SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks


/-! Assembled transitions for normal state 1.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalState1TransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow19NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow19TopCertificate.group

def parentWords : Fin 11 → Fin 6 → FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 0) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 1) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 2) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 3) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 4) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 5) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 6) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 7) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 8) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 9) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords 10) (fun i => Fin.elim0 i))))))))))))

def representativeWord : Fin 11 → FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 0) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 1) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 2) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 3) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 4) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 5) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 6) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 7) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 8) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 9) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWord 10) (fun i => Fin.elim0 i))))))))))))

def childWords : Fin 11 → Fin 6 →
    FiniteNormalJoinWord (Fin 6) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 0) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 1) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 2) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 3) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 4) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 5) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 6) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 7) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 8) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 9) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords 10) (fun i => Fin.elim0 i))))))))))))

theorem parentWords_checked : ∀ (j : Fin 11) (k : Fin 6),
    (parentWords j k).eval (PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow19NormalCore.child 1 j)) =
      PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators 1 k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 0) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 1) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 2) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 3) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 4) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 5) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 6) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 7) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 8) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 9) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.parentWords_checked 10) (fun i => Fin.elim0 i))))))))))))

theorem representativeWords_checked : ∀ j : Fin 11,
    (representativeWord j).eval (PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow19NormalCore.child 1 j)) =
      PrimitiveAffineSixteenFrameRow19NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 0) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 1) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 2) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 3) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 4) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 5) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 6) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 7) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 8) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 9) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.representativeWords_checked 10) (fun i => Fin.elim0 i))))))))))))

theorem childWords_checked : ∀ (j : Fin 11) (k : Fin 6),
    (childWords j k).eval (parent := PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators 1)
        (PrimitiveAffineSixteenFrameRow19NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow19NormalCore.child 1 j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 0) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 1) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 2) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 3) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 4) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 5) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 6) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 7) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 8) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 9) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1Classes0TransitionChecks.childWords_checked 10) (fun i => Fin.elim0 i))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalState1TransitionChecks

end
