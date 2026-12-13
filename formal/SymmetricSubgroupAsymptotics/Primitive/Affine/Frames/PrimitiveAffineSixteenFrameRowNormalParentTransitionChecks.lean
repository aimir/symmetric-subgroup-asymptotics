import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow2To22NormalState0To15TransitionChecks
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow22To27NormalState0To21TransitionChecks
section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow2NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow2NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow2TopCertificate.group

def parentWords : Fin 4 → Fin 8 → Fin 4 →
    FiniteGeneratorWord (Fin 4) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState3TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))

def representativeWord : Fin 4 → Fin 8 →
    FiniteGeneratorWord (Fin 4) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState3TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))

theorem parentWords_checked : ∀ (i : Fin 4) (j : Fin 8) (k : Fin 4),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow2NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow2NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow2NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState3TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))

theorem representativeWords_checked : ∀ (i : Fin 4) (j : Fin 8),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow2NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow2NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow2NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState3TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow2NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow3NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow3NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow3TopCertificate.group

def parentWords : Fin 7 → Fin 10 → Fin 5 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState6TransitionChecks.parentWords) (fun i => Fin.elim0 i))))))))

def representativeWord : Fin 7 → Fin 10 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState6TransitionChecks.representativeWord) (fun i => Fin.elim0 i))))))))

theorem parentWords_checked : ∀ (i : Fin 7) (j : Fin 10) (k : Fin 5),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow3NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow3NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow3NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState6TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i))))))))

theorem representativeWords_checked : ∀ (i : Fin 7) (j : Fin 10),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow3NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow3NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow3NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState6TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow3NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow4NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow4NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow4TopCertificate.group

def parentWords : Fin 7 → Fin 10 → Fin 5 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState6TransitionChecks.parentWords) (fun i => Fin.elim0 i))))))))

def representativeWord : Fin 7 → Fin 10 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState6TransitionChecks.representativeWord) (fun i => Fin.elim0 i))))))))

theorem parentWords_checked : ∀ (i : Fin 7) (j : Fin 10) (k : Fin 5),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow4NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow4NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow4NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState6TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i))))))))

theorem representativeWords_checked : ∀ (i : Fin 7) (j : Fin 10),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow4NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow4NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow4NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState6TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow4NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow5NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow5NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow5TopCertificate.group

def parentWords : Fin 7 → Fin 10 → Fin 5 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState6TransitionChecks.parentWords) (fun i => Fin.elim0 i))))))))

def representativeWord : Fin 7 → Fin 10 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState6TransitionChecks.representativeWord) (fun i => Fin.elim0 i))))))))

theorem parentWords_checked : ∀ (i : Fin 7) (j : Fin 10) (k : Fin 5),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow5NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow5NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow5NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState6TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i))))))))

theorem representativeWords_checked : ∀ (i : Fin 7) (j : Fin 10),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow5NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow5NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow5NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState6TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow5NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow6NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow6TopCertificate.group

def parentWords : Fin 9 → Fin 9 → Fin 6 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState8TransitionChecks.parentWords) (fun i => Fin.elim0 i))))))))))

def representativeWord : Fin 9 → Fin 9 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState8TransitionChecks.representativeWord) (fun i => Fin.elim0 i))))))))))

theorem parentWords_checked : ∀ (i : Fin 9) (j : Fin 9) (k : Fin 6),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow6NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState8TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i))))))))))

theorem representativeWords_checked : ∀ (i : Fin 9) (j : Fin 9),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow6NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow6NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState8TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow7NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow7NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow7TopCertificate.group

def parentWords : Fin 16 → Fin 17 → Fin 6 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState8TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState9TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState10TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState11TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState12TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState13TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState14TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState15TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))))))))))

def representativeWord : Fin 16 → Fin 17 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState8TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState9TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState10TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState11TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState12TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState13TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState14TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState15TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))))))))))

theorem parentWords_checked : ∀ (i : Fin 16) (j : Fin 17) (k : Fin 6),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow7NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow7NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow7NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState8TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState9TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState10TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState11TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState12TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState13TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState14TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState15TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))))))))))

theorem representativeWords_checked : ∀ (i : Fin 16) (j : Fin 17),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow7NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow7NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow7NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState8TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState9TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState10TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState11TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState12TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState13TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState14TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState15TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow7NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow8NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow8NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow8TopCertificate.group

def parentWords : Fin 16 → Fin 17 → Fin 6 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState8TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState9TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState10TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState11TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState12TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState13TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState14TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState15TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))))))))))

def representativeWord : Fin 16 → Fin 17 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState8TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState9TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState10TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState11TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState12TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState13TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState14TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState15TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))))))))))

theorem parentWords_checked : ∀ (i : Fin 16) (j : Fin 17) (k : Fin 6),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow8NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow8NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow8NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState8TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState9TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState10TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState11TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState12TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState13TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState14TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState15TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))))))))))

theorem representativeWords_checked : ∀ (i : Fin 16) (j : Fin 17),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow8NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow8NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow8NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState8TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState9TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState10TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState11TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState12TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState13TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState14TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState15TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow8NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow14NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow14NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow14TopCertificate.group

def parentWords : Fin 7 → Fin 10 → Fin 5 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState6TransitionChecks.parentWords) (fun i => Fin.elim0 i))))))))

def representativeWord : Fin 7 → Fin 10 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState6TransitionChecks.representativeWord) (fun i => Fin.elim0 i))))))))

theorem parentWords_checked : ∀ (i : Fin 7) (j : Fin 10) (k : Fin 5),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow14NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow14NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow14NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState6TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i))))))))

theorem representativeWords_checked : ∀ (i : Fin 7) (j : Fin 10),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow14NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow14NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow14NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState6TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow14NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow15NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow15NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow15TopCertificate.group

def parentWords : Fin 5 → Fin 10 → Fin 5 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState4TransitionChecks.parentWords) (fun i => Fin.elim0 i))))))

def representativeWord : Fin 5 → Fin 10 →
    FiniteGeneratorWord (Fin 5) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState4TransitionChecks.representativeWord) (fun i => Fin.elim0 i))))))

theorem parentWords_checked : ∀ (i : Fin 5) (j : Fin 10) (k : Fin 5),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow15NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow15NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow15NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState4TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i))))))

theorem representativeWords_checked : ∀ (i : Fin 5) (j : Fin 10),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow15NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow15NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow15NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState4TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow15NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow16NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow16NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow16TopCertificate.group

def parentWords : Fin 10 → Fin 14 → Fin 6 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState8TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState9TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))))

def representativeWord : Fin 10 → Fin 14 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState8TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState9TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))))

theorem parentWords_checked : ∀ (i : Fin 10) (j : Fin 14) (k : Fin 6),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow16NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow16NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow16NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState8TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState9TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))))

theorem representativeWords_checked : ∀ (i : Fin 10) (j : Fin 14),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow16NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow16NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow16NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState8TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState9TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow16NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow17NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow17NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow17TopCertificate.group

def parentWords : Fin 10 → Fin 14 → Fin 6 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState8TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState9TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))))

def representativeWord : Fin 10 → Fin 14 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState8TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState9TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))))

theorem parentWords_checked : ∀ (i : Fin 10) (j : Fin 14) (k : Fin 6),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow17NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow17NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow17NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState8TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState9TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))))

theorem representativeWords_checked : ∀ (i : Fin 10) (j : Fin 14),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow17NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow17NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow17NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState8TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState9TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow17NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow18NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow18NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow18TopCertificate.group

def parentWords : Fin 8 → Fin 11 → Fin 6 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState7TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))

def representativeWord : Fin 8 → Fin 11 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState7TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))

theorem parentWords_checked : ∀ (i : Fin 8) (j : Fin 11) (k : Fin 6),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow18NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow18NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow18NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState7TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))

theorem representativeWords_checked : ∀ (i : Fin 8) (j : Fin 11),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow18NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow18NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow18NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState7TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow18NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow19NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow19TopCertificate.group

def parentWords : Fin 8 → Fin 11 → Fin 6 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState7TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))

def representativeWord : Fin 8 → Fin 11 →
    FiniteGeneratorWord (Fin 6) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState7TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))

theorem parentWords_checked : ∀ (i : Fin 8) (j : Fin 11) (k : Fin 6),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow19NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState7TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))

theorem representativeWords_checked : ∀ (i : Fin 8) (j : Fin 11),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow19NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow19NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState7TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow20NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow20NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow20TopCertificate.group

def parentWords : Fin 8 → Fin 12 → Fin 7 →
    FiniteGeneratorWord (Fin 7) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState7TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))

def representativeWord : Fin 8 → Fin 12 →
    FiniteGeneratorWord (Fin 7) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState7TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))

theorem parentWords_checked : ∀ (i : Fin 8) (j : Fin 12) (k : Fin 7),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow20NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow20NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow20NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState7TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))

theorem representativeWords_checked : ∀ (i : Fin 8) (j : Fin 12),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow20NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow20NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow20NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState7TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow20NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow21NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow21NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow21TopCertificate.group

def parentWords : Fin 13 → Fin 16 → Fin 7 →
    FiniteGeneratorWord (Fin 7) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState8TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState9TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState10TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState11TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState12TransitionChecks.parentWords) (fun i => Fin.elim0 i))))))))))))))

def representativeWord : Fin 13 → Fin 16 →
    FiniteGeneratorWord (Fin 7) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState8TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState9TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState10TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState11TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState12TransitionChecks.representativeWord) (fun i => Fin.elim0 i))))))))))))))

theorem parentWords_checked : ∀ (i : Fin 13) (j : Fin 16) (k : Fin 7),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow21NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow21NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow21NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState8TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState9TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState10TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState11TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState12TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i))))))))))))))

theorem representativeWords_checked : ∀ (i : Fin 13) (j : Fin 16),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow21NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow21NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow21NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState8TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState9TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState10TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState11TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState12TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow21NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow22NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow22NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow22TopCertificate.group

def parentWords : Fin 13 → Fin 16 → Fin 7 →
    FiniteGeneratorWord (Fin 7) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState8TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState9TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState10TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState11TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState12TransitionChecks.parentWords) (fun i => Fin.elim0 i))))))))))))))

def representativeWord : Fin 13 → Fin 16 →
    FiniteGeneratorWord (Fin 7) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState8TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState9TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState10TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState11TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState12TransitionChecks.representativeWord) (fun i => Fin.elim0 i))))))))))))))

theorem parentWords_checked : ∀ (i : Fin 13) (j : Fin 16) (k : Fin 7),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow22NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow22NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow22NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState8TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState9TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState10TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState11TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState12TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i))))))))))))))

theorem representativeWords_checked : ∀ (i : Fin 13) (j : Fin 16),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow22NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow22NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow22NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState8TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState9TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState10TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState11TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState12TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow22NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow23NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow23TopCertificate.group

def parentWords : Fin 16 → Fin 24 → Fin 8 →
    FiniteGeneratorWord (Fin 8) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState8TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState9TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState10TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState11TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState12TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState13TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState14TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState15TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))))))))))

def representativeWord : Fin 16 → Fin 24 →
    FiniteGeneratorWord (Fin 8) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState8TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState9TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState10TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState11TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState12TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState13TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState14TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState15TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))))))))))

theorem parentWords_checked : ∀ (i : Fin 16) (j : Fin 24) (k : Fin 8),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow23NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow23NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow23NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState8TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState9TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState10TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState11TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState12TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState13TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState14TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState15TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))))))))))

theorem representativeWords_checked : ∀ (i : Fin 16) (j : Fin 24),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow23NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow23NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow23NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState8TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState9TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState10TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState11TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState12TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState13TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState14TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState15TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow24NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow24TopCertificate.group

def parentWords : Fin 8 → Fin 19 → Fin 8 →
    FiniteGeneratorWord (Fin 8) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState7TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))

def representativeWord : Fin 8 → Fin 19 →
    FiniteGeneratorWord (Fin 8) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState7TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))

theorem parentWords_checked : ∀ (i : Fin 8) (j : Fin 19) (k : Fin 8),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow24NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow24NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow24NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState7TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))

theorem representativeWords_checked : ∀ (i : Fin 8) (j : Fin 19),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow24NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow24NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow24NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState7TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow25NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow25TopCertificate.group

def parentWords : Fin 14 → Fin 24 → Fin 8 →
    FiniteGeneratorWord (Fin 8) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState8TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState9TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState10TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState11TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState12TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState13TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))))))))

def representativeWord : Fin 14 → Fin 24 →
    FiniteGeneratorWord (Fin 8) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState8TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState9TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState10TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState11TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState12TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState13TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))))))))

theorem parentWords_checked : ∀ (i : Fin 14) (j : Fin 24) (k : Fin 8),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow25NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow25NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow25NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState8TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState9TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState10TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState11TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState12TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState13TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))))))))

theorem representativeWords_checked : ∀ (i : Fin 14) (j : Fin 24),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow25NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow25NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow25NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState8TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState9TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState10TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState11TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState12TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState13TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow26NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow26TopCertificate.group

def parentWords : Fin 8 → Fin 19 → Fin 8 →
    FiniteGeneratorWord (Fin 8) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState7TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))

def representativeWord : Fin 8 → Fin 19 →
    FiniteGeneratorWord (Fin 8) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState7TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))

theorem parentWords_checked : ∀ (i : Fin 8) (j : Fin 19) (k : Fin 8),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow26NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow26NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow26NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState7TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))

theorem representativeWords_checked : ∀ (i : Fin 8) (j : Fin 19),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow26NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow26NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow26NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState7TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26NormalParentTransitionChecks

end

end

section

/-! Assembled parent and representative transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27NormalParentTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow27NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow27TopCertificate.group

def parentWords : Fin 22 → Fin 33 → Fin 9 →
    FiniteGeneratorWord (Fin 9) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState0TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState1TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState2TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState3TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState4TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState5TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState6TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState7TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState8TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState9TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState10TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState11TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState12TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState13TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState14TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState15TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState16TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState17TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState18TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState19TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState20TransitionChecks.parentWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState21TransitionChecks.parentWords) (fun i => Fin.elim0 i)))))))))))))))))))))))

def representativeWord : Fin 22 → Fin 33 →
    FiniteGeneratorWord (Fin 9) :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState0TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState1TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState2TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState3TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState4TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState5TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState6TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState7TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState8TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState9TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState10TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState11TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState12TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState13TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState14TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState15TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState16TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState17TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState18TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState19TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState20TransitionChecks.representativeWord) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState21TransitionChecks.representativeWord) (fun i => Fin.elim0 i)))))))))))))))))))))))

theorem parentWords_checked : ∀ (i : Fin 22) (j : Fin 33) (k : Fin 9),
    (parentWords i j k).eval (PrimitiveAffineSixteenFrameRow27NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow27NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow27NormalCore.stateGenerators i k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState0TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState1TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState2TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState3TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState4TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState5TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState6TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState7TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState8TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState9TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState10TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState11TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState12TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState13TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState14TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState15TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState16TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState17TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState18TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState19TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState20TransitionChecks.parentWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState21TransitionChecks.parentWords_checked) (fun i => Fin.elim0 i)))))))))))))))))))))))

theorem representativeWords_checked : ∀ (i : Fin 22) (j : Fin 33),
    (representativeWord i j).eval (PrimitiveAffineSixteenFrameRow27NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow27NormalCore.child i j)) =
      PrimitiveAffineSixteenFrameRow27NormalCore.topRepresentative j :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState0TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState1TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState2TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState3TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState4TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState5TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState6TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState7TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState8TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState9TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState10TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState11TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState12TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState13TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState14TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState15TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState16TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState17TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState18TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState19TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState20TransitionChecks.representativeWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState21TransitionChecks.representativeWords_checked) (fun i => Fin.elim0 i)))))))))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27NormalParentTransitionChecks

end

end
