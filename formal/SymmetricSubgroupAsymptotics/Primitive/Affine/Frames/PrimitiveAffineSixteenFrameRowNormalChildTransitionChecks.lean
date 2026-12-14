import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow2To22NormalState0To15TransitionChecks
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow22To27NormalState0To21TransitionChecks
section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow2NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow2NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow2TopCertificate.group

def childWords : Fin 4 → Fin 8 → Fin 4 →
    FiniteNormalJoinWord (Fin 4) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState3TransitionChecks.childWords) (fun i => Fin.elim0 i)))))

theorem childWords_checked : ∀ (i : Fin 4) (j : Fin 8) (k : Fin 4),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow2NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow2NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow2NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow2NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow2NormalState3TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow2NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow3NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow3NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow3TopCertificate.group

def childWords : Fin 7 → Fin 10 → Fin 5 →
    FiniteNormalJoinWord (Fin 5) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState6TransitionChecks.childWords) (fun i => Fin.elim0 i))))))))

theorem childWords_checked : ∀ (i : Fin 7) (j : Fin 10) (k : Fin 5),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow3NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow3NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow3NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow3NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow3NormalState6TransitionChecks.childWords_checked) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow3NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow4NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow4NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow4TopCertificate.group

def childWords : Fin 7 → Fin 10 → Fin 5 →
    FiniteNormalJoinWord (Fin 5) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState6TransitionChecks.childWords) (fun i => Fin.elim0 i))))))))

theorem childWords_checked : ∀ (i : Fin 7) (j : Fin 10) (k : Fin 5),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow4NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow4NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow4NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow4NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow4NormalState6TransitionChecks.childWords_checked) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow4NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow5NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow5NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow5TopCertificate.group

def childWords : Fin 7 → Fin 10 → Fin 5 →
    FiniteNormalJoinWord (Fin 5) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState6TransitionChecks.childWords) (fun i => Fin.elim0 i))))))))

theorem childWords_checked : ∀ (i : Fin 7) (j : Fin 10) (k : Fin 5),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow5NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow5NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow5NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow5NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow5NormalState6TransitionChecks.childWords_checked) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow5NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow6NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow6TopCertificate.group

def childWords : Fin 9 → Fin 9 → Fin 6 →
    FiniteNormalJoinWord (Fin 6) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState8TransitionChecks.childWords) (fun i => Fin.elim0 i))))))))))

theorem childWords_checked : ∀ (i : Fin 9) (j : Fin 9) (k : Fin 6),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow6NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow6NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow6NormalState8TransitionChecks.childWords_checked) (fun i => Fin.elim0 i))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow7NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow7NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow7TopCertificate.group

def childWords : Fin 16 → Fin 17 → Fin 6 →
    FiniteNormalJoinWord (Fin 6) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState8TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState9TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState10TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState11TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState12TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState13TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState14TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState15TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))))))))))

theorem childWords_checked : ∀ (i : Fin 16) (j : Fin 17) (k : Fin 6),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow7NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow7NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow7NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow7NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState8TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState9TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState10TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState11TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState12TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState13TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState14TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow7NormalState15TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow7NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow8NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow8NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow8TopCertificate.group

def childWords : Fin 16 → Fin 17 → Fin 6 →
    FiniteNormalJoinWord (Fin 6) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState8TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState9TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState10TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState11TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState12TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState13TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState14TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState15TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))))))))))

theorem childWords_checked : ∀ (i : Fin 16) (j : Fin 17) (k : Fin 6),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow8NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow8NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow8NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow8NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState8TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState9TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState10TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState11TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState12TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState13TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState14TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow8NormalState15TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow8NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow14NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow14NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow14TopCertificate.group

def childWords : Fin 7 → Fin 10 → Fin 5 →
    FiniteNormalJoinWord (Fin 5) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState6TransitionChecks.childWords) (fun i => Fin.elim0 i))))))))

theorem childWords_checked : ∀ (i : Fin 7) (j : Fin 10) (k : Fin 5),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow14NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow14NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow14NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow14NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow14NormalState6TransitionChecks.childWords_checked) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow14NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow15NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow15NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow15TopCertificate.group

def childWords : Fin 5 → Fin 10 → Fin 5 →
    FiniteNormalJoinWord (Fin 5) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState4TransitionChecks.childWords) (fun i => Fin.elim0 i))))))

theorem childWords_checked : ∀ (i : Fin 5) (j : Fin 10) (k : Fin 5),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow15NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow15NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow15NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow15NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow15NormalState4TransitionChecks.childWords_checked) (fun i => Fin.elim0 i))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow15NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow16NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow16NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow16TopCertificate.group

def childWords : Fin 10 → Fin 14 → Fin 6 →
    FiniteNormalJoinWord (Fin 6) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState8TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState9TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))))

theorem childWords_checked : ∀ (i : Fin 10) (j : Fin 14) (k : Fin 6),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow16NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow16NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow16NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow16NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState8TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow16NormalState9TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow16NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow17NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow17NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow17TopCertificate.group

def childWords : Fin 10 → Fin 14 → Fin 6 →
    FiniteNormalJoinWord (Fin 6) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState8TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState9TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))))

theorem childWords_checked : ∀ (i : Fin 10) (j : Fin 14) (k : Fin 6),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow17NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow17NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow17NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow17NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState8TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow17NormalState9TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow17NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow18NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow18NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow18TopCertificate.group

def childWords : Fin 8 → Fin 11 → Fin 6 →
    FiniteNormalJoinWord (Fin 6) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState7TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))

theorem childWords_checked : ∀ (i : Fin 8) (j : Fin 11) (k : Fin 6),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow18NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow18NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow18NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow18NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow18NormalState7TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow18NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow19NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow19TopCertificate.group

def childWords : Fin 8 → Fin 11 → Fin 6 →
    FiniteNormalJoinWord (Fin 6) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState7TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))

theorem childWords_checked : ∀ (i : Fin 8) (j : Fin 11) (k : Fin 6),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow19NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow19NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow19NormalState7TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow20NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow20NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow20TopCertificate.group

def childWords : Fin 8 → Fin 12 → Fin 7 →
    FiniteNormalJoinWord (Fin 7) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState7TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))

theorem childWords_checked : ∀ (i : Fin 8) (j : Fin 12) (k : Fin 7),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow20NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow20NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow20NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow20NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow20NormalState7TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow20NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow21NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow21NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow21TopCertificate.group

def childWords : Fin 13 → Fin 16 → Fin 7 →
    FiniteNormalJoinWord (Fin 7) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState8TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState9TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState10TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState11TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState12TransitionChecks.childWords) (fun i => Fin.elim0 i))))))))))))))

theorem childWords_checked : ∀ (i : Fin 13) (j : Fin 16) (k : Fin 7),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow21NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow21NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow21NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow21NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState8TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState9TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState10TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState11TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow21NormalState12TransitionChecks.childWords_checked) (fun i => Fin.elim0 i))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow21NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow22NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow22NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow22TopCertificate.group

def childWords : Fin 13 → Fin 16 → Fin 7 →
    FiniteNormalJoinWord (Fin 7) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState8TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState9TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState10TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState11TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState12TransitionChecks.childWords) (fun i => Fin.elim0 i))))))))))))))

theorem childWords_checked : ∀ (i : Fin 13) (j : Fin 16) (k : Fin 7),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow22NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow22NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow22NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow22NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState8TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState9TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState10TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState11TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow22NormalState12TransitionChecks.childWords_checked) (fun i => Fin.elim0 i))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow22NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow23NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow23TopCertificate.group

def childWords : Fin 16 → Fin 24 → Fin 8 →
    FiniteNormalJoinWord (Fin 8) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState8TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState9TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState10TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState11TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState12TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState13TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState14TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState15TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))))))))))

theorem childWords_checked : ∀ (i : Fin 16) (j : Fin 24) (k : Fin 8),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow23NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow23NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow23NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow23NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState8TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState9TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState10TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState11TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState12TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState13TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState14TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow23NormalState15TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow24NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow24TopCertificate.group

def childWords : Fin 8 → Fin 19 → Fin 8 →
    FiniteNormalJoinWord (Fin 8) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState7TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))

theorem childWords_checked : ∀ (i : Fin 8) (j : Fin 19) (k : Fin 8),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow24NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow24NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow24NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow24NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow24NormalState7TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow25NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow25TopCertificate.group

def childWords : Fin 14 → Fin 24 → Fin 8 →
    FiniteNormalJoinWord (Fin 8) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState8TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState9TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState10TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState11TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState12TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState13TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))))))))

theorem childWords_checked : ∀ (i : Fin 14) (j : Fin 24) (k : Fin 8),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow25NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow25NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow25NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow25NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState8TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState9TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState10TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState11TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState12TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow25NormalState13TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow26NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow26TopCertificate.group

def childWords : Fin 8 → Fin 19 → Fin 8 →
    FiniteNormalJoinWord (Fin 8) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState7TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))

theorem childWords_checked : ∀ (i : Fin 8) (j : Fin 19) (k : Fin 8),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow26NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow26NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow26NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow26NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow26NormalState7TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26NormalChildTransitionChecks

end

end

section

/-! Assembled child transition checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27NormalChildTransitionChecks

abbrev Source := PrimitiveAffineSixteenFrameRow27NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow27TopCertificate.group

def childWords : Fin 22 → Fin 33 → Fin 9 →
    FiniteNormalJoinWord (Fin 9) Source :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState0TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState1TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState2TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState3TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState4TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState5TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState6TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState7TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState8TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState9TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState10TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState11TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState12TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState13TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState14TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState15TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState16TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState17TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState18TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState19TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState20TransitionChecks.childWords) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState21TransitionChecks.childWords) (fun i => Fin.elim0 i)))))))))))))))))))))))

theorem childWords_checked : ∀ (i : Fin 22) (j : Fin 33) (k : Fin 9),
    (childWords i j k).eval (parent := PrimitiveAffineSixteenFrameRow27NormalCore.stateGenerators i)
        (PrimitiveAffineSixteenFrameRow27NormalCore.topRepresentative j) =
      PrimitiveAffineSixteenFrameRow27NormalCore.stateGenerators (PrimitiveAffineSixteenFrameRow27NormalCore.child i j) k :=
  (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState0TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState1TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState2TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState3TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState4TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState5TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState6TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState7TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState8TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState9TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState10TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState11TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState12TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState13TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState14TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState15TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState16TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState17TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState18TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState19TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState20TransitionChecks.childWords_checked) (Fin.cases (PrimitiveAffineSixteenFrameRow27NormalState21TransitionChecks.childWords_checked) (fun i => Fin.elim0 i)))))))))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27NormalChildTransitionChecks

end

end
