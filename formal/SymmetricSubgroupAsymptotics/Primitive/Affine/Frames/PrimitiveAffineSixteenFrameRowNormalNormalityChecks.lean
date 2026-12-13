import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow2To21NormalNormalityState0To15Checks
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow21To27NormalNormalityState0To19Checks
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow27NormalNormalityState20To21Checks
section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow2NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow2NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow2TopCertificate.group

def normality (i : Fin 4) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow2NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow2NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow2NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow2NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow2NormalNormalityState2Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow2NormalNormalityState3Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow2NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow3NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow3NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow3TopCertificate.group

def normality (i : Fin 7) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow3NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow3NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow3NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow3NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow3NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow3NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow3NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow3NormalNormalityState5Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow3NormalNormalityState6Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow3NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow4NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow4NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow4TopCertificate.group

def normality (i : Fin 7) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow4NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow4NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow4NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow4NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow4NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow4NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow4NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow4NormalNormalityState5Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow4NormalNormalityState6Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow4NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow5NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow5NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow5TopCertificate.group

def normality (i : Fin 7) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow5NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow5NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow5NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow5NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow5NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow5NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow5NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow5NormalNormalityState5Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow5NormalNormalityState6Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow5NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow6NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow6TopCertificate.group

def normality (i : Fin 9) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow6NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow6NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow6NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow6NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow6NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow6NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow6NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow6NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow6NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow6NormalNormalityState7Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow6NormalNormalityState8Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow7NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow7NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow7TopCertificate.group

def normality (i : Fin 16) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow7NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow7NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState7Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState8Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState9Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState10Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState11Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState12Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState13Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState14Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow7NormalNormalityState15Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow7NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow8NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow8NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow8TopCertificate.group

def normality (i : Fin 16) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow8NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow8NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState7Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState8Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState9Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState10Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState11Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState12Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState13Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState14Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow8NormalNormalityState15Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow8NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow14NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow14NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow14TopCertificate.group

def normality (i : Fin 7) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow14NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow14NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow14NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow14NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow14NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow14NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow14NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow14NormalNormalityState5Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow14NormalNormalityState6Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow14NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow15NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow15NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow15TopCertificate.group

def normality (i : Fin 5) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow15NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow15NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow15NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow15NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow15NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow15NormalNormalityState3Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow15NormalNormalityState4Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow15NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow16NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow16NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow16TopCertificate.group

def normality (i : Fin 10) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow16NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow16NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState7Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState8Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow16NormalNormalityState9Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow16NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow17NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow17NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow17TopCertificate.group

def normality (i : Fin 10) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow17NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow17NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState7Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState8Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow17NormalNormalityState9Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow17NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow18NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow18NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow18TopCertificate.group

def normality (i : Fin 8) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow18NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow18NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow18NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow18NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow18NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow18NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow18NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow18NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow18NormalNormalityState6Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow18NormalNormalityState7Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow18NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow19NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow19TopCertificate.group

def normality (i : Fin 8) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow19NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow19NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow19NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow19NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow19NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow19NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow19NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow19NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow19NormalNormalityState6Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow19NormalNormalityState7Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow20NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow20NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow20TopCertificate.group

def normality (i : Fin 8) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow20NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow20NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow20NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow20NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow20NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow20NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow20NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow20NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow20NormalNormalityState6Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow20NormalNormalityState7Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow20NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow21NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow21NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow21TopCertificate.group

def normality (i : Fin 13) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow21NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow21NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState7Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState8Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState9Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState10Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState11Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow21NormalNormalityState12Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow21NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow22NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow22NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow22TopCertificate.group

def normality (i : Fin 13) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow22NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow22NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState7Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState8Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState9Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState10Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState11Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow22NormalNormalityState12Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow22NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow23NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow23TopCertificate.group

def normality (i : Fin 16) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow23NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow23NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState7Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState8Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState9Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState10Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState11Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState12Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState13Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState14Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow23NormalNormalityState15Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow24NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow24TopCertificate.group

def normality (i : Fin 8) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow24NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow24NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow24NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow24NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow24NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow24NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow24NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow24NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow24NormalNormalityState6Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow24NormalNormalityState7Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow25NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow25TopCertificate.group

def normality (i : Fin 14) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow25NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow25NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState7Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState8Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState9Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState10Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState11Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState12Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow25NormalNormalityState13Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow26NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow26TopCertificate.group

def normality (i : Fin 8) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow26NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow26NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow26NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow26NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow26NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow26NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow26NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow26NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow26NormalNormalityState6Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow26NormalNormalityState7Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26NormalNormalityChecks

end

end

section

/-! Assembled normality checks.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27NormalNormalityChecks

abbrev Source := PrimitiveAffineSixteenFrameRow27NormalCore.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow27TopCertificate.group

def normality (i : Fin 22) :
    FiniteNormalityWordCertificate PrimitiveAffineSixteenFrameRow27NormalCore.topAmbient (PrimitiveAffineSixteenFrameRow27NormalCore.stateGenerators i) :=
by
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState0Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState1Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState2Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState3Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState4Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState5Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState6Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState7Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState8Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState9Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState10Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState11Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState12Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState13Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState14Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState15Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState16Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState17Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState18Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState19Checks.normality ?_ i
  intro i
  refine Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState20Checks.normality ?_ i
  intro i
  exact Fin.cases PrimitiveAffineSixteenFrameRow27NormalNormalityState21Checks.normality (fun i ↦ Fin.elim0 i) i

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27NormalNormalityChecks

end

end
