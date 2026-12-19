import SymmetricSubgroupAsymptotics.Markers.CFSGOrdinarySubgroupFiniteFormula

/-! Any finite cover by ACTUAL soluble containers suffices for ordinary
counting. Maximality, a conjugacy-class theorem and the sharp Pyber bound are
not required. This accepts directly a constructed affine/wreath envelope
menu, while Dixon supplies the alphabet order internally. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGOrdinaryContainerCoverFormula
open MarkedC4 CFSGOrdinaryLargeOrbitDegree CFSGOrdinarySubgroupUpperReduction
open CFSGOrdinarySubgroupFiniteFormula LargeOrbitOrdinaryGeneration ActualLargeOrbitKernel

/-- The only data of a structural soluble-container construction needed
by the counting reduction. This is actual group containment, not an
ordinary or marked subgroup-counting estimate. -/
structure SolubleContainerCover (b : ℕ) where
  Index : Type
  finiteIndex : Finite Index
  group : Index → Subgroup (PermutationGroup b)
  soluble : ∀ i,Group.IsSolvable (group i)
  covers : ∀ G : Subgroup (PermutationGroup b),Group.IsSolvable G → ∃ i,G≤group i

attribute [instance] SolubleContainerCover.finiteIndex

end SymmetricSubgroupAsymptotics.CFSGOrdinaryContainerCoverFormula
