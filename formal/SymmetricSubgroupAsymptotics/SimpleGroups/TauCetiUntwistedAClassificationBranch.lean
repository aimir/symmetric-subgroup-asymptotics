
import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiClassifiedLieFamilyEquivalences
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedAOldModel

/-! Packaging the actual validated classification A branch.
The separate upstream-only module deliberately uses `import all` to inspect
the actual assembled Steinberg definition. Its public carrier equivalence
allows this legacy consumer to import it normally; no carrier-type cast is used. The actual
endomorphism equation then transports the fixed group, derived subgroup and
full centre together. No replacement carrier or classification assumption is used. -/

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedAClassificationBranch
open TauCeti

/-- The assembled actual endomorphism on this branch is the actual graph-twisted
assembly's map. This equation unfolds the pinned implementation itself. -/
theorem assembled_steinberg_A (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.A r q).Valid) :
    ValidLieTypeIndex.steinberg (⟨LieTypeIndex.A r q,hv⟩ : ValidLieTypeIndex) =
      GraphTwistedIndex.steinberg
        ⟨⟨LieTypeIndex.A r q,hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩ := by
  exact TauCetiClassifiedLieFamilyEquivalences.steinberg_A r q hv

/-- The actual assembled classification group on A_r(q) is literal old PSL.
The equality concerns endomorphisms, so all group operations and centres are
retained by construction, not inferred from equality of orders/carrier labels. -/
def canonicalEquiv (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.A r q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.A r q,hv⟩ : ValidLieTypeIndex) ≃*
      Matrix.ProjectiveSpecialLinearGroup (Fin (r+1))
        (TauCetiUntwistedAOldModel.oldPrimePower q).Field :=
  (TauCetiClassifiedLieFamilyEquivalences.typeAEquiv r q hv).trans
    (TauCetiUntwistedAOldModel.equiv r q hv)

/-- Version for the original validated index selected by classification.
Only its actual constructor equation is supplied; no model comparison is a premise. -/
def equivOfEq (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.val=LieTypeIndex.A r q) :
    ValidLieTypeIndex.Group d ≃* Matrix.ProjectiveSpecialLinearGroup (Fin (r+1))
      (TauCetiUntwistedAOldModel.oldPrimePower q).Field := by
  rcases d with ⟨d,hv⟩
  change d=LieTypeIndex.A r q at hd
  subst d
  exact canonicalEquiv r q hv

/-- Existence packaging for a dispatcher that has retained an actual A-constructor
witness for its original classification index. -/
theorem exists_oldPSL (d : ValidLieTypeIndex)
    (hA : ∃ (r : ℕ) (q : PrimePower), d.val=LieTypeIndex.A r q) :
    ∃ (r : ℕ) (q : PrimePower), Nonempty
      (ValidLieTypeIndex.Group d ≃* Matrix.ProjectiveSpecialLinearGroup (Fin (r+1))
        (TauCetiUntwistedAOldModel.oldPrimePower q).Field) := by
  obtain ⟨r,q,hd⟩ := hA
  exact ⟨r,q,⟨equivOfEq d r q hd⟩⟩

end SymmetricSubgroupAsymptotics.TauCetiUntwistedAClassificationBranch
