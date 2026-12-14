module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType

/-! The private implementation is inspected ONLY in this new-style module,
which imports no legacy SSA source. The exported equations/equivalences let
legacy proof consumers use actual classified carriers without import-all.
No mathematical premise, source reconstruction or carrier-name cast occurs. -/
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiClassifiedLieFamilyEquivalences
open TauCeti

theorem steinberg_A (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid) :
    ValidLieTypeIndex.steinberg (⟨LieTypeIndex.A r q,hv⟩ : ValidLieTypeIndex) =
      GraphTwistedIndex.steinberg
        ⟨⟨LieTypeIndex.A r q,hv⟩,by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩ := by
  rfl

theorem steinberg_C (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.C r q).Valid) :
    ValidLieTypeIndex.steinberg (⟨LieTypeIndex.C r q,hv⟩ : ValidLieTypeIndex) =
      GraphTwistedIndex.steinberg
        ⟨⟨LieTypeIndex.C r q,hv⟩,by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩ := by
  rfl

theorem steinberg_twistedA (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    ValidLieTypeIndex.steinberg (⟨LieTypeIndex.twistedA r q,hv⟩ : ValidLieTypeIndex) =
      GraphTwistedIndex.steinberg
        ⟨⟨LieTypeIndex.twistedA r q,hv⟩,by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩ := by
  rfl

def typeAEquiv (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.A r q,hv⟩ : ValidLieTypeIndex) ≃*
      (TypeALieIndex.ofA r q hv).Group := by
  change FixedPointCandidate (ValidLieTypeIndex.steinberg (⟨LieTypeIndex.A r q,hv⟩ : ValidLieTypeIndex)) ≃* _
  rw [steinberg_A,GraphTwistedIndex.steinberg_A]
  exact MulEquiv.refl _

def typeCEquiv (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.C r q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.C r q,hv⟩ : ValidLieTypeIndex) ≃*
      (TypeCLieIndex.of r q hv).Group := by
  change FixedPointCandidate (ValidLieTypeIndex.steinberg (⟨LieTypeIndex.C r q,hv⟩ : ValidLieTypeIndex)) ≃* _
  rw [steinberg_C,GraphTwistedIndex.steinberg_C]
  exact MulEquiv.refl _

def twistedAEquiv (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedA r q,hv⟩ : ValidLieTypeIndex) ≃*
      (TypeALieIndex.ofTwistedA r q hv).Group := by
  change FixedPointCandidate
    (ValidLieTypeIndex.steinberg (⟨LieTypeIndex.twistedA r q,hv⟩ : ValidLieTypeIndex)) ≃* _
  rw [steinberg_twistedA,GraphTwistedIndex.steinberg_twistedA]
  exact MulEquiv.refl _

end SymmetricSubgroupAsymptotics.TauCetiClassifiedLieFamilyEquivalences
