import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiE6RawCanonicalAdjoint
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourOriginalGeneratedEquivalence
import CFSG.LieType.Chevalley.GraphFixedF4GroupRestriction

/-! The original characteristic-two F4 source is the literal folded E6
subgroup. Its native image is the entire pure-graph fixed E6 group, proved
by both signed root generators, and hence actual native F4. No simplicity
of the original F4 source or generatedToOriginal is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiFFourOriginalAdjointGroup
open TauCeti CFSG.Models.Chevalley CFSGSerreModelRootGeneration CFSGSerreQuadraticMatrix
open CFSGTwistedE6GeckDiagramCovariance CFSGTwistedE6GeckRelativeRootGenerated
open CFSGTwistedE6GeckFixedRangePreimage CFSGFFourOriginalGeneratedEquivalence
open CFSGFFourOriginalMiddleWords CFSGFFourE6FixedGeneratedGroup
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable (K : Type) [Field K] [Finite K] [CharP K 2]

def toE6Canonical : Model CartanMatrix.F₄ K →* canonicalElementaryGroup rawData K :=
  (Subgroup.inclusion (fixedRootGenerated_le_matrixGroup K (RingEquiv.refl K))).comp
    (modelEquivGenerated K).toMonoidHom

theorem toE6Canonical_root (neg : Bool) (i : Fin 4) (c : K) :
    toE6Canonical K (modelRoot CartanMatrix.F₄ K neg i c) =
      ![canonicalElementaryRoot rawData K neg 0 c * canonicalElementaryRoot rawData K neg 5 c,
        canonicalElementaryRoot rawData K neg 2 c * canonicalElementaryRoot rawData K neg 4 c,
        canonicalElementaryRoot rawData K neg 3 c,
        canonicalElementaryRoot rawData K neg 1 c] i := by
  apply Subtype.ext
  change (modelEquivGenerated K (modelRoot CartanMatrix.F₄ K neg i c)).val = _
  rw [modelEquivGenerated_val, rawHom_root, folded_root_eq_orbitParameter]
  fin_cases i <;> rfl

def sourceMap : Model CartanMatrix.F₄ K →* ModGL .E6 K :=
  (adjointGroup .E6 K).subtype.comp
    ((TauCetiE6RawCanonicalAdjoint.rawEquivAdjoint K).toMonoidHom.comp (toE6Canonical K))

def nativeOrbit (neg : Bool) (i : Fin 4) (c : K) : ModGL .E6 K :=
  if neg then f4OrbitYUnit K (Fin.rev i) c else f4OrbitXUnit K (Fin.rev i) c

theorem sourceMap_root (neg : Bool) (i : Fin 4) (c : K) :
    sourceMap K (modelRoot CartanMatrix.F₄ K neg i c) = nativeOrbit K neg i c := by
  change (TauCetiE6RawCanonicalAdjoint.rawEquivAdjoint K
    (toE6Canonical K (modelRoot CartanMatrix.F₄ K neg i c))).val = _
  rw [toE6Canonical_root]
  fin_cases i <;> cases neg <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ',
      map_mul, Subgroup.coe_mul, TauCetiE6RawCanonicalAdjoint.rawEquivAdjoint_root]
    <;> rfl

theorem sourceMap_injective : Function.Injective (sourceMap K) := by
  intro g h he
  apply (modelEquivGenerated K).injective
  apply Subtype.ext
  change (toE6Canonical K g).val = (toE6Canonical K h).val
  exact congrArg Subtype.val
    ((TauCetiE6RawCanonicalAdjoint.rawEquivAdjoint K).injective (Subtype.ext he))

theorem sourceMap_mem_fixed (g : Model CartanMatrix.F₄ K) :
    sourceMap K g ∈ twistedFixedGroup .E6 K (RingHom.id K) := by
  have hle : Subgroup.closure (rootSet CartanMatrix.F₄ K) ≤
      (twistedFixedGroup .E6 K (RingHom.id K)).comap (sourceMap K) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨neg, i, c, rfl⟩
    change sourceMap K (modelRoot CartanMatrix.F₄ K neg i c) ∈
      twistedFixedGroup .E6 K (RingHom.id K)
    rw [sourceMap_root]
    cases neg
    · exact f4OrbitXUnit_mem _ _
    · exact f4OrbitYUnit_mem _ _
  apply hle
  rw [rootSet_generate]
  trivial

theorem fixed_le_sourceMap_range :
    twistedFixedGroup .E6 K (RingHom.id K) ≤ (sourceMap K).range := by
  rw [twistedFixedGroup_id_eq_closure]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, c, rfl | rfl⟩
  · refine ⟨modelRoot CartanMatrix.F₄ K false (Fin.rev j) c, ?_⟩
    simpa only [nativeOrbit, Bool.false_eq_true, ite_false, Fin.rev_rev] using!
      sourceMap_root K false (Fin.rev j) c
  · refine ⟨modelRoot CartanMatrix.F₄ K true (Fin.rev j) c, ?_⟩
    simpa only [nativeOrbit, ite_true, Fin.rev_rev] using!
      sourceMap_root K true (Fin.rev j) c

def sourceToNativeFixed : Model CartanMatrix.F₄ K →*
    twistedFixedGroup .E6 K (RingHom.id K) :=
  (sourceMap K).codRestrict _ (sourceMap_mem_fixed K)

def sourceEquivNativeFixed : Model CartanMatrix.F₄ K ≃*
    twistedFixedGroup .E6 K (RingHom.id K) :=
  MulEquiv.ofBijective (sourceToNativeFixed K)
    ⟨fun _ _ he => sourceMap_injective K
      (congrArg (fun z : twistedFixedGroup .E6 K (RingHom.id K) => z.val) he), fun g => by
      obtain ⟨x, hx⟩ := fixed_le_sourceMap_range K g.property
      exact ⟨x, Subtype.ext hx⟩⟩

def nativeFixedEquivF4 : twistedFixedGroup .E6 K (RingHom.id K) ≃*
    adjointGroup .F4 K :=
  MulEquiv.ofBijective (e6FixedToF4Group K (CharP.cast_eq_zero K 2))
    ⟨e6FixedToF4Group_injective (CharP.cast_eq_zero K 2),
      e6FixedToF4Group_surjective (CharP.cast_eq_zero K 2)⟩

def originalEquivAdjoint : Model CartanMatrix.F₄ K ≃* adjointGroup .F4 K :=
  (sourceEquivNativeFixed K).trans (nativeFixedEquivF4 K)

def adjointRoot (neg : Bool) (i : Fin 4) (c : K) : adjointGroup .F4 K :=
  ⟨if neg then yUnit .F4 K (Fin.rev i) c else xUnit .F4 K (Fin.rev i) c, by
    cases neg
    · exact xUnit_mem_adjointGroup (τ := .F4) _ _
    · exact yUnit_mem_adjointGroup (τ := .F4) _ _⟩

theorem originalEquivAdjoint_root (neg : Bool) (i : Fin 4) (c : K) :
    originalEquivAdjoint K (modelRoot CartanMatrix.F₄ K neg i c) =
      adjointRoot K neg i c := by
  apply Subtype.ext
  cases neg
  · have he : sourceToNativeFixed K (modelRoot CartanMatrix.F₄ K false i c) =
        ⟨f4OrbitXUnit K (Fin.rev i) c, f4OrbitXUnit_mem _ _⟩ :=
      Subtype.ext (sourceMap_root K false i c)
    change e6FixedToF4 K (sourceToNativeFixed K (modelRoot CartanMatrix.F₄ K false i c)) = _
    rw [he]
    exact e6FixedToF4_f4OrbitXUnit (CharP.cast_eq_zero K 2) _ _
  · have he : sourceToNativeFixed K (modelRoot CartanMatrix.F₄ K true i c) =
        ⟨f4OrbitYUnit K (Fin.rev i) c, f4OrbitYUnit_mem _ _⟩ :=
      Subtype.ext (sourceMap_root K true i c)
    change e6FixedToF4 K (sourceToNativeFixed K (modelRoot CartanMatrix.F₄ K true i c)) = _
    rw [he]
    exact e6FixedToF4_f4OrbitYUnit (CharP.cast_eq_zero K 2) _ _

end SymmetricSubgroupAsymptotics.TauCetiFFourOriginalAdjointGroup
