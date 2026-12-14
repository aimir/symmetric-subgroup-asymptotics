import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiE6RawCanonicalAdjoint
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourE6HeisenbergEmbedding
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourE6FixedGeneratedGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGHeisenbergFiniteFieldIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGConjugateSubgroupDegree
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6GeckFixedRangePreimage
import CFSG.HardMathSupport.Lang.AnisoE6.F4GraphFixed

/-! AxiomMath's group `F₄(K)` contains the Heisenberg group `K^(1+8)` for every finite field `K`: it is the group of fixed points
of the graph automorphism of `E₆(K)`. So every proper subgroup of a simple group isomorphic to it has index at least
`p * |K| ^ 4`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.NativeFFourHeisenbergIndex
open CFSG.Models.Chevalley CFSGSerreQuadraticMatrix CFSGHeisenbergCoordinateGroup CFSGHeisenbergFiniteFieldIndex
open CFSGTwistedE6GeckDiagramCovariance CFSGTwistedE6GeckRelativeRootGenerated
open CFSGTwistedE6GeckFixedRangePreimage CFSGFFourE6FixedGeneratedGroup
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable (K : Type) [Field K] [Finite K]

def toE6 : fixedRootGenerated K (RingEquiv.refl K) →* ModGL .E6 K :=
  (adjointGroup .E6 K).subtype.comp ((TauCetiE6RawCanonicalAdjoint.rawEquivAdjoint K).toMonoidHom.comp
    (Subgroup.inclusion (fixedRootGenerated_le_matrixGroup K (RingEquiv.refl K))))

theorem toE6_injective : Function.Injective (toE6 K) :=
  Subtype.val_injective.comp ((TauCetiE6RawCanonicalAdjoint.rawEquivAdjoint K).injective.comp (Subgroup.inclusion_injective _))

def nativeOrbit (neg : Bool) (i : Fin 4) (c : K) : ModGL .E6 K :=
  if neg then f4OrbitYUnit K (Fin.rev i) c else f4OrbitXUnit K (Fin.rev i) c

theorem toE6_root (neg : Bool) (i : Fin 4) (c : K) :
    toE6 K ⟨orbitParameter K neg i c, orbitParameter_mem_generated K (RingEquiv.refl K) neg i c rfl⟩ = nativeOrbit K neg i c := by
  have h : Subgroup.inclusion (fixedRootGenerated_le_matrixGroup K (RingEquiv.refl K))
      ⟨orbitParameter K neg i c, orbitParameter_mem_generated K (RingEquiv.refl K) neg i c rfl⟩ =
      ![canonicalElementaryRoot rawData K neg 0 c * canonicalElementaryRoot rawData K neg 5 c,
        canonicalElementaryRoot rawData K neg 2 c * canonicalElementaryRoot rawData K neg 4 c,
        canonicalElementaryRoot rawData K neg 3 c,
        canonicalElementaryRoot rawData K neg 1 c] i := by
    apply Subtype.ext
    change orbitParameter K neg i c = _
    fin_cases i <;> rfl
  change (TauCetiE6RawCanonicalAdjoint.rawEquivAdjoint K (Subgroup.inclusion _ _)).val = _
  rw [h]
  fin_cases i <;> cases neg <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ',
      map_mul, Subgroup.coe_mul, TauCetiE6RawCanonicalAdjoint.rawEquivAdjoint_root]
    <;> rfl

theorem toE6_mem (g : fixedRootGenerated K (RingEquiv.refl K)) : toE6 K g ∈ twistedFixedGroup .E6 K (RingHom.id K) := by
  have hle : canonicalElementaryGroup CFSGFFourSerreMatrices.realizationData K ≤
      ((twistedFixedGroup .E6 K (RingHom.id K)).comap (toE6 K)).map (fixedRootGenerated K (RingEquiv.refl K)).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro u ⟨neg, a, t, rfl⟩
    rw [folded_root_eq_orbitParameter]
    refine ⟨⟨_, orbitParameter_mem_generated K (RingEquiv.refl K) neg a t rfl⟩, ?_, rfl⟩
    change toE6 K _ ∈ twistedFixedGroup .E6 K (RingHom.id K)
    rw [toE6_root]
    cases neg
    · exact f4OrbitXUnit_mem _ _
    · exact f4OrbitYUnit_mem _ _
  obtain ⟨h, hh, he⟩ := hle (fixedRootGenerated_le_folded K g.2)
  rw [show g = h from Subtype.ext he.symm]
  exact hh

/-- The Heisenberg group in AxiomMath's `F₄(K)`. -/
def heisenberg : Element K 4 →* adjointGroup .F4 K :=
  (CFSG.HardMathSupport.Lang.AnisoE6.e6FixedToF4GroupAll K).comp
    (((toE6 K).codRestrict _ (toE6_mem K)).comp
      ((Subgroup.inclusion (signedFixed_le_generated K (RingEquiv.refl K) false)).comp
        (CFSGFFourE6HeisenbergEmbedding.fixedPositiveHom K)))

theorem heisenberg_injective : Function.Injective (heisenberg K) := by
  intro a b h
  have h1 := CFSG.HardMathSupport.Lang.AnisoE6.e6FixedToF4GroupAll_injective h
  have h2 := toE6_injective K (congrArg (fun z : twistedFixedGroup .E6 K (RingHom.id K) => z.val) h1)
  exact CFSGFFourE6HeisenbergEmbedding.fixedPositiveHom_injective K (Subgroup.inclusion_injective (signedFixed_le_generated K (RingEquiv.refl K) false) h2)

theorem le_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (e : G ≃* adjointGroup .F4 K) (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup G) (hH : H ≠ ⊤) : p * Nat.card K ^ 4 ≤ H.index := by
  let f : Element K 4 →* G := e.symm.toMonoidHom.comp (heisenberg K)
  have hf : Function.Injective f := e.symm.injective.comp (heisenberg_injective K)
  let c : Multiplicative K := Multiplicative.ofAdd 1
  have hc : (central (K := K) (m := 4)) c ≠ 1 := by
    intro he
    have hh : c = 1 := central_injective (he.trans (map_one (central (K := K) (m := 4))).symm)
    exact one_ne_zero (congrArg (fun z : Multiplicative K => z.toAdd) hh)
  have hfc : f ((central (K := K) (m := 4)) c) ≠ 1 := fun he => hc (hf (he.trans (map_one f).symm))
  obtain ⟨x, hx⟩ := CFSGConjugateSubgroupDegree.exists_moved_coset_of_ne_one H hH _ hfc
  letI : MulAction (Element K 4) (G ⧸ H) := MulAction.compHom _ f
  have hb := degree_le_of_central_motion (K := K) (m := 4) p x c hx
  simpa only [Subgroup.index_eq_card] using! hb

end SymmetricSubgroupAsymptotics.NativeFFourHeisenbergIndex
