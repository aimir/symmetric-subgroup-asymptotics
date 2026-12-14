import SymmetricSubgroupAsymptotics.Assembly.TauCetiE6OriginalAdjointRootMaps
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreOrdinaryTwistModels
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreModelHomGraph
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence
import CFSG.LieType.Chevalley.TwistMap
import CFSG.Blueprint.Catalog

/-! Concrete ordinary E6 graph/field transport on the ORIGINAL group,
including both signed root families. Fixed groups are compared through
an actual ambient group equivalence; no central fixed-point lift,
perfectness or named-model recognition condition is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiTwistedE6OriginalAdjointFixed
open TauCeti CFSG.Models.Chevalley CFSGSerreDiagram CFSGSerreOrdinaryTwists
open CFSGSerreModelRootGeneration TauCetiE6OriginalAdjointGroupEquivalence
open TauCetiE6OriginalAdjointRootMaps

def oldAut (K : Type) [Field K] (sigma : K ≃+* K) :=
  CFSGSerreFieldDiagram.modelAutomorphism CartanMatrix.E₆ K e6Permutation e6_preserves sigma

private theorem oldAut_root (K : Type) [Field K] (sigma : K ≃+* K)
    (neg : Bool) (i : Fin 6) (c : K) :
    oldAut K sigma (modelRoot CartanMatrix.E₆ K neg i c) =
      modelRoot CartanMatrix.E₆ K neg (e6Permutation i) (sigma c) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  have h := CFSGSerreFieldDiagram.ambientAutomorphism_isRootElement
    CartanMatrix.E₆ K e6Permutation e6_preserves sigma neg i c
    (CFSGSerreLocalNilpotence.rootEquiv CartanMatrix.E₆ K neg i c)
    (CFSGSerreLocalNilpotence.rootEquiv_isRootElement CartanMatrix.E₆ K neg i c)
  exact h.trans
    (CFSGSerreLocalNilpotence.rootEquiv_isRootElement CartanMatrix.E₆ K neg
      (e6Permutation i) (sigma c)).symm

private theorem node_eq (i : Fin 6) : e6Permutation i = CFSG.Blueprint.Chevalley.TwistTag.E6.perm i := by
  fin_cases i <;> rfl

private theorem native_root_twist (K : Type) [Field K] [Finite K] (sigma : K ≃+* K)
    (neg : Bool) (i : Fin 6) (c : K) :
    CFSG.Blueprint.Chevalley.twistHom .E6 K sigma.toRingHom (adjointRoot K neg i c).val =
      (adjointRoot K neg (e6Permutation i) (sigma c)).val := by
  cases neg
  · exact (CFSG.LieType.Chevalley.twistHom_xUnit .E6 K sigma.toRingHom i c).trans
      (congrArg (fun j : Fin 6 => CFSG.Blueprint.Chevalley.xUnit .E6 K j (sigma c))
        (node_eq i).symm)
  · exact (CFSG.LieType.Chevalley.twistHom_yUnit .E6 K sigma.toRingHom i c).trans
      (congrArg (fun j : Fin 6 => CFSG.Blueprint.Chevalley.yUnit .E6 K j (sigma c))
        (node_eq i).symm)

/-- Exact equivariance, established on all ORIGINAL positive and negative
root generators and then on their actual generated group. -/
theorem equivariance (K : Type) [Field K] [Finite K] (sigma : K ≃+* K)
    (g : Model CartanMatrix.E₆ K) :
    (originalEquivAdjoint K (oldAut K sigma g)).val =
      CFSG.Blueprint.Chevalley.twistHom .E6 K sigma.toRingHom (originalEquivAdjoint K g).val := by
  let e : Model CartanMatrix.E₆ K →* CFSG.Blueprint.Chevalley.ModGL .E6 K :=
    (CFSG.Blueprint.Chevalley.adjointGroup .E6 K).subtype.comp
      (originalEquivAdjoint K).toMonoidHom
  let f := e.comp (oldAut K sigma).toMonoidHom
  let h := (CFSG.Blueprint.Chevalley.twistHom .E6 K sigma.toRingHom).comp e
  have hle : Subgroup.closure (rootSet CartanMatrix.E₆ K) ≤ f.eqLocus h := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨neg, i, c, rfl⟩
    change (originalEquivAdjoint K (oldAut K sigma (modelRoot CartanMatrix.E₆ K neg i c))).val =
      CFSG.Blueprint.Chevalley.twistHom .E6 K sigma.toRingHom
        (originalEquivAdjoint K (modelRoot CartanMatrix.E₆ K neg i c)).val
    rw [oldAut_root, originalEquivAdjoint_root, originalEquivAdjoint_root]
    exact (native_root_twist K sigma neg i c).symm
  apply hle
  rw [rootSet_generate]
  trivial

private theorem old_mem_fixed (q : CFSG.PrimePower)
    (g : Model CartanMatrix.E₆ (q.Extension 2)) :
    g.val ∈ fixedSubgroup CartanMatrix.E₆ (q.Extension 2) CFSG.Models.e6Twist
        (fun _ => q.order) ↔
      oldAut (q.Extension 2) (definingFieldAutomorphism q 2) g = g := by
  apply CFSGSerreModelHomGraph.mem_fixedSubgroup_model_iff
    CartanMatrix.E₆ (q.Extension 2) CFSG.Models.e6Twist (fun _ => q.order)
    (oldAut (q.Extension 2) (definingFieldAutomorphism q 2)).toMonoidHom
  intro neg i c
  exact oldAut_root (q.Extension 2) (definingFieldAutomorphism q 2) neg i c

/-- The ORIGINAL generated-graph fixed subgroup is the actual Blueprint
adjoint graph/field fixed subgroup, on the SAME finite extension field. -/
def fixedEquiv (q : CFSG.PrimePower) :
    fixedSubgroup CartanMatrix.E₆ (q.Extension 2) CFSG.Models.e6Twist (fun _ => q.order) ≃*
      CFSG.Blueprint.twistedFixedGroup .E6 (q.Extension 2)
        (definingFieldAutomorphism q 2).toRingHom where
  toFun g :=
    let m : Model CartanMatrix.E₆ (q.Extension 2) := ⟨g.val, g.property.1⟩
    ⟨(originalEquivAdjoint (q.Extension 2) m).val,
      ⟨(originalEquivAdjoint (q.Extension 2) m).property, by
        have hm := (old_mem_fixed q m).mp g.property
        exact (equivariance (q.Extension 2) (definingFieldAutomorphism q 2) m).symm.trans
          (congrArg (fun z : Model CartanMatrix.E₆ (q.Extension 2) =>
            (originalEquivAdjoint (q.Extension 2) z).val) hm)⟩⟩
  invFun g :=
    let y : CFSG.Blueprint.Chevalley.adjointGroup .E6 (q.Extension 2) := ⟨g.val, g.property.1⟩
    let m := (originalEquivAdjoint (q.Extension 2)).symm y
    ⟨m.val, (old_mem_fixed q m).mpr (by
      apply (originalEquivAdjoint (q.Extension 2)).injective
      apply Subtype.ext
      have hem : (originalEquivAdjoint (q.Extension 2) m).val = g.val :=
        congrArg Subtype.val ((originalEquivAdjoint (q.Extension 2)).apply_symm_apply y)
      exact (equivariance (q.Extension 2) (definingFieldAutomorphism q 2) m).trans
        ((congrArg (CFSG.Blueprint.Chevalley.twistHom .E6 (q.Extension 2)
          (definingFieldAutomorphism q 2).toRingHom) hem).trans
            (g.property.2.trans hem.symm)))⟩
  left_inv g := by
    apply Subtype.ext
    exact congrArg (fun x : Model CartanMatrix.E₆ (q.Extension 2) => x.val) ((originalEquivAdjoint (q.Extension 2)).symm_apply_apply
      (⟨g.val, g.property.1⟩ : Model CartanMatrix.E₆ (q.Extension 2)))
  right_inv g := by
    apply Subtype.ext
    exact congrArg (fun x : CFSG.Blueprint.Chevalley.adjointGroup .E6 (q.Extension 2) => x.val) ((originalEquivAdjoint (q.Extension 2)).apply_symm_apply
      (⟨g.val, g.property.1⟩ : CFSG.Blueprint.Chevalley.adjointGroup .E6 (q.Extension 2)))
  map_mul' g h := by
    apply Subtype.ext
    exact congrArg (fun x : CFSG.Blueprint.Chevalley.adjointGroup .E6 (q.Extension 2) => x.val) ((originalEquivAdjoint (q.Extension 2)).map_mul
      (⟨g.val, g.property.1⟩ : Model CartanMatrix.E₆ (q.Extension 2))
      (⟨h.val, h.property.1⟩ : Model CartanMatrix.E₆ (q.Extension 2)))

private def derivedAmbientEquiv {G : Type*} [Group G] (H : Subgroup G) :
    commutator H ≃* ↥⁅H, H⁆ :=
  (Subgroup.equivMapOfInjective (commutator H) H.subtype H.subtype_injective).trans
    (MulEquiv.subgroupCongr H.map_subtype_commutator)

/-- Both sides retain the centre of the SAME actual derived subgroup. -/
def derivedCenterEquiv (q : CFSG.PrimePower) :
    CFSG.Models.TwistedE6 q ≃*
      CFSG.Blueprint.DerivedCentralQuotient
        (CFSG.Blueprint.twistedFixedGroup .E6 (q.Extension 2)
          (definingFieldAutomorphism q 2).toRingHom) :=
  (DerivedCenterSandwichEquivalence.congr (fixedEquiv q)).trans
    (CFSGCenterQuotientEquiv.equiv (derivedAmbientEquiv _))

end SymmetricSubgroupAsymptotics.TauCetiTwistedE6OriginalAdjointFixed
