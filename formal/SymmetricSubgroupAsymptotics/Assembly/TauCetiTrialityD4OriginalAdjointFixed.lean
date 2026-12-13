import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiD4OriginalAdjointGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreOrdinaryTwistModels
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreModelHomGraph
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence
import CFSG.LieType.Chevalley.TwistMap
import CFSG.Blueprint.Catalog

/-! Concrete triality D4 graph/field transport on the ORIGINAL group,
including both signed root families. Fixed groups are compared through
an actual ambient group equivalence; no central fixed-point lift,
perfectness or named-model recognition condition is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiTrialityD4OriginalAdjointFixed
open TauCeti CFSG.Models.Chevalley CFSGSerreDiagram CFSGSerreOrdinaryTwists
open CFSGSerreModelRootGeneration TauCetiD4OriginalAdjointGroup

def oldAut (K : Type) [Field K] (sigma : K ≃+* K) :=
  CFSGSerreFieldDiagram.modelAutomorphism (CartanMatrix.D 4) K trialityPermutation triality_preserves sigma

private theorem oldAut_root (K : Type) [Field K] (sigma : K ≃+* K)
    (neg : Bool) (i : Fin 4) (c : K) :
    oldAut K sigma (modelRoot (CartanMatrix.D 4) K neg i c) =
      modelRoot (CartanMatrix.D 4) K neg (trialityPermutation i) (sigma c) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  have h := CFSGSerreFieldDiagram.ambientAutomorphism_isRootElement
    (CartanMatrix.D 4) K trialityPermutation triality_preserves sigma neg i c
    (CFSGSerreLocalNilpotence.rootEquiv (CartanMatrix.D 4) K neg i c)
    (CFSGSerreLocalNilpotence.rootEquiv_isRootElement (CartanMatrix.D 4) K neg i c)
  exact h.trans
    (CFSGSerreLocalNilpotence.rootEquiv_isRootElement (CartanMatrix.D 4) K neg
      (trialityPermutation i) (sigma c)).symm

private theorem node_eq (i : Fin 4) :
    TauCetiD4AxiomGeckMatch.node (trialityPermutation i) =
      CFSG.Blueprint.Chevalley.TwistTag.D4.perm (TauCetiD4AxiomGeckMatch.node i) := by
  fin_cases i <;> rfl

private theorem native_root_twist (K : Type) [Field K] [Finite K] (sigma : K ≃+* K)
    (neg : Bool) (i : Fin 4) (c : K) :
    CFSG.Blueprint.Chevalley.twistHom .D4 K sigma.toRingHom (adjointRoot K neg i c).val =
      (adjointRoot K neg (trialityPermutation i) (sigma c)).val := by
  cases neg
  · exact (CFSG.LieType.Chevalley.twistHom_xUnit .D4 K sigma.toRingHom (TauCetiD4AxiomGeckMatch.node i) c).trans
      (congrArg (fun j : Fin 4 => CFSG.Blueprint.Chevalley.xUnit .D4 K j (sigma c))
        (node_eq i).symm)
  · exact (CFSG.LieType.Chevalley.twistHom_yUnit .D4 K sigma.toRingHom (TauCetiD4AxiomGeckMatch.node i) c).trans
      (congrArg (fun j : Fin 4 => CFSG.Blueprint.Chevalley.yUnit .D4 K j (sigma c))
        (node_eq i).symm)

/-- Exact equivariance, established on all ORIGINAL positive and negative
root generators and then on their actual generated group. -/
theorem equivariance (K : Type) [Field K] [Finite K] (sigma : K ≃+* K)
    (g : Model (CartanMatrix.D 4) K) :
    (originalEquivAdjoint K (oldAut K sigma g)).val =
      CFSG.Blueprint.Chevalley.twistHom .D4 K sigma.toRingHom (originalEquivAdjoint K g).val := by
  let e : Model (CartanMatrix.D 4) K →* CFSG.Blueprint.Chevalley.ModGL .D4 K :=
    (CFSG.Blueprint.Chevalley.adjointGroup .D4 K).subtype.comp
      (originalEquivAdjoint K).toMonoidHom
  let f := e.comp (oldAut K sigma).toMonoidHom
  let h := (CFSG.Blueprint.Chevalley.twistHom .D4 K sigma.toRingHom).comp e
  have hle : Subgroup.closure (rootSet (CartanMatrix.D 4) K) ≤ f.eqLocus h := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨neg, i, c, rfl⟩
    change (originalEquivAdjoint K (oldAut K sigma (modelRoot (CartanMatrix.D 4) K neg i c))).val =
      CFSG.Blueprint.Chevalley.twistHom .D4 K sigma.toRingHom
        (originalEquivAdjoint K (modelRoot (CartanMatrix.D 4) K neg i c)).val
    rw [oldAut_root, originalEquivAdjoint_root, originalEquivAdjoint_root]
    exact (native_root_twist K sigma neg i c).symm
  apply hle
  rw [rootSet_generate]
  trivial

private theorem old_mem_fixed (q : CFSG.PrimePower)
    (g : Model (CartanMatrix.D 4) (q.Extension 3)) :
    g.val ∈ fixedSubgroup (CartanMatrix.D 4) (q.Extension 3) CFSG.Models.triality
        (fun _ => q.order) ↔
      oldAut (q.Extension 3) (definingFieldAutomorphism q 3) g = g := by
  apply CFSGSerreModelHomGraph.mem_fixedSubgroup_model_iff
    (CartanMatrix.D 4) (q.Extension 3) CFSG.Models.triality (fun _ => q.order)
    (oldAut (q.Extension 3) (definingFieldAutomorphism q 3)).toMonoidHom
  intro neg i c
  exact oldAut_root (q.Extension 3) (definingFieldAutomorphism q 3) neg i c

/-- The ORIGINAL generated-graph fixed subgroup is the actual Blueprint
adjoint graph/field fixed subgroup, on the SAME finite extension field. -/
def fixedEquiv (q : CFSG.PrimePower) :
    fixedSubgroup (CartanMatrix.D 4) (q.Extension 3) CFSG.Models.triality (fun _ => q.order) ≃*
      CFSG.Blueprint.twistedFixedGroup .D4 (q.Extension 3)
        (definingFieldAutomorphism q 3).toRingHom where
  toFun g :=
    let m : Model (CartanMatrix.D 4) (q.Extension 3) := ⟨g.val, g.property.1⟩
    ⟨(originalEquivAdjoint (q.Extension 3) m).val,
      ⟨(originalEquivAdjoint (q.Extension 3) m).property, by
        have hm := (old_mem_fixed q m).mp g.property
        exact (equivariance (q.Extension 3) (definingFieldAutomorphism q 3) m).symm.trans
          (congrArg (fun z : Model (CartanMatrix.D 4) (q.Extension 3) =>
            (originalEquivAdjoint (q.Extension 3) z).val) hm)⟩⟩
  invFun g :=
    let y : CFSG.Blueprint.Chevalley.adjointGroup .D4 (q.Extension 3) := ⟨g.val, g.property.1⟩
    let m := (originalEquivAdjoint (q.Extension 3)).symm y
    ⟨m.val, (old_mem_fixed q m).mpr (by
      apply (originalEquivAdjoint (q.Extension 3)).injective
      apply Subtype.ext
      have hem : (originalEquivAdjoint (q.Extension 3) m).val = g.val :=
        congrArg (fun x : CFSG.Blueprint.Chevalley.adjointGroup .D4 (q.Extension 3) => x.val) ((originalEquivAdjoint (q.Extension 3)).apply_symm_apply y)
      exact (equivariance (q.Extension 3) (definingFieldAutomorphism q 3) m).trans
        ((congrArg (CFSG.Blueprint.Chevalley.twistHom .D4 (q.Extension 3)
          (definingFieldAutomorphism q 3).toRingHom) hem).trans
            (g.property.2.trans hem.symm)))⟩
  left_inv g := by
    apply Subtype.ext
    exact congrArg (fun x : Model (CartanMatrix.D 4) (q.Extension 3) => x.val) ((originalEquivAdjoint (q.Extension 3)).symm_apply_apply
      (⟨g.val, g.property.1⟩ : Model (CartanMatrix.D 4) (q.Extension 3)))
  right_inv g := by
    apply Subtype.ext
    exact congrArg (fun x : CFSG.Blueprint.Chevalley.adjointGroup .D4 (q.Extension 3) => x.val) ((originalEquivAdjoint (q.Extension 3)).apply_symm_apply
      (⟨g.val, g.property.1⟩ : CFSG.Blueprint.Chevalley.adjointGroup .D4 (q.Extension 3)))
  map_mul' g h := by
    apply Subtype.ext
    exact congrArg (fun x : CFSG.Blueprint.Chevalley.adjointGroup .D4 (q.Extension 3) => x.val) ((originalEquivAdjoint (q.Extension 3)).map_mul
      (⟨g.val, g.property.1⟩ : Model (CartanMatrix.D 4) (q.Extension 3))
      (⟨h.val, h.property.1⟩ : Model (CartanMatrix.D 4) (q.Extension 3)))

private def derivedAmbientEquiv {G : Type*} [Group G] (H : Subgroup G) :
    commutator H ≃* ↥⁅H, H⁆ :=
  (Subgroup.equivMapOfInjective (commutator H) H.subtype H.subtype_injective).trans
    (MulEquiv.subgroupCongr H.map_subtype_commutator)

/-- Both sides retain the centre of the SAME actual derived subgroup. -/
def derivedCenterEquiv (q : CFSG.PrimePower) :
    CFSG.Models.TrialityD4 q ≃*
      CFSG.Blueprint.DerivedCentralQuotient
        (CFSG.Blueprint.twistedFixedGroup .D4 (q.Extension 3)
          (definingFieldAutomorphism q 3).toRingHom) :=
  (DerivedCenterSandwichEquivalence.congr (fixedEquiv q)).trans
    (CFSGCenterQuotientEquiv.equiv (derivedAmbientEquiv _))

end SymmetricSubgroupAsymptotics.TauCetiTrialityD4OriginalAdjointFixed
