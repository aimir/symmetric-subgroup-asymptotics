module

public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegreeEightOrderCoverage
public import SymmetricSubgroupAsymptotics.Binary.Degree.BinaryDegreeEightNormalizerSaturatedDirect

@[expose] public section

/-!
# Order-weighted direct ownership in degree eight

The weighted form of `BinaryDegreeEightNormalizerSaturatedDirect`. A subgroup is a direct
owner when one of its binary orbits of size eight has a normal axis with an order-weighted
direct entry. These subgroups satisfy a weighted recurrence with a decaying row. Every
degree-eight orbit of any other subgroup has a carrier route.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical Pointwise

namespace SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegreeEightOrderDirect

open SymmetricSubgroupAsymptotics
open BinaryDegreeEightPhysicalAnalyticClosure
open BinaryDegreeEightOrderCoverage

/-- An order-weighted direct entry on a raw axis, with a proof that the axis is normal. -/
def HasOrderEntryAxis (U : Subgroup (Equiv.Perm (Fin 8)))
    (N : Subgroup U) : Prop :=
  ∃ hN : N.Normal, Nonempty (@OrderEntry8 U N hN)

theorem hasOrderEntryAxis_map
    {U V : Subgroup (Equiv.Perm (Fin 8))} (e : U ≃* V)
    {N : Subgroup U} (H : HasOrderEntryAxis U N) :
    HasOrderEntryAxis V (N.map e.toMonoidHom) := by
  obtain ⟨hN,⟨E⟩⟩ := H
  let hM : (N.map e.toMonoidHom).Normal :=
    Subgroup.Normal.map hN e.toMonoidHom e.surjective
  refine ⟨hM,?_⟩
  letI : N.Normal := hN
  letI : (N.map e.toMonoidHom).Normal := hM
  exact ⟨OrderDirectEntry.transport e rfl E⟩

theorem nonemptyOrderEntry_of_hasOrderEntryAxis
    {U : Subgroup (Equiv.Perm (Fin 8))}
    (A : {N : Subgroup U // N.Normal})
    (H : HasOrderEntryAxis U A.1) : Nonempty (OrderEntry8 U A.1) := by
  obtain ⟨hN,hE⟩ := H
  letI : A.1.Normal := hN
  simpa only using! hE

/-- The literal axis of an eight-point orbit has an order-weighted entry or a carrier
route. -/
theorem order_or_carrier {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} (W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness H) :
    Nonempty (OrderEntry8 W.action W.axis) ∨ CarrierOwner W.action W.axis :=
  complete_axis_order_or_carrier W.action W.action_binary
    (by
      intro x y
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq W.action x y
      exact ⟨g,g.property,hg⟩) W.axis

/-- Subgroups with an eight-point orbit whose axis has an order-weighted entry. -/
def directFamily (n : ℕ) : Set (Subgroup (Equiv.Perm (Fin n))) :=
  {H | ∃ W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness H, Nonempty (OrderEntry8 W.action W.axis)}

/-- Outside the direct family, every eight-point orbit has a carrier route. -/
theorem carrier_of_not_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (hH : H ∉ directFamily n) (W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness H) :
    CarrierOwner W.action W.axis := by
  rcases order_or_carrier W with hentry | hcarrier
  · exact False.elim (hH ⟨W,hentry⟩)
  · exact hcarrier

/-- The axes with an order-weighted entry, as a selection on each transitive action. -/
def selection (i : BinaryDegreeEightNormalizerSaturatedDirect.Action) : OrderPartialSelection (h := 4) (BinaryDegreeEightNormalizerSaturatedDirect.action i) where
  Active := HasOrderEntryAxis (BinaryDegreeEightNormalizerSaturatedDirect.action i)
  active_natural := by
    intro c N hN
    exact hasOrderEntryAxis_map ((BinaryDegreeEightNormalizerSaturatedDirect.action i).normalizerMonoidHom c) hN
  entry := by
    intro A hA
    exact Classical.choice (nonemptyOrderEntry_of_hasOrderEntryAxis A hA)

def localPredicate {b : ℕ} (i : BinaryDegreeEightNormalizerSaturatedDirect.Action)
    (K : Subgroup (BinaryDegreeEightNormalizerSaturatedDirect.action i × Equiv.Perm (Fin b))) : Prop :=
  (selection i).toPartial.predicate K

theorem localPredicate_natural {b : ℕ} (i : BinaryDegreeEightNormalizerSaturatedDirect.Action) :
    FusionOrbitNatural (BinaryDegreeEightNormalizerSaturatedDirect.action i) (localPredicate (b := b) i) :=
  (selection i).toPartial.predicate_natural

theorem directFamily_cover {n : ℕ} (hn : 8 ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hH : H ∈ directFamily n) :
    ∃ i : BinaryDegreeEightNormalizerSaturatedDirect.Action,
      H ∈ FusionCanonicalFamily (h := 4) (BinaryDegreeEightNormalizerSaturatedDirect.action i) hn (localPredicate i) := by
  obtain ⟨W,hentry⟩ := hH
  let i : BinaryDegreeEightNormalizerSaturatedDirect.Action := ⟨W.action,W.action_binary,inferInstance⟩
  refine ⟨i,?_⟩
  apply fusionCanonicalFamily_of_chart (h := 4) (BinaryDegreeEightNormalizerSaturatedDirect.action i) hn H W.chart
    W.pulled_preserves W.first_projection (localPredicate i)
  change HasOrderEntryAxis W.action W.axis
  exact ⟨W.axis_normal,hentry⟩

/-- The weighted form of `BinaryDegreeEightNormalizerSaturatedDirect.directRow`. -/
def directRow (s n m : ℕ) : ℝ :=
  weightedPhysicalDirectRow (fun _ : BinaryDegreeEightNormalizerSaturatedDirect.Action => 4) BinaryDegreeEightNormalizerSaturatedDirect.action s
    (fun i A => (selection i).toPartial.prefixDegree A)
    (fun i A => (selection i).toPartial.liftConstant A)
    (fun i A => (selection i).toPartial.gapParameter A) n m

theorem directRow_nonneg (s n m : ℕ) : 0 ≤ directRow s n m :=
  weightedPhysicalDirectRow_nonneg (fun _ : BinaryDegreeEightNormalizerSaturatedDirect.Action => 4) BinaryDegreeEightNormalizerSaturatedDirect.action s _ _ _
    (fun i A => (selection i).toPartial.liftConstant_nonneg A) n m

theorem directRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : directRow s n m = 0 :=
  weightedPhysicalDirectRow_forward (fun _ : BinaryDegreeEightNormalizerSaturatedDirect.Action => 4) BinaryDegreeEightNormalizerSaturatedDirect.action s _ _ _
    (fun i A => (selection i).toPartial.prefix_lt (by decide) A) hnm

/-- The weighted form of `BinaryDegreeEightNormalizerSaturatedDirect.direct_recurrence`. -/
theorem direct_orderRecurrence (s n : ℕ) (hn : 8 ≤ n) :
    familyOrderSum s (directFamily n) / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, directRow s n m * orderMomentRatio s m :=
  fusionPhysicalUnion_direct_orderRecurrence (fun _ : BinaryDegreeEightNormalizerSaturatedDirect.Action => 4) BinaryDegreeEightNormalizerSaturatedDirect.action s n
    (fun _ => hn) (directFamily n)
    (fun i => localPredicate i) (fun i => localPredicate_natural i)
    (directFamily_cover hn)
    (fun i A => (selection i).toPartial.prefixDegree A)
    (fun i A => (selection i).toPartial.liftConstant A)
    (fun i A => (selection i).toPartial.gapParameter A)
    (fun i A J => (selection i).toPartial.momentWeight A J)
    (fun i A => (selection i).toPartial.prefix_lt (by decide) A)
    (fun i A => (selection i).toPartial.liftConstant_nonneg A)
    (fun i A J => (selection i).toPartial.original_envelope A J)
    (fun i A => (selection i).firstOrderMoment_le A s (n - 2 * 4))

theorem directRow_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, directRow s n m) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  weightedPhysicalDirectRow_decay (fun _ : BinaryDegreeEightNormalizerSaturatedDirect.Action => 4) BinaryDegreeEightNormalizerSaturatedDirect.action s
    (fun i A => (selection i).toPartial.prefixDegree A)
    (fun i A => (selection i).toPartial.markerHalf A)
    (fun i A => (selection i).toPartial.liftConstant A)
    (fun i A => (selection i).toPartial.gapParameter A)
    (fun i A => (selection i).toPartial.prefix_lt (by decide) A)
    (fun i A => (selection i).toPartial.prefix_eq_two_mul A)
    (fun i A => (selection i).toPartial.liftConstant_nonneg A)
    (fun i A => (selection i).toPartial.gapParameter_pos A)

end SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegreeEightOrderDirect

end
