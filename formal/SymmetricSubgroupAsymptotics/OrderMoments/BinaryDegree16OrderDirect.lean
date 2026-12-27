module

public import SymmetricSubgroupAsymptotics.OrderMoments.OrderDirectEntry
public import SymmetricSubgroupAsymptotics.Binary.Degree.BinaryDegree16NormalizerSaturatedDirect
public import SymmetricSubgroupAsymptotics.Binary.Degree.BinaryDegree16SplitCatalogueOwners

@[expose] public section

/-!
# Order-weighted direct ownership in degree sixteen

The weighted form of `BinaryDegree16NormalizerSaturatedDirect`. Every normal axis of a
transitive binary action of degree sixteen has a direct entry with order-weighted moments, or
one of the two carrier routes. The entries are the central cuts, the order and character
certificates, and the pair certificates of the catalogue actions 16T1098 and 16T1086. The
conjugation of a split residual to its catalogue action is taken from
`BinaryDegree16SplitCatalogueOwners.residual_catalogue_owner`.

A subgroup is a direct owner when one of its binary orbits of size sixteen has an axis with
such an entry. These subgroups satisfy a weighted recurrence with a decaying row. Every
sixteen-point orbit of any other subgroup has a carrier route.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical Pointwise

namespace SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegree16OrderDirect

open SymmetricSubgroupAsymptotics
open BinaryDegree16SplitAnalyticClosure

/-- The order-weighted direct interface on sixteen points. -/
abbrev OrderEntry16 (U : Subgroup (Equiv.Perm (Fin 16)))
    (N : Subgroup U) [N.Normal] :=
  @OrderDirectEntry 8 U N inferInstance

section Entries

variable {U : Subgroup (Equiv.Perm (Fin 16))} {N : Subgroup U} [N.Normal]

/-- The weighted form of `BinaryDegree16SplitFrontier.cutEntry`. -/
def cutEntry (F : BinaryPairFrame U (Fin 8))
    (C : Submodule (ZMod 2) (F.kernelSpace ⧸ F.normalSpace N))
    (hC : C≤(F.sectionRepresentation N).invariants)
    (hcost : (2:ℝ)*Module.finrank (ZMod 2) C+
      4*representationSchurCapacity (F.cutRepresentation N C hC)≤6) :
    OrderEntry16 U N where
  toBinaryOriginalWeightedDirectEntry :=
    BinaryDegree16DirectOwnerRouting.acceptedEntry_weighted
      (BinaryDegree16SplitFrontier.cutEntry F C hC hcost)
  orderMoment_le := by
    intro s b q
    exact OriginalCentralCutFusion.momentWeight_orderMoment_le
      (BinaryDegree16SplitFrontier.sectionModule (N := N) F) ⟨C,hC⟩
      F.top.range.subtype Subtype.val_injective (F.sectionTopQuotient N)
      (F.sectionTopQuotient_surjective N) s b q

/-- The weighted form of `BinaryDegree16DirectOwnerRouting.pullbackConjugateAcceptedEntry`. -/
def pullbackConjugateEntry
    {V : Subgroup (Equiv.Perm (Fin 16))}
    (g : Equiv.Perm (Fin 16)) (hg : MulAut.conj g • U = V)
    (E : OrderEntry16 V (actionConjugacyNormal g hg N)) :
    OrderEntry16 U N := by
  have haxis :
      (actionConjugacyNormal g hg N).map
        (actionConjugacyEquiv g hg).symm.toMonoidHom = N := by
    rw [actionConjugacyNormal,Subgroup.map_map]
    simpa using! Subgroup.map_id N
  exact OrderDirectEntry.transport
    (actionConjugacyEquiv g hg).symm haxis E

end Entries

/-- The weighted form of `BinaryDegree16SplitFrontier.axis_frontier`. -/
theorem axis_frontier (U : Subgroup (Equiv.Perm (Fin 16)))
    [MulAction.IsPretransitive U (Fin 16)] (hU : IsPGroup 2 U)
    (N : Subgroup U) [N.Normal] :
    Nonempty (OrderEntry16 U N) ∨
      Nonempty (BinaryDegree16SplitFrontier.SplitResidual U N) := by
  classical
  obtain ⟨F⟩ := transitiveBinaryPairFrame_nonempty 3 U hU (by norm_num)
  letI : MulAction.IsPretransitive F.top.range (Fin 8) := F.top_pretransitive
  have hI : Nat.card (Fin 8)=8 := Nat.card_fin 8
  rcases F.eight_section_residual_reduction N hU hI with
    hcut | horder | hcharacter | hres
  · obtain ⟨C,hC,hcost⟩ := hcut
    exact Or.inl ⟨cutEntry F C hC hcost⟩
  · let C : BinaryTargetOrderCertificate U N :=
      BinaryOrderPrunedCoverage.certificateOfQuotientCard U N
        (a := 7) horder.2 (by decide)
    exact Or.inl ⟨OrderDirectEntry.ofOrderSevenCharacter (h := 8) (by decide) hU (.inl C)⟩
  · let C : BinarySevenCharacterCriterion (U⧸N) 16 := by
      simpa only [Nat.card_fin] using! hcharacter.some
    exact Or.inl ⟨OrderDirectEntry.ofOrderSevenCharacter (h := 8) (by decide) hU (.inr C)⟩
  · obtain ⟨htop,_,htarget,_,_,hsource⟩ :=
      F.eight_rank_two_original_orders N hU hI hres
    by_cases hsmall : Nat.card F.top.range=8
    · let C : BinaryTargetOrderCertificate U N :=
        BinaryOrderPrunedCoverage.certificateOfQuotientCard U N
          (a := 7) (htarget hsmall) (by decide)
      exact Or.inl ⟨OrderDirectEntry.ofOrderSevenCharacter (h := 8) (by decide) hU (.inl C)⟩
    have hlarge : 8<Nat.card F.top.range := by
      rcases htop with h | h | h <;> omega
    by_cases hp : ∃ h,
        F.rankTwoTranslationParity N hU hI hres hlarge h≠0
    · let C : BinarySevenCharacterCriterion (U⧸N) 16 := by
        simpa only [Nat.card_fin] using!
          F.rankTwoNonzeroParitySevenCriterion N hU hI hres hlarge hp
      exact Or.inl ⟨OrderDirectEntry.ofOrderSevenCharacter (h := 8) (by decide) hU (.inr C)⟩
    · have hzero : ∀ h,
          F.rankTwoTranslationParity N hU hI hres hlarge h=0 :=
        fun h => not_ne_iff.mp (fun hh => hp ⟨h,hh⟩)
      obtain ⟨a,ha⟩ :=
        F.rankTwo_zero_first_parity_physical_conjugate N hU hI hres hlarge hzero
      have ht : Nat.card F.top.range=16 ∨ Nat.card F.top.range=32 := by
        rcases htop with h | h | h
        · exact False.elim (hsmall h)
        · exact Or.inl h
        · exact Or.inr h
      have hs : Nat.card U=1024 ∨ Nat.card U=2048 := by
        rcases ht with ht | ht
        · left
          omega
        · right
          omega
      exact Or.inr ⟨⟨F,hres,a,ha,ht,hs⟩⟩

/-- The weighted form of `BinarySelectedPairDirectOwners16.T1098.accepted_entry`. -/
theorem t1098_entry (hU : IsPGroup 2 BinaryPairBinding16T1098.Original)
    (N : Subgroup BinaryPairBinding16T1098.Original) [N.Normal] :
    Nonempty (OrderEntry16 BinaryPairBinding16T1098.Original N) := by
  obtain ⟨C,heven⟩ := BinarySelectedPairDirectOwners16.T1098.physical_pair_even N
  exact ⟨OrderDirectEntry.ofPair (h := 8) hU C heven⟩

/-- The weighted form of `BinarySelectedPairDirectOwners16.T1086.accepted_entry_or_transport`. -/
theorem t1086_entry_or_transport (hU : IsPGroup 2 BinaryPairBinding16T1086.Original)
    (N : Subgroup BinaryPairBinding16T1086.Original) [N.Normal] :
    Nonempty (OrderEntry16 BinaryPairBinding16T1086.Original N) ∨
      (BinaryNormalTransport16T1086.chart.source=BinaryPairBinding16T1086.Original ∧
        BinaryNormalTransport16T1086.chart.axis=
          N.map BinaryPairBinding16T1086.Original.subtype) := by
  rcases BinaryPairAcceptance16T1086.accepted_or_exceptional_even N with
      ⟨C,hwidth,heven⟩ | ⟨i,hi,rfl⟩
  · let P := SymmetricSubgroupAsymptotics.BinaryPhysicalPairCertificate.ofLocal
      BinaryPairBinding16T1086.physicalFrame BinaryPairBinding16T1086.generators
      BinaryPairBinding16T1086.generators_full C (by simpa only [Nat.card_fin] using! hwidth)
    exact Or.inl ⟨OrderDirectEntry.ofPair (h := 8) hU P heven⟩
  · change i=2 at hi
    subst i
    exact Or.inr ⟨BinaryNormalTransport16T1086.source_eq,
      BinaryNormalTransport16T1086.axis_eq⟩

/-- Every normal axis of a transitive binary degree-sixteen action has an order-weighted
direct entry or a carrier route. -/
theorem complete_axis_order_or_carrier (U : Subgroup (Equiv.Perm (Fin 16)))
    [MulAction.IsPretransitive U (Fin 16)] (hU : IsPGroup 2 U)
    (N : Subgroup U) [N.Normal] :
    Nonempty (OrderEntry16 U N) ∨ CarrierOwner U N := by
  rcases axis_frontier U hU N with h | hR
  · exact Or.inl h
  · obtain ⟨R⟩ := hR
    rcases BinaryDegree16SplitCatalogueOwners.residual_catalogue_owner hU R with
      ⟨g,hg,_⟩ | ⟨g,hg,_⟩ | ⟨g,hg,row,profile,profile_eq⟩
    · have htarget : IsPGroup 2 BinaryPairBinding16T1098.Original :=
        hU.of_equiv (actionConjugacyEquiv g hg)
      obtain ⟨E⟩ := t1098_entry htarget (actionConjugacyNormal g hg N)
      exact Or.inl ⟨pullbackConjugateEntry g hg E⟩
    · have htarget : IsPGroup 2 BinaryPairBinding16T1086.Original :=
        hU.of_equiv (actionConjugacyEquiv g hg)
      rcases t1086_entry_or_transport htarget (actionConjugacyNormal g hg N) with
        hE | ⟨hsource,haxis⟩
      · obtain ⟨E⟩ := hE
        exact Or.inl ⟨pullbackConjugateEntry g hg E⟩
      · exact Or.inr (.t1086 g hg
          ⟨BinaryExceptional16CyclicOwner.AxisOwner.ofEqualities hsource haxis⟩
          ⟨t1086MixtureFamily,rfl⟩)
    · exact Or.inr (.t1332 g hg row ⟨t1332MixtureFamily profile,profile_eq⟩)

/-! ## The direct family and its recurrence -/

/-- An order-weighted entry on a raw axis, with a proof that the axis is normal. -/
def HasOrderEntryAxis (U : Subgroup (Equiv.Perm (Fin 16)))
    (N : Subgroup U) : Prop :=
  ∃ hN : N.Normal, Nonempty (@OrderEntry16 U N hN)

theorem hasOrderEntryAxis_map
    {U V : Subgroup (Equiv.Perm (Fin 16))} (e : U ≃* V)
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
    {U : Subgroup (Equiv.Perm (Fin 16))}
    (A : {N : Subgroup U // N.Normal})
    (H : HasOrderEntryAxis U A.1) : Nonempty (OrderEntry16 U A.1) := by
  obtain ⟨hN,hE⟩ := H
  letI : A.1.Normal := hN
  simpa only using! hE

/-- The literal axis of a sixteen-point orbit has an order-weighted entry or a carrier
route. -/
theorem order_or_carrier {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness H) :
    Nonempty (OrderEntry16 W.action W.axis) ∨ CarrierOwner W.action W.axis :=
  complete_axis_order_or_carrier W.action W.action_binary W.axis

/-- Subgroups with a sixteen-point orbit whose axis has an order-weighted entry. -/
def directFamily (n : ℕ) : Set (Subgroup (Equiv.Perm (Fin n))) :=
  {H | ∃ W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness H,
    Nonempty (OrderEntry16 W.action W.axis)}

/-- Outside the direct family, every sixteen-point orbit has a carrier route. -/
theorem carrier_of_not_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (hH : H ∉ directFamily n) (W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness H) :
    CarrierOwner W.action W.axis := by
  rcases order_or_carrier W with hentry | hcarrier
  · exact False.elim (hH ⟨W,hentry⟩)
  · exact hcarrier

/-- The axes with an order-weighted entry, as a selection on each transitive action. -/
def selection (i : BinaryDegree16NormalizerSaturatedDirect.Action) :
    OrderPartialSelection (h := 8) (BinaryDegree16NormalizerSaturatedDirect.action i) where
  Active := HasOrderEntryAxis (BinaryDegree16NormalizerSaturatedDirect.action i)
  active_natural := by
    intro c N hN
    exact hasOrderEntryAxis_map
      ((BinaryDegree16NormalizerSaturatedDirect.action i).normalizerMonoidHom c) hN
  entry := by
    intro A hA
    exact Classical.choice (nonemptyOrderEntry_of_hasOrderEntryAxis A hA)

def localPredicate {b : ℕ} (i : BinaryDegree16NormalizerSaturatedDirect.Action)
    (K : Subgroup (BinaryDegree16NormalizerSaturatedDirect.action i ×
      Equiv.Perm (Fin b))) : Prop :=
  (selection i).toPartial.predicate K

theorem localPredicate_natural {b : ℕ} (i : BinaryDegree16NormalizerSaturatedDirect.Action) :
    FusionOrbitNatural (BinaryDegree16NormalizerSaturatedDirect.action i)
      (localPredicate (b := b) i) :=
  (selection i).toPartial.predicate_natural

theorem directFamily_cover {n : ℕ} (hn : 16 ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hH : H ∈ directFamily n) :
    ∃ i : BinaryDegree16NormalizerSaturatedDirect.Action,
      H ∈ FusionCanonicalFamily (h := 8) (BinaryDegree16NormalizerSaturatedDirect.action i)
        hn (localPredicate i) := by
  obtain ⟨W,hentry⟩ := hH
  let i : BinaryDegree16NormalizerSaturatedDirect.Action :=
    ⟨W.action,W.action_binary,inferInstance⟩
  refine ⟨i,?_⟩
  apply fusionCanonicalFamily_of_chart (h := 8)
    (BinaryDegree16NormalizerSaturatedDirect.action i) hn H W.chart
    W.pulled_preserves W.first_projection (localPredicate i)
  change HasOrderEntryAxis W.action W.axis
  exact ⟨W.axis_normal,hentry⟩

/-- The weighted form of `BinaryDegree16NormalizerSaturatedDirect.directRow`. -/
def directRow (s n m : ℕ) : ℝ :=
  weightedPhysicalDirectRow (fun _ : BinaryDegree16NormalizerSaturatedDirect.Action => 8)
    BinaryDegree16NormalizerSaturatedDirect.action s
    (fun i A => (selection i).toPartial.prefixDegree A)
    (fun i A => (selection i).toPartial.liftConstant A)
    (fun i A => (selection i).toPartial.gapParameter A) n m

theorem directRow_nonneg (s n m : ℕ) : 0 ≤ directRow s n m :=
  weightedPhysicalDirectRow_nonneg (fun _ : BinaryDegree16NormalizerSaturatedDirect.Action => 8)
    BinaryDegree16NormalizerSaturatedDirect.action s _ _ _
    (fun i A => (selection i).toPartial.liftConstant_nonneg A) n m

theorem directRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : directRow s n m = 0 :=
  weightedPhysicalDirectRow_forward (fun _ : BinaryDegree16NormalizerSaturatedDirect.Action => 8)
    BinaryDegree16NormalizerSaturatedDirect.action s _ _ _
    (fun i A => (selection i).toPartial.prefix_lt (by decide) A) hnm

/-- The weighted form of `BinaryDegree16NormalizerSaturatedDirect.direct_recurrence`. -/
theorem direct_orderRecurrence (s n : ℕ) (hn : 16 ≤ n) :
    familyOrderSum s (directFamily n) / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, directRow s n m * orderMomentRatio s m :=
  fusionPhysicalUnion_direct_orderRecurrence
    (fun _ : BinaryDegree16NormalizerSaturatedDirect.Action => 8)
    BinaryDegree16NormalizerSaturatedDirect.action s n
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
    (fun i A => (selection i).firstOrderMoment_le A s (n - 2 * 8))

theorem directRow_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, directRow s n m) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  weightedPhysicalDirectRow_decay (fun _ : BinaryDegree16NormalizerSaturatedDirect.Action => 8)
    BinaryDegree16NormalizerSaturatedDirect.action s
    (fun i A => (selection i).toPartial.prefixDegree A)
    (fun i A => (selection i).toPartial.markerHalf A)
    (fun i A => (selection i).toPartial.liftConstant A)
    (fun i A => (selection i).toPartial.gapParameter A)
    (fun i A => (selection i).toPartial.prefix_lt (by decide) A)
    (fun i A => (selection i).toPartial.prefix_eq_two_mul A)
    (fun i A => (selection i).toPartial.liftConstant_nonneg A)
    (fun i A => (selection i).toPartial.gapParameter_pos A)

end SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegree16OrderDirect

end
