module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.MarkerClassSymmetries
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.FusionClassSums
public import SymmetricSubgroupAsymptotics.OrderMoments.MarkerPhysicalOrderSum
public import SymmetricSubgroupAsymptotics.Markers.RepeatedMarkerFixedProfileBound

@[expose] public section

/-!
# The collapse of the marker signs on full models

A full model `K` of the complete marker profile is a subgroup of the product of its local
groups. Dropping the fixed points gives a subgroup `H_K` of `S₃^g × R`, where `R` is the product
group of the rest profile (`markerProduct`, `imageModel_val`). Its sign image `B_K` in
`C₂^g × R` has a presentation: an allocation `(q, f)` of the `g` sign characters to their `q`
distinct values, and a retained subgroup `Y` of `C₂^q × R`. Keeping one marker of each class and
merging its sign into a new pair is a fixed homomorphism `collapseHom q f` from the complete
product group to the merged one, and on the models with allocation `(q, f)` it sends `K` to the
retained subgroup `Y` placed in the merged profile (`level_collapse`).

The rest symmetries act on both sides, and the collapse intertwines them (`collapseHom_conj`),
since it does not touch the rest coordinates. The allocation is invariant (`allocation_smul`).
The collapsed model is full (`collapse_full`), and `|K| ≤ 3^g |collapse K|`
(`card_le_collapse`). A collapsed model comes from at most `allocationWeight f` models
(`card_collapse_fibre_le`): they all have the same sign image `B`, and the subgroups with sign
image `B` are counted exactly by the labelled chain (`MarkerImage.card_imageFull_eq`). So the
orbit sum of `|K|^s` over the complete models is at most `3^{sg}` times the sum over `q` of
`allocationSum q` times the orbit sum over the merged models (`orbitSum_source_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

theorem orbitSum_mul_left {A Y : Type*} [Group A] [MulAction A Y] (c : ℝ)
    (w : Y → ℝ) : orbitSum A (fun y ↦ c * w y) = c * orbitSum A w := by
  unfold orbitSum
  rw [mul_div_assoc', mul_finsum]
  congr 1
  exact finsum_congr fun y ↦ by beta_reduce; ring

theorem profileProductConj_apply {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ}
    {U : ∀ i, Subgroup (Equiv.Perm (Ω i))} (c : OrbitProfileCoordinates Ω m U)
    (y : OrbitProfileProductGroup m U) (i : ι) (j : Fin (m i)) :
    profileProductConj c y i j = normalizerConj i (c.2 i ((c.1 i).symm j)) (y i ((c.1 i).symm j)) :=
  rfl

@[simp] theorem normalizerConj_one_apply {ι : Type*} {Ω : ι → Type*}
    {U : ∀ i, Subgroup (Equiv.Perm (Ω i))} (i : ι) (u : U i) :
    normalizerConj i 1 u = u := by
  apply Subtype.ext
  simp

namespace MarkerClass

open RepeatedCharacterPresentations RepeatedCharacterPartition RepeatedOddMarkerPresentationBound

variable {α : Type} [Fintype α] (Ω : α → Type) [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
  (m : α → ℕ) (U : ∀ a, Subgroup (Equiv.Perm (Ω a))) (p g f : ℕ)

/-- The full models of the complete profile. -/
abbrev SourceModels :=
  {K // OrbitProfileFull (m := RepeatedMarkerCompleteProfile.multiplicity m p g f)
    (RepeatedMarkerCompleteProfile.action Ω U) 1 K}

/-- The product group of the complete profile. -/
abbrev SourceProduct :=
  OrbitProfileProductGroup (RepeatedMarkerCompleteProfile.multiplicity m p g f)
    (RepeatedMarkerCompleteProfile.action Ω U)

/-- The product group of the rest profile. -/
abbrev RestProduct := RepeatedMarkerMergedProfile.Original Ω m U p

/-- The complete product group as the markers times the rest: the fixed points are dropped. -/
def markerProduct : SourceProduct Ω m U p g f →* (Fin g → OddMarkerGroup) × RestProduct Ω m U p where
  toFun y := (fun j ↦ (y (.inr (.inl PUnit.unit)) j).1, fun a ↦ y (.inr (.inr a)))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem markerProduct_eq :
    markerProduct Ω m U p g f =
      (RepeatedOddMarkerPhysicalProfile.productEquiv (RepeatedMarkerMergedProfile.points Ω)
          (RepeatedMarkerMergedProfile.multiplicity m p) (RepeatedMarkerMergedProfile.action Ω U)
          g).toMonoidHom.comp
        (OrbitProfileSingletonExtraction.productEquiv (RepeatedMarkerCompleteProfile.MovingPoints Ω)
          (RepeatedMarkerCompleteProfile.MovingMultiplicity m p g)
          (RepeatedMarkerCompleteProfile.MovingAction Ω U) f).toMonoidHom :=
  MonoidHom.ext fun _ ↦ rfl

theorem markerProduct_injective : Function.Injective (markerProduct Ω m U p g f) := by
  rw [markerProduct_eq, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom]
  exact (MulEquiv.injective _).comp (MulEquiv.injective _)

/-- The rest symmetries do not move the markers. -/
theorem markerProduct_conj (c : RestCoordinates Ω m U p) (y : SourceProduct Ω m U p g f) :
    markerProduct Ω m U p g f (profileProductConj (sourceExtension Ω m U p g f c) y) =
      ((markerProduct Ω m U p g f y).1, profileProductConj c (markerProduct Ω m U p g f y).2) := by
  apply Prod.ext
  · funext j
    simp [markerProduct, profileProductConj, sourceExtension, Equiv.Perm.one_symm]
  · rfl

/-- Keep one coordinate of each class. -/
def keepHom {q : ℕ} (s : Fin q → Fin g) (D : Type*) [Group D] :
    (Fin g → RepeatedMarkerMergedProfile.Sign) × D →* (Fin q → RepeatedMarkerMergedProfile.Sign) × D where
  toFun x := (fun j ↦ x.1 (s j), x.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The collapse: the sign of one marker of each class becomes a new pair, placed before the old
pairs. -/
def collapseHom (q : RepeatedMarkerPresentationSum.Width (ι := Fin g))
    (F : RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1) :
    SourceProduct Ω m U p g f →* RepeatedMarkerMergedProfile.Original Ω m U (q.1 + p) :=
  (RepeatedMarkerMergedProfile.retainedChart Ω m U q.1 p).toMonoidHom.comp
    ((keepHom g (Function.surjInv F.2) (RestProduct Ω m U p)).comp
      (RepeatedOddMarkerKernel.contraction.comp (markerProduct Ω m U p g f)))

theorem mergedExtension_perm_symm_castAdd (q : ℕ) (c : RestCoordinates Ω m U p) (i : Fin q) :
    ((mergedExtension Ω m U q p c).1 (.inl PUnit.unit)).symm (Fin.castAdd p i) = Fin.castAdd p i :=
  extendPerm_symm_castAdd q _ i

theorem mergedExtension_perm_symm_natAdd (q : ℕ) (c : RestCoordinates Ω m U p) (k : Fin p) :
    ((mergedExtension Ω m U q p c).1 (.inl PUnit.unit)).symm (Fin.natAdd q k) =
      Fin.natAdd q ((c.1 (.inl PUnit.unit)).symm k) :=
  extendPerm_symm_natAdd q _ k

theorem mergedExtension_normalizer_castAdd (q : ℕ) (c : RestCoordinates Ω m U p) (i : Fin q) :
    (mergedExtension Ω m U q p c).2 (.inl PUnit.unit) (Fin.castAdd p i) = 1 :=
  extendNormalizers_castAdd q _ i

theorem mergedExtension_normalizer_natAdd (q : ℕ) (c : RestCoordinates Ω m U p) (k : Fin p) :
    (mergedExtension Ω m U q p c).2 (.inl PUnit.unit) (Fin.natAdd q k) = c.2 (.inl PUnit.unit) k :=
  extendNormalizers_natAdd q _ k

/-- The retained chart intertwines the rest symmetries and their merged extensions. -/
theorem retainedChart_conj (q : ℕ) (c : RestCoordinates Ω m U p)
    (x : (Fin q → RepeatedMarkerMergedProfile.Sign) × RestProduct Ω m U p) :
    RepeatedMarkerMergedProfile.retainedChart Ω m U q p (x.1, profileProductConj c x.2) =
      profileProductConj (mergedExtension Ω m U q p c)
        (RepeatedMarkerMergedProfile.retainedChart Ω m U q p x) := by
  funext i
  rcases i with u | a
  · cases u
    funext j
    revert j
    refine Fin.addCases (m := q) (n := p) (fun i ↦ ?_) (fun k ↦ ?_)
    · simp only [profileProductConj_apply, mergedExtension_perm_symm_castAdd,
        mergedExtension_normalizer_castAdd, normalizerConj_one_apply,
        RepeatedMarkerMergedProfile.retainedChart_new]
    · simp only [profileProductConj_apply, mergedExtension_perm_symm_natAdd,
        mergedExtension_normalizer_natAdd, RepeatedMarkerMergedProfile.retainedChart_old]
  · rfl

theorem collapseHom_conj (q : RepeatedMarkerPresentationSum.Width (ι := Fin g))
    (F : RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1) (c : RestCoordinates Ω m U p)
    (y : SourceProduct Ω m U p g f) :
    collapseHom Ω m U p g f q F (profileProductConj (sourceExtension Ω m U p g f c) y) =
      profileProductConj (mergedExtension Ω m U q.1 p c) (collapseHom Ω m U p g f q F y) := by
  change RepeatedMarkerMergedProfile.retainedChart Ω m U q.1 p
      (keepHom g (Function.surjInv F.2) (RestProduct Ω m U p)
        (RepeatedOddMarkerKernel.contraction
          (markerProduct Ω m U p g f (profileProductConj (sourceExtension Ω m U p g f c) y)))) = _
  rw [markerProduct_conj]
  have hx : keepHom g (Function.surjInv F.2) (RestProduct Ω m U p)
      (RepeatedOddMarkerKernel.contraction ((markerProduct Ω m U p g f y).1,
        profileProductConj c (markerProduct Ω m U p g f y).2)) =
      ((keepHom g (Function.surjInv F.2) (RestProduct Ω m U p)
          (RepeatedOddMarkerKernel.contraction (markerProduct Ω m U p g f y))).1,
        profileProductConj c (keepHom g (Function.surjInv F.2) (RestProduct Ω m U p)
          (RepeatedOddMarkerKernel.contraction (markerProduct Ω m U p g f y))).2) := rfl
  rw [hx]
  exact retainedChart_conj Ω m U p q.1 c _

/-! ### The labelled chain -/

/-- The full models of the complete profile as full-marker subgroups of `S₃^g × R`. -/
def imageEquiv :
    SourceModels Ω m U p g f ≃ RepeatedOddMarkerImageSum.Family
      (RepeatedMarkerFixedProfileBound.ImagePredicate Ω m U p g) :=
  (OrbitProfileSingletonExtraction.fullModelEquiv (RepeatedMarkerCompleteProfile.MovingPoints Ω)
      (RepeatedMarkerCompleteProfile.MovingMultiplicity m p g)
      (RepeatedMarkerCompleteProfile.MovingAction Ω U) f).trans
    (RepeatedOddMarkerPhysicalProfile.modelImageEquiv (RepeatedMarkerMergedProfile.points Ω)
      (RepeatedMarkerMergedProfile.multiplicity m p) (RepeatedMarkerMergedProfile.action Ω U) g)

theorem imageEquiv_val (K : SourceModels Ω m U p g f) :
    (imageEquiv Ω m U p g f K).1 =
      (K.1.comap (orbitProfileProductAction _ _)).map (markerProduct Ω m U p g f) := by
  have h1 : (OrbitProfileSingletonExtraction.fullModelEquiv
      (RepeatedMarkerCompleteProfile.MovingPoints Ω)
      (RepeatedMarkerCompleteProfile.MovingMultiplicity m p g)
      (RepeatedMarkerCompleteProfile.MovingAction Ω U) f K).1 =
      ((K.1.comap (orbitProfileProductAction _ _)).map
        (OrbitProfileSingletonExtraction.productEquiv (RepeatedMarkerCompleteProfile.MovingPoints Ω)
          (RepeatedMarkerCompleteProfile.MovingMultiplicity m p g)
          (RepeatedMarkerCompleteProfile.MovingAction Ω U) f).toMonoidHom).map
        (orbitProfileProductAction _ _) := rfl
  have h2 : ∀ K' : {K' : Subgroup (Equiv.Perm (RepeatedOddMarkerPhysicalProfile.ModelPoints
      (RepeatedMarkerMergedProfile.points Ω) (RepeatedMarkerMergedProfile.multiplicity m p) g)) //
      OrbitProfileFull (RepeatedOddMarkerPhysicalProfile.action (RepeatedMarkerMergedProfile.points Ω)
        (RepeatedMarkerMergedProfile.action Ω U)) 1 K'},
      (RepeatedOddMarkerPhysicalProfile.modelImageEquiv (RepeatedMarkerMergedProfile.points Ω)
        (RepeatedMarkerMergedProfile.multiplicity m p) (RepeatedMarkerMergedProfile.action Ω U) g
        K').1 =
      (K'.1.comap (orbitProfileProductAction _ _)).map
        (RepeatedOddMarkerPhysicalProfile.productEquiv (RepeatedMarkerMergedProfile.points Ω)
          (RepeatedMarkerMergedProfile.multiplicity m p) (RepeatedMarkerMergedProfile.action Ω U)
          g).toMonoidHom := fun K' ↦ rfl
  change (RepeatedOddMarkerPhysicalProfile.modelImageEquiv _ _ _ g
    (OrbitProfileSingletonExtraction.fullModelEquiv _ _ _ f K)).1 = _
  rw [h2, h1, Subgroup.comap_map_eq_self_of_injective (orbitProfileProductAction_injective _ _),
    Subgroup.map_map, markerProduct_eq]

/-- The sign image of a full model, with its labelled properties. -/
def imageState (K : SourceModels Ω m U p g f) :
    RepeatedOddMarkerImageSum.ImageState (RepeatedMarkerFixedProfileBound.ImagePredicate Ω m U p g) :=
  (RepeatedOddMarkerImageSum.sigmaEquiv _ (imageEquiv Ω m U p g f K)).1

theorem imageState_val (K : SourceModels Ω m U p g f) :
    (imageState Ω m U p g f K).1 =
      (imageEquiv Ω m U p g f K).1.map RepeatedOddMarkerKernel.contraction :=
  rfl

/-- The allocation of the sign characters of a full model. -/
def allocation (K : SourceModels Ω m U p g f) :
    Σ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
      RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1 :=
  ⟨(present (imageState Ω m U p g f K).1).1, (present (imageState Ω m U p g f K).1).2.1⟩

/-- The allocation of a presentation depends only on the relation of the sign characters. -/
def allocationOf (r : Setoid (Fin g)) :
    Σ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
      RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1 :=
  ⟨⟨Fintype.card (Quotient r), Nat.lt_succ_of_le (quotient_card_le r)⟩,
    ⟨fun i ↦ Fintype.equivFin (Quotient r) (Quotient.mk r i), by
      intro q
      obtain ⟨a, rfl⟩ := (Fintype.equivFin (Quotient r)).surjective q
      refine Quotient.inductionOn a ?_
      intro i
      exact ⟨i, rfl⟩⟩⟩

theorem allocation_eq (K : SourceModels Ω m U p g f) :
    allocation Ω m U p g f K = allocationOf g (relation (imageState Ω m U p g f K).1) :=
  rfl

/-- The relation of the sign characters does not see an automorphism of the rest. -/
theorem relation_map_prodMap {C D : Type*} [Group C] [Group D] (B : Subgroup ((Fin g → C) × D))
    (β : D →* D) :
    relation (B.map ((MonoidHom.id (Fin g → C)).prodMap β)) = relation B := by
  apply Setoid.ext
  intro i j
  change RepeatedCharacterCollapse.character _ i = RepeatedCharacterCollapse.character _ j ↔
    RepeatedCharacterCollapse.character B i = RepeatedCharacterCollapse.character B j
  constructor
  · intro h
    apply MonoidHom.ext
    intro b
    exact DFunLike.congr_fun h ⟨_, Subgroup.mem_map_of_mem _ b.2⟩
  · intro h
    apply MonoidHom.ext
    rintro ⟨_, b, hb, rfl⟩
    exact DFunLike.congr_fun h ⟨b, hb⟩

theorem imageState_smul (w : RestSymmetries Ω m U p) (K : SourceModels Ω m U p g f) :
    (imageState Ω m U p g f
        (@HSMul.hSMul _ _ _ (@instHSMul _ _ (sourceAction Ω m U p g f).toSMul) w K)).1 =
      (imageState Ω m U p g f K).1.map ((MonoidHom.id (Fin g → RepeatedMarkerMergedProfile.Sign)).prodMap
        (profileProductConj ((orbitProfileSymmetriesEquiv _ _ _).symm w))) := by
  set c := (orbitProfileSymmetriesEquiv (RepeatedMarkerMergedProfile.points Ω)
    (RepeatedMarkerMergedProfile.multiplicity m p) (RepeatedMarkerMergedProfile.action Ω U)).symm w
  have hK := orbitProfileFull_le_product_range K.2
  have hsmul : (@HSMul.hSMul _ _ _ (@instHSMul _ _ (sourceAction Ω m U p g f).toSMul) w K).1 =
      relabelSubgroup (orbitProfileCoordinatePerm (sourceExtension Ω m U p g f c)) K.1 := rfl
  rw [imageState_val, imageState_val, imageEquiv_val, imageEquiv_val, hsmul,
    comap_relabel_eq_map _ hK]
  simp only [Subgroup.map_map]
  congr 1

theorem allocation_smul (w : RestSymmetries Ω m U p) (K : SourceModels Ω m U p g f) :
    allocation Ω m U p g f
        (@HSMul.hSMul _ _ _ (@instHSMul _ _ (sourceAction Ω m U p g f).toSMul) w K) =
      allocation Ω m U p g f K := by
  rw [allocation_eq, allocation_eq, imageState_smul, relation_map_prodMap]

/-! ### The collapse on one allocation -/

/-- On the models with allocation `(q, F)`, the collapse is the retained subgroup of the
presentation, placed in the merged profile. -/
theorem level_collapse (q : RepeatedMarkerPresentationSum.Width (ι := Fin g))
    (F : RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1)
    (K : SourceModels Ω m U p g f) (hK : allocation Ω m U p g f K = ⟨q, F⟩) :
    ∃ Y, present (imageState Ω m U p g f K).1 = ⟨q, F, Y⟩ ∧
      (K.1.comap (orbitProfileProductAction _ _)).map (collapseHom Ω m U p g f q F) =
        Y.map (RepeatedMarkerMergedProfile.retainedChart Ω m U q.1 p).toMonoidHom := by
  obtain ⟨⟨q', F', Y⟩, hz⟩ : ∃ z, present (imageState Ω m U p g f K).1 = z := ⟨_, rfl⟩
  have h : (⟨q', F'⟩ : Σ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
      RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1) = ⟨q, F⟩ := by
    rw [← hK]
    unfold allocation
    rw [hz]
  obtain ⟨rfl, hF⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl := eq_of_heq hF
  refine ⟨Y, hz, ?_⟩
  have hB : (imageState Ω m U p g f K).1 = Y.map (allocationExpand F'.1) := by
    have h0 := original_present (imageState Ω m U p g f K).1
    rw [hz] at h0
    exact h0.symm
  have hkeep : (keepHom g (Function.surjInv F'.2) (RestProduct Ω m U p)).comp
      (allocationExpand F'.1) = MonoidHom.id _ :=
    MonoidHom.ext fun y ↦ Prod.ext (funext fun j ↦ congrArg y.1 (Function.surjInv_eq F'.2 j)) rfl
  have hY : ∀ y, y ∈ ((Y.map (allocationExpand F'.1)).map
      (keepHom g (Function.surjInv F'.2) (RestProduct Ω m U p))) ↔ y ∈ Y := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
      obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
      have e : keepHom g (Function.surjInv F'.2) (RestProduct Ω m U p) (allocationExpand F'.1 z) =
          z := DFunLike.congr_fun hkeep z
      exact (congrArg (· ∈ Y) e).mpr hz
    · intro hy
      exact Subgroup.mem_map.mpr ⟨allocationExpand F'.1 y, Subgroup.mem_map.mpr ⟨y, hy, rfl⟩,
        DFunLike.congr_fun hkeep y⟩
  unfold collapseHom
  rw [← Subgroup.map_map, ← Subgroup.map_map, ← Subgroup.map_map, ← imageEquiv_val,
    ← imageState_val, hB]
  exact congrArg (Subgroup.map (RepeatedMarkerMergedProfile.retainedChart Ω m U q'.1 p).toMonoidHom)
    (Subgroup.ext hY)

theorem productModelMap_collapse (q : RepeatedMarkerPresentationSum.Width (ι := Fin g))
    (F : RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1)
    (K : SourceModels Ω m U p g f) (Y : Subgroup ((Fin q.1 → RepeatedMarkerMergedProfile.Sign) ×
      RestProduct Ω m U p))
    (hY : (K.1.comap (orbitProfileProductAction _ _)).map (collapseHom Ω m U p g f q F) =
        Y.map (RepeatedMarkerMergedProfile.retainedChart Ω m U q.1 p).toMonoidHom) :
    productModelMap (collapseHom Ω m U p g f q F) K.1 =
      (Y.map (RepeatedMarkerMergedProfile.retainedChart Ω m U q.1 p).toMonoidHom).map
        (orbitProfileProductAction _ _) := by
  unfold productModelMap
  rw [hY]

/-- The collapsed model is full. -/
theorem collapse_full (q : RepeatedMarkerPresentationSum.Width (ι := Fin g))
    (F : RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1)
    (K : SourceModels Ω m U p g f) (hK : allocation Ω m U p g f K = ⟨q, F⟩) :
    OrbitProfileFull (m := RepeatedMarkerMergedProfile.multiplicity m (q.1 + p))
      (RepeatedMarkerMergedProfile.action Ω U) 1 (productModelMap (collapseHom Ω m U p g f q F) K.1) := by
  obtain ⟨Y, hz, hY⟩ := level_collapse Ω m U p g f q F K hK
  have hA := RepeatedMarkerFixedProfileBound.present_allowed Ω m U p g (imageState Ω m U p g f K)
  rw [hz] at hA
  rw [productModelMap_collapse Ω m U p g f q F K Y hY]
  exact (orbitProfileProductFullEquiv _ _ ⟨_, hA.1⟩).2

/-- The order of a model is at most `3^g` times the order of its collapse. -/
theorem card_le_collapse (q : RepeatedMarkerPresentationSum.Width (ι := Fin g))
    (F : RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1)
    (K : SourceModels Ω m U p g f) (hK : allocation Ω m U p g f K = ⟨q, F⟩) :
    Nat.card K.1 ≤ 3 ^ g * Nat.card (productModelMap (collapseHom Ω m U p g f q F) K.1) := by
  obtain ⟨Y, hz, hY⟩ := level_collapse Ω m U p g f q F K hK
  have h1 : Nat.card K.1 = Nat.card (imageEquiv Ω m U p g f K).1 := by
    rw [imageEquiv_val, Subgroup.card_map_of_injective (markerProduct_injective Ω m U p g f),
      card_comap_of_le_range (orbitProfileProductAction_injective _ _)
        (orbitProfileFull_le_product_range K.2)]
  have h2 := MarkerImage.card_le_card_map_contraction (imageEquiv Ω m U p g f K).1
  rw [Fintype.card_fin, ← imageState_val] at h2
  have h3 := MarkerImage.card_present (imageState Ω m U p g f K).1
  rw [hz] at h3
  have h4 : Nat.card (productModelMap (collapseHom Ω m U p g f q F) K.1) = Nat.card Y := by
    rw [productModelMap_collapse Ω m U p g f q F K Y hY,
      Subgroup.card_map_of_injective (orbitProfileProductAction_injective _ _),
      Subgroup.card_map_of_injective (MulEquiv.injective _)]
  rw [h1, h4]
  change Nat.card Y = _ at h3
  rw [h3]
  exact h2

/-- The fibre of the collapse over a merged model, on the models with allocation `(q, F)`. -/
abbrev CollapseFibre (q : RepeatedMarkerPresentationSum.Width (ι := Fin g))
    (F : RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1)
    (K' : Subgroup (Equiv.Perm (RepeatedMarkerMergedProfile.ModelPoints Ω m (q.1 + p)))) :=
  {K : {K : SourceModels Ω m U p g f // allocation Ω m U p g f K = ⟨q, F⟩} //
    productModelMap (collapseHom Ω m U p g f q F) K.1.1 = K'}

/-- A merged model is the collapse of at most `allocationWeight F` models. -/
theorem card_collapse_fibre_le (hU : ∀ a, IsPGroup 2 (U a))
    (q : RepeatedMarkerPresentationSum.Width (ι := Fin g))
    (F : RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1)
    (K' : Subgroup (Equiv.Perm (RepeatedMarkerMergedProfile.ModelPoints Ω m (q.1 + p)))) :
    Nat.card (CollapseFibre Ω m U p g f q F K') ≤ allocationWeight F.1 := by
  rcases isEmpty_or_nonempty (CollapseFibre Ω m U p g f q F K') with hX | hne
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  obtain ⟨K₀⟩ := hne
  obtain ⟨Y₀, hz₀, hY₀⟩ := level_collapse Ω m U p g f q F K₀.1.1 K₀.1.2
  have key : ∀ K : CollapseFibre Ω m U p g f q F K',
      (imageState Ω m U p g f K.1.1).1 = (imageState Ω m U p g f K₀.1.1).1 := by
    intro K
    obtain ⟨Y, hz, hY⟩ := level_collapse Ω m U p g f q F K.1.1 K.1.2
    have hYY : Y = Y₀ := by
      have he := K.2.trans K₀.2.symm
      rw [productModelMap_collapse Ω m U p g f q F _ Y hY,
        productModelMap_collapse Ω m U p g f q F _ Y₀ hY₀] at he
      exact Subgroup.map_injective (MulEquiv.injective _)
        (Subgroup.map_injective (orbitProfileProductAction_injective _ _) he)
    rw [← original_present (imageState Ω m U p g f K.1.1).1,
      ← original_present (imageState Ω m U p g f K₀.1.1).1, hz, hz₀, hYY]
  let φ : CollapseFibre Ω m U p g f q F K' →
      RepeatedOddMarkerModelSum.ImageFull (imageState Ω m U p g f K₀.1.1).1 :=
    fun K ↦ ⟨(imageEquiv Ω m U p g f K.1.1).1, by rw [← key K]; exact ⟨rfl, (imageEquiv Ω m U p g f K.1.1).2.1⟩⟩
  have hφ : Function.Injective φ := by
    intro K L h
    apply Subtype.ext
    apply Subtype.ext
    have h' := congrArg (fun x ↦ x.1) h
    exact (imageEquiv Ω m U p g f).injective (Subtype.ext h')
  have hD : IsPGroup 2 (RestProduct Ω m U p) :=
    orbitProfileProduct_isPGroup (RepeatedMarkerMergedProfile.multiplicity m p)
      (RepeatedMarkerMergedProfile.action Ω U)
      (RepeatedMarkerFixedProfileBound.action_isPGroup Ω U hU)
  calc
    _ ≤ Nat.card (RepeatedOddMarkerModelSum.ImageFull (imageState Ω m U p g f K₀.1.1).1) :=
      Nat.card_le_card_of_injective φ hφ
    _ = presentationWeight (present (imageState Ω m U p g f K₀.1.1).1) :=
      MarkerImage.card_imageFull_eq hD _ (imageState Ω m U p g f K₀.1.1)
    _ = allocationWeight F.1 := by
      unfold presentationWeight
      rw [hz₀]

/-! ### The orbit sum over the complete models -/

/-- One allocation: the collapse is equivariant, its fibres have at most `allocationWeight F`
elements, and it loses at most a factor `3^g` in the order. -/
theorem orbitSum_level_le (hU : ∀ a, IsPGroup 2 (U a)) (s : ℕ)
    (q : RepeatedMarkerPresentationSum.Width (ι := Fin g))
    (F : RepeatedMarkerPresentationSum.Allocation (ι := Fin g) q.1) :
    @orbitSum (RestSymmetries Ω m U p) {K : SourceModels Ω m U p g f //
        allocation Ω m U p g f K = ⟨q, F⟩} _
      (@levelAction _ _ _ _ (sourceAction Ω m U p g f) (allocation Ω m U p g f)
        (allocation_smul Ω m U p g f) ⟨q, F⟩)
      (fun K ↦ (Nat.card K.1.1 : ℝ) ^ s) ≤
    (allocationWeight F.1 : ℝ) * (((3 : ℝ) ^ g) ^ s *
      ((2 : ℝ) ^ q.1 * ((q.1 + p).factorial : ℝ) / p.factorial *
        @orbitSum (RestSymmetries Ω m U (q.1 + p)) _ _
          (orbitProfileSymmetriesAction (orbitProfileFull_family_natural _ _))
          (fun K : MergedModels Ω m U q.1 p ↦ (Nat.card K.1 : ℝ) ^ s))) := by
  letI := sourceAction Ω m U p g f
  letI := levelAction (allocation Ω m U p g f) (allocation_smul Ω m U p g f) ⟨q, F⟩
  letI := mergedAction Ω m U q.1 p
  haveI := finite_subgroup_perm (X := OrbitProfilePoints (RepeatedMarkerCompleteProfile.points Ω)
    (RepeatedMarkerCompleteProfile.multiplicity m p g f))
  haveI := finite_subgroup_perm (X := OrbitProfilePoints (RepeatedMarkerMergedProfile.points Ω)
    (RepeatedMarkerMergedProfile.multiplicity m (q.1 + p)))
  let φ : {K : SourceModels Ω m U p g f // allocation Ω m U p g f K = ⟨q, F⟩} →
      MergedModels Ω m U q.1 p :=
    fun K ↦ ⟨productModelMap (collapseHom Ω m U p g f q F) K.1.1,
      collapse_full Ω m U p g f q F K.1 K.2⟩
  have hφ : ∀ (a : RestSymmetries Ω m U p) K,
      φ (a • K) = MonoidHom.id (RestSymmetries Ω m U p) a • φ K := by
    intro a K
    apply Subtype.ext
    exact productModelMap_relabel _ _ _
      (collapseHom_conj Ω m U p g f q F ((orbitProfileSymmetriesEquiv _ _ _).symm a))
      (orbitProfileFull_le_product_range K.1.2)
  have hfib : ∀ K' : MergedModels Ω m U q.1 p,
      Nat.card {K // φ K = K'} ≤ allocationWeight F.1 := by
    intro K'
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun K ↦ Subtype.ext_iff) :
      {K // φ K = K'} ≃ CollapseFibre Ω m U p g f q F K'.1)]
    exact card_collapse_fibre_le Ω m U p g f hU q F K'.1
  have hle : ∀ K, (Nat.card K.1.1 : ℝ) ^ s ≤ ((3 : ℝ) ^ g) ^ s * (Nat.card (φ K).1 : ℝ) ^ s := by
    intro K
    rw [← mul_pow]
    have h := card_le_collapse Ω m U p g f q F K.1 K.2
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) s
  have h := orbitSum_le_of_equivariant (MonoidHom.id (RestSymmetries Ω m U p))
    Function.injective_id φ hφ (allocationWeight F.1) hfib
    (w := fun K ↦ (Nat.card K.1.1 : ℝ) ^ s)
    (w' := fun K' ↦ ((3 : ℝ) ^ g) ^ s * (Nat.card K'.1 : ℝ) ^ s) (fun K' ↦ by positivity) hle
  have hA : (Nat.card (RestSymmetries Ω m U p) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (RestSymmetries Ω m U p) := Nat.card_pos
    positivity
  rw [mul_div_cancel_right₀ _ hA, orbitSum_mul_left] at h
  have hm := orbitSum_merged_le Ω m U q.1 p (w := fun K ↦ (Nat.card K.1 : ℝ) ^ s)
    (fun K ↦ by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity))
    (by positivity))

/-- The orbit sum of `|K|^s` over the full models of the complete profile is at most `3^{sg}`
times the sum over `q` of `allocationSum q` times `2^q (q+p)!/p!` times the orbit sum over the
merged models with `q` new pairs. -/
theorem orbitSum_source_le (hU : ∀ a, IsPGroup 2 (U a)) (s : ℕ) :
    @orbitSum (RestSymmetries Ω m U p) _ _ (sourceAction Ω m U p g f)
        (fun K : SourceModels Ω m U p g f ↦ (Nat.card K.1 : ℝ) ^ s) ≤
      ((3 : ℝ) ^ g) ^ s * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
        (RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q.1 : ℝ) *
          ((2 : ℝ) ^ q.1 * ((q.1 + p).factorial : ℝ) / p.factorial *
            @orbitSum (RestSymmetries Ω m U (q.1 + p)) _ _
              (orbitProfileSymmetriesAction (orbitProfileFull_family_natural _ _))
              (fun K : MergedModels Ω m U q.1 p ↦ (Nat.card K.1 : ℝ) ^ s)) := by
  letI := sourceAction Ω m U p g f
  haveI := finite_subgroup_perm (X := OrbitProfilePoints (RepeatedMarkerCompleteProfile.points Ω)
    (RepeatedMarkerCompleteProfile.multiplicity m p g f))
  rw [orbitSum_split (allocation Ω m U p g f) (allocation_smul Ω m U p g f),
    finsum_eq_sum_of_fintype]
  refine (Finset.sum_le_sum fun c _ ↦ orbitSum_level_le Ω m U p g f hU s c.1 c.2).trans
    (le_of_eq ?_)
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [RepeatedMarkerPresentationSum.allocationSum, Rat.cast_sum, Rat.cast_natCast,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr (by congr 1 <;> exact Subsingleton.elim _ _) fun F _ ↦ by ring

end MarkerClass

end SymmetricSubgroupAsymptotics

end
