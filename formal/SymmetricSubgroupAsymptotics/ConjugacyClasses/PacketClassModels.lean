module

public import SymmetricSubgroupAsymptotics.OrderMoments.PacketOrderModels
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassSourceMoments

@[expose] public section

/-!
# The repeated regular-`C₃` profiles as class sums

The class form of `PacketOrderModels`. A family closed under relabelling and reached by
relabelling a finite family of models has class sum at most the sum over the models
(`familyClassSum_le_finsum_models`). For the pure profile with `c` regular `C₃` orbits this is at
most `3^{cs}` times the number of models, with no labelling factor
(`RepeatedC3PureClass.assembled_classSum_le`).

For the profile with a merged tail of degree `m`, the models are the subgroups of `C₃^c × S_m`
with capped tail rank, and `S_m` acts on them by conjugating the tail. Conjugating the tail is a
relabelling of the image under any homomorphism (`map_coordinateAction_smul`), so the class sum
is at most the orbit sum of the capped subgroups. The tail projection is equivariant, with at most
`(c+1) 3^{c²/4 + c + dc}` capped subgroups over each tail (`capped_fibre_card_le`). So the class
sum is at most `3^{cs} (c+1) 3^{c²/4 + c + dc}` times the class moment of `S_m`
(`RepeatedC3TailClass.assembled_classSum_le`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

attribute [local instance] relabelAction coordinateAction

/-! ### Families reached by relabelling models -/

/-- A family closed under relabelling and reached by relabelling a finite family of models has
class sum at most the sum over the models of any weight dominating `|H|^s`. -/
theorem familyClassSum_le_finsum_models {X : Type*} [Finite X] (s : ℕ)
    (P : Subgroup (Equiv.Perm X) → Prop)
    (hP : ∀ (σ : Equiv.Perm X) H, P H → P (relabelSubgroup σ H))
    {Y₀ : Type*} [Finite Y₀] (f : Y₀ → Subgroup (Equiv.Perm X)) (hfP : ∀ y₀, P (f y₀))
    (hcover : ∀ H, P H → ∃ y₀ σ, relabelSubgroup σ (f y₀) = H)
    {w₀ : Y₀ → ℝ} (hw₀nonneg : ∀ y₀, 0 ≤ w₀ y₀)
    (hle : ∀ y₀, (Nat.card (f y₀) : ℝ) ^ s ≤ w₀ y₀) :
    familyClassSum s {H | P H} ≤ ∑ᶠ y₀, w₀ y₀ := by
  letI : MulAction PUnit.{1} Y₀ :=
    { smul := fun _ y ↦ y
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  calc
    familyClassSum s {H | P H} ≤ orbitSum PUnit.{1} w₀ :=
      familyClassSum_le_orbitSum s P hP f hfP hcover
        (fun _ y₀ ↦ ⟨1, by rw [relabelSubgroup_one]; rfl⟩) (fun _ _ ↦ rfl) hw₀nonneg hle
    _ ≤ ∑ᶠ y₀, w₀ y₀ := orbitSum_le_finsum hw₀nonneg

section Assembled

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ}

/-- The subgroups of `Sym(X)` that are relabellings of a model satisfying `P`. -/
def assembledSet (P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop) (X : Type*) :
    Set (Subgroup (Equiv.Perm X)) :=
  {H | ∃ e : OrbitProfilePoints Ω m ≃ X, ∃ K, P K ∧ relabelSubgroup e K = H}

theorem mem_assembledSet {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    {X : Type*} (H : AssembledOrbitProfileOn P X) : H.1 ∈ assembledSet P X :=
  H.2

theorem assembledSet_relabel {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    {X : Type*} (σ : Equiv.Perm X) {H : Subgroup (Equiv.Perm X)}
    (hH : H ∈ assembledSet P X) : relabelSubgroup σ H ∈ assembledSet P X := by
  obtain ⟨e, K, hK, rfl⟩ := hH
  exact ⟨e.trans σ, K, hK, (relabelSubgroup_trans e σ K).symm⟩

/-- Every member is a relabelling of a model in a fixed chart. -/
theorem assembledSet_cover {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    {X : Type*} (e : OrbitProfilePoints Ω m ≃ X) {H : Subgroup (Equiv.Perm X)}
    (hH : H ∈ assembledSet P X) :
    ∃ K, P K ∧ ∃ σ : Equiv.Perm X, relabelSubgroup σ (relabelSubgroup e K) = H := by
  obtain ⟨e', K, hK, rfl⟩ := hH
  refine ⟨K, hK, e.symm.trans e', ?_⟩
  have he : e.trans (e.symm.trans e') = e' := by
    ext x
    simp
  rw [relabelSubgroup_trans, he]

end Assembled

/-! ### The pure profile -/

namespace RepeatedC3PureClass

open RepeatedC3PureProfile

theorem model_card_le_pow (c : ℕ)
    (K : {K : Subgroup (Equiv.Perm (ModelPoints c)) // modelPredicate c K}) :
    Nat.card K.1 ≤ 3 ^ c := by
  obtain ⟨K, H', rfl⟩ := K
  haveI : Finite (Product c) := Finite.of_equiv _ (sourceEquiv c).symm.toEquiv
  have h1 := card_map_le_card H'
    (orbitProfileProductAction (RepeatedC3PureProfile.multiplicity c) action)
  have h2 : Nat.card H' ≤ Nat.card (Product c) := Subgroup.card_le_card_group H'
  have h3 : Nat.card (Product c) = 3 ^ c := by
    rw [Nat.card_congr (sourceEquiv c).toEquiv, TernaryGraphOrder.elementary_card]
  change Nat.card (H'.map
    (orbitProfileProductAction (RepeatedC3PureProfile.multiplicity c) action)) ≤ 3 ^ c
  omega

/-- The class sum of the assembled pure family: at most `3^{cs}` times the number of models. -/
theorem assembled_classSum_le (c s : ℕ) {X : Type} [Finite X] (e : ModelPoints c ≃ X) :
    familyClassSum s (assembledSet (modelPredicate c) X) ≤
      ((3 : ℝ) ^ c) ^ s * (((c + 1) * 3 ^ (c * c / 4 + c) : ℕ) : ℝ) := by
  let Y₀ := {K : Subgroup (Equiv.Perm (ModelPoints c)) // modelPredicate c K}
  haveI : Finite (Subgroup (Equiv.Perm (ModelPoints c))) := finite_subgroup_perm
  haveI : Finite Y₀ := Subtype.finite
  have h := familyClassSum_le_finsum_models s (fun H ↦ H ∈ assembledSet (modelPredicate c) X)
    (fun σ _ hH ↦ assembledSet_relabel σ hH)
    (fun K : Y₀ ↦ relabelSubgroup e K.1) (fun K ↦ ⟨e, K.1, K.2, rfl⟩)
    (fun H hH ↦ by
      obtain ⟨K, hK, σ, hσ⟩ := assembledSet_cover e hH
      exact ⟨⟨K, hK⟩, σ, hσ⟩)
    (w₀ := fun _ ↦ ((3 : ℝ) ^ c) ^ s) (fun _ ↦ by positivity)
    (fun K ↦ by
      rw [OrderMoments.card_relabelSubgroup]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast model_card_le_pow c K) s)
  rw [finsum_const_eq] at h
  have hcard : (Nat.card Y₀ : ℝ) ≤ (((c + 1) * 3 ^ (c * c / 4 + c) : ℕ) : ℝ) := by
    exact_mod_cast model_card_le c
  calc
    familyClassSum s (assembledSet (modelPredicate c) X) ≤ Nat.card Y₀ * ((3 : ℝ) ^ c) ^ s := h
    _ ≤ (((c + 1) * 3 ^ (c * c / 4 + c) : ℕ) : ℝ) * ((3 : ℝ) ^ c) ^ s :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end RepeatedC3PureClass

/-! ### Conjugating the tail -/

/-- Conjugating the second coordinate by `σ` is a relabelling of the image under any
homomorphism, by the image of `(1, σ)`. -/
theorem map_coordinateAction_smul {G Z X : Type*} [Group G]
    (Φ : G × Equiv.Perm Z →* Equiv.Perm X) (σ : Equiv.Perm Z)
    (K : Subgroup (G × Equiv.Perm Z)) :
    (σ • K).map Φ = relabelSubgroup (Φ (1, σ)) (K.map Φ) := by
  rw [coordinateAction_smul, Subgroup.map_map]
  change _ = (K.map Φ).map (Φ (1, σ)).permCongrHom.toMonoidHom
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  have hx : (coordinateChange G Z σ).toMonoidHom x = (1, σ) * x * (1, σ)⁻¹ := by
    rw [MulEquiv.coe_toMonoidHom, coordinateChange_apply]
    refine Prod.ext ?_ ?_ <;> simp
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hx, map_mul, map_mul, map_inv]
  ext y
  rfl

/-! ### The profile with a merged tail -/

namespace RepeatedC3TailClass

open RepeatedC3TailProfile

private instance homFinite {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) :=
  Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private instance quotientFinite (c : ℕ) (K : Subgroup (TernaryProductGraphBound.Elementary c)) :
    Finite (TernaryProductGraphBound.Elementary c ⧸ K) :=
  Finite.of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)

/-- Conjugating the tail keeps the tail rank. -/
theorem tailRankCapped_smul (c d m : ℕ) (σ : Equiv.Perm (Fin m))
    {K : Subgroup (TernaryProductGraphBound.Elementary c × Equiv.Perm (Fin m))}
    (hK : TernaryProductGraphBound.TailRankCapped c d K) :
    TernaryProductGraphBound.TailRankCapped c d (σ • K) := by
  unfold TernaryProductGraphBound.TailRankCapped at hK ⊢
  rw [TernaryProductGraphBound.tail_of_classification] at hK ⊢
  have h : (σ • K).map (MonoidHom.snd (TernaryProductGraphBound.Elementary c)
        (Equiv.Perm (Fin m))) =
      (K.map (MonoidHom.snd (TernaryProductGraphBound.Elementary c)
        (Equiv.Perm (Fin m)))).map (MulAut.conj σ).toMonoidHom := by
    rw [coordinateAction_smul, Subgroup.map_map, Subgroup.map_map]
    rfl
  rw [h]
  change ternaryCharacterRank _ ≤ d at hK ⊢
  rw [ternaryCharacterRank_map_conj]
  exact hK

/-- `S_m` acts on the capped subgroups of `C₃^c × S_m` by conjugating the tail. -/
def cappedAction (c d m : ℕ) :
    MulAction (Equiv.Perm (Fin m))
      {K : Subgroup (TernaryProductGraphBound.Elementary c × Equiv.Perm (Fin m)) //
        TernaryProductGraphBound.TailRankCapped c d K} where
  smul σ K := ⟨σ • K.1, tailRankCapped_smul c d m σ K.2⟩
  one_smul K := Subtype.ext (one_smul _ K.1)
  mul_smul σ τ K := Subtype.ext (mul_smul σ τ K.1)

/-- At most `(c+1) 3^{c²/4 + c + dc}` capped subgroups have a given tail. -/
theorem capped_fibre_card_le (c d m : ℕ) (L : Subgroup (Equiv.Perm (Fin m))) :
    Nat.card {K : {K : Subgroup (TernaryProductGraphBound.Elementary c × Equiv.Perm (Fin m)) //
        TernaryProductGraphBound.TailRankCapped c d K} //
          sourceMap (TernaryProductGraphBound.Elementary c) (Fin m) K.1 = L} ≤
      (c + 1) * 3 ^ (c * c / 4 + c + d * c) := by
  classical
  haveI : Finite (Subgroup (TernaryProductGraphBound.Elementary c)) := finite_subgroup
  rcases isEmpty_or_nonempty {K : {K : Subgroup
      (TernaryProductGraphBound.Elementary c × Equiv.Perm (Fin m)) //
        TernaryProductGraphBound.TailRankCapped c d K} //
          sourceMap (TernaryProductGraphBound.Elementary c) (Fin m) K.1 = L} with hne | hne
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  obtain ⟨K⟩ := hne
  have hL : Module.finrank (ZMod 3) (PrimeCharacters 3 L) ≤ d := by
    have h := K.1.2
    unfold TernaryProductGraphBound.TailRankCapped at h
    rw [TernaryProductGraphBound.tail_of_classification] at h
    have hK : K.1.1.map (MonoidHom.snd (TernaryProductGraphBound.Elementary c)
        (Equiv.Perm (Fin m))) = L := K.2
    rw [hK] at h
    exact h
  let F := Σ L' : Subgroup (Equiv.Perm (Fin m)),
    Σ K' : Subgroup (TernaryProductGraphBound.Elementary c),
      L' →* TernaryProductGraphBound.Elementary c ⧸ K'
  haveI : Finite (Σ K' : Subgroup (TernaryProductGraphBound.Elementary c),
      L →* TernaryProductGraphBound.Elementary c ⧸ K') := inferInstance
  haveI : Finite {z : F // z.1 = L} := Finite.of_equiv _ (Equiv.sigmaSubtype L).symm
  let g : {K : {K : Subgroup (TernaryProductGraphBound.Elementary c × Equiv.Perm (Fin m)) //
        TernaryProductGraphBound.TailRankCapped c d K} //
          sourceMap (TernaryProductGraphBound.Elementary c) (Fin m) K.1 = L} →
      {z : F // z.1 = L} := fun K ↦
    ⟨AbelianProductGraphClassification.classification K.1.1,
      (TernaryProductGraphBound.tail_of_classification c K.1.1).trans K.2⟩
  have hg : Function.Injective g := by
    intro K K' h
    apply Subtype.ext
    apply Subtype.ext
    exact AbelianProductGraphClassification.classification.injective (congrArg Subtype.val h)
  calc
    _ ≤ Nat.card {z : F // z.1 = L} := Nat.card_le_card_of_injective g hg
    _ = Nat.card (Σ K' : Subgroup (TernaryProductGraphBound.Elementary c),
        L →* TernaryProductGraphBound.Elementary c ⧸ K') :=
      Nat.card_congr (Equiv.sigmaSubtype L)
    _ ≤ _ := TernaryGraphOrder.fiber_card_le c d L hL

/-- The class sum of the assembled family with a merged tail of degree `m`. -/
theorem assembled_classSum_le (c d m s : ℕ) {X : Type} [Finite X]
    (e : ModelPoints c m ≃ X) :
    familyClassSum s (assembledSet (modelPredicate c d m) X) ≤
      ((3 : ℝ) ^ c) ^ s * (((c + 1) * 3 ^ (c * c / 4 + c + d * c) : ℕ) : ℝ) *
        classMoment s m := by
  classical
  let E := TernaryProductGraphBound.Elementary c
  let Y₀ := {K : Subgroup (E × Equiv.Perm (Fin m)) //
    TernaryProductGraphBound.TailRankCapped c d K}
  letI : MulAction (Equiv.Perm (Fin m)) Y₀ := cappedAction c d m
  haveI : Finite (Subgroup (E × Equiv.Perm (Fin m))) := finite_subgroup
  haveI : Finite Y₀ := Subtype.finite
  haveI : Finite (Subgroup (Equiv.Perm (Fin m))) := finite_subgroup
  let Ψ : E × Equiv.Perm (Fin m) →* Equiv.Perm (ModelPoints c m) :=
    (orbitProfileProductAction (RepeatedC3TailProfile.multiplicity c) (action m)).comp
      (sourceEquiv c m).symm.toMonoidHom
  let Φ : E × Equiv.Perm (Fin m) →* Equiv.Perm X := e.permCongrHom.toMonoidHom.comp Ψ
  let f : Y₀ → Subgroup (Equiv.Perm X) := fun K ↦ K.1.map Φ
  have hfΨ : ∀ K : Y₀, f K = relabelSubgroup e (K.1.map Ψ) := fun K ↦ by
    change K.1.map Φ = (K.1.map Ψ).map e.permCongrHom.toMonoidHom
    rw [Subgroup.map_map]
  have hmodel : ∀ K : Y₀, modelPredicate c d m (K.1.map Ψ) := fun K ↦ by
    refine ⟨K.1.map (sourceEquiv c m).symm.toMonoidHom, ?_, ?_⟩
    · unfold RepeatedC3TailProfile.TailRankCapped
      have h : (K.1.map (sourceEquiv c m).symm.toMonoidHom).map
          (sourceEquiv c m).toMonoidHom = K.1 := by
        ext x
        simp only [Subgroup.mem_map_equiv, MulEquiv.symm_symm, MulEquiv.apply_symm_apply]
      rw [h]
      exact K.2
    · exact Subgroup.map_map _ _ _
  -- The class sum is at most the orbit sum of the capped subgroups.
  have h1 : familyClassSum s (assembledSet (modelPredicate c d m) X) ≤
      orbitSum (Equiv.Perm (Fin m)) (fun K : Y₀ ↦ (Nat.card K.1 : ℝ) ^ s) := by
    refine familyClassSum_le_orbitSum s (fun H ↦ H ∈ assembledSet (modelPredicate c d m) X)
      (fun σ _ hH ↦ assembledSet_relabel σ hH) f
      (fun K ↦ ⟨e, K.1.map Ψ, hmodel K, (hfΨ K).symm⟩) ?_ ?_ ?_ (fun _ ↦ by positivity) ?_
    · intro H hH
      obtain ⟨K₀, hK₀, σ, hσ⟩ := assembledSet_cover e hH
      obtain ⟨H', hcap, rfl⟩ := hK₀
      refine ⟨⟨H'.map (sourceEquiv c m).toMonoidHom, hcap⟩, σ, ?_⟩
      have h : (H'.map (sourceEquiv c m).toMonoidHom).map Ψ =
          H'.map (orbitProfileProductAction (RepeatedC3TailProfile.multiplicity c) (action m)) := by
        rw [Subgroup.map_map]
        congr 1
        apply MonoidHom.ext
        intro x
        simp [Ψ]
      rw [hfΨ]
      change relabelSubgroup σ (relabelSubgroup e
        ((H'.map (sourceEquiv c m).toMonoidHom).map Ψ)) = _
      rw [h]
      exact hσ
    · intro σ K
      exact ⟨Φ (1, σ), map_coordinateAction_smul Φ σ K.1⟩
    · intro σ K
      change (Nat.card (K.1.map (coordinateChange E (Fin m) σ).toMonoidHom) : ℝ) ^ s = _
      rw [Subgroup.card_map_of_injective (coordinateChange E (Fin m) σ).injective]
    · intro K
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_map_le_card K.1 Φ) s
  -- The tail projection is equivariant with bounded fibres.
  have h2 := orbitSum_le_of_equivariant (A := Equiv.Perm (Fin m))
    (A' := Equiv.Perm (Fin m)) (Y' := Subgroup (Equiv.Perm (Fin m)))
    (MonoidHom.id _) (fun _ _ h ↦ h) (fun K : Y₀ ↦ sourceMap E (Fin m) K.1)
    (fun σ K ↦ sourceMap_smul E (Fin m) σ K.1) ((c + 1) * 3 ^ (c * c / 4 + c + d * c))
    (fun L ↦ capped_fibre_card_le c d m L)
    (w := fun K : Y₀ ↦ (Nat.card K.1 : ℝ) ^ s)
    (w' := fun L ↦ ((3 : ℝ) ^ c) ^ s * (Nat.card L : ℝ) ^ s)
    (fun _ ↦ by positivity)
    (fun K ↦ by
      have hc := card_le_card_mul_card_map_snd K.1
      rw [TernaryGraphOrder.elementary_card] at hc
      have hc' : (Nat.card K.1 : ℝ) ≤ (3 : ℝ) ^ c * Nat.card (sourceMap E (Fin m) K.1) := by
        exact_mod_cast hc
      calc
        (Nat.card K.1 : ℝ) ^ s ≤ ((3 : ℝ) ^ c * Nat.card (sourceMap E (Fin m) K.1)) ^ s :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hc' s
        _ = _ := mul_pow _ _ _)
  have h3 : orbitSum (Equiv.Perm (Fin m))
      (fun L : Subgroup (Equiv.Perm (Fin m)) ↦ ((3 : ℝ) ^ c) ^ s * (Nat.card L : ℝ) ^ s) =
      ((3 : ℝ) ^ c) ^ s * classMoment s m := by
    rw [classMoment_eq_orbitSum]
    exact orbitSum_const_mul (((3 : ℝ) ^ c) ^ s)
      (fun L : Subgroup (Equiv.Perm (Fin m)) ↦ (Nat.card L : ℝ) ^ s)
  have hA : (0 : ℝ) < Nat.card (Equiv.Perm (Fin m)) := by exact_mod_cast Nat.card_pos
  rw [h3, mul_div_assoc, div_self hA.ne', mul_one] at h2
  calc
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := by ring

end RepeatedC3TailClass

end SymmetricSubgroupAsymptotics

end
