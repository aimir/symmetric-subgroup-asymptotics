module

public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedSums
public import SymmetricSubgroupAsymptotics.Markers.RepeatedMarkerPresentationSum

@[expose] public section

/-!
# Order weights in the marker image count

A subgroup `H ≤ S₃^ι × D` with full marker coordinates has order at most `3^|ι|` times the
order of its sign image `B` (`card_le_card_map_contraction`). The image `B` is isomorphic to
the retained subgroup `Y` of its presentation. So the marker family weighted by `|H|^s` is
at most `3^{s|ι|}` times the presentation cover weighted by `|Y|^s`
(`familyOrderSum_le_factored`), the weighted form of
`RepeatedMarkerPresentationSum.familyWeight_le_factored`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.MarkerImage

open RepeatedOddMarkerKernel RepeatedOddMarkerImageSum RepeatedCharacterPresentations
open RepeatedOddMarkerPresentationBound RepeatedMarkerPresentationSum RepeatedOddMarkerModelSum
open RepeatedOddMarkerPartitionSum

variable {ι D : Type} [Fintype ι] [Group D] [Finite D]

/-- The sign contraction loses at most a factor `3` per marker. -/
theorem card_le_card_map_contraction (H : Subgroup ((ι → OddMarkerGroup) × D)) :
    Nat.card H ≤ 3 ^ Fintype.card ι * Nat.card (H.map contraction) := by
  let f : H →* ((ι → Multiplicative (ZMod 2)) × D) := contraction.comp H.subtype
  have hrange : f.range = H.map contraction := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hmul : Nat.card f.ker * Nat.card f.range = Nat.card H := by
    rw [← Subgroup.index_ker f]
    exact Subgroup.card_mul_index f.ker
  let g : f.ker → (ι → oddMarkerSign.ker) := fun x i =>
    ⟨(x.1.1).1 i, MonoidHom.mem_ker.mpr
      (congrArg (fun z : (ι → Multiplicative (ZMod 2)) × D => z.1 i)
        (MonoidHom.mem_ker.mp x.2))⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hx2 : (x.1.1).2 = 1 :=
      congrArg (fun z : (ι → Multiplicative (ZMod 2)) × D => z.2) (MonoidHom.mem_ker.mp x.2)
    have hy2 : (y.1.1).2 = 1 :=
      congrArg (fun z : (ι → Multiplicative (ZMod 2)) × D => z.2) (MonoidHom.mem_ker.mp y.2)
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact congrArg Subtype.val (congrFun hxy i)
    · rw [hx2, hy2]
  have hker : Nat.card f.ker ≤ 3 ^ Fintype.card ι := by
    calc
      Nat.card f.ker ≤ Nat.card (ι → oddMarkerSign.ker) :=
        Nat.card_le_card_of_injective g hg
      _ = 3 ^ Fintype.card ι := by
        rw [Nat.card_pi]
        simp only [oddMarker_kernel_card, Finset.prod_const, Finset.card_univ]
  rw [← hmul, hrange]
  exact Nat.mul_le_mul_right _ hker

local instance familyFinite (P : Subgroup ((ι → Sign) × D) → Prop) : Finite (Family P) :=
  Finite.of_injective (fun H : Family P => (H.1 : Set ((ι → OddMarkerGroup) × D)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance imageStateFinite' (P : Subgroup ((ι → Sign) × D) → Prop) :
    Finite (ImageState P) :=
  Finite.of_injective (fun B : ImageState P => (B.1 : Set ((ι → Sign) × D)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance imageFullFinite (B : Subgroup ((ι → Sign) × D)) : Finite (ImageFull B) :=
  Finite.of_injective (fun H : ImageFull B => (H.1 : Set ((ι → OddMarkerGroup) × D)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

/-- Each subgroup is charged to its sign image, at a factor `3^{s|ι|}`. -/
theorem familyOrderSum_le_image (P : Subgroup ((ι → Sign) × D) → Prop) (s : ℕ) :
    ∑ᶠ H : Family P, (Nat.card H.1 : ℝ) ^ s ≤
      (3 : ℝ) ^ (s * Fintype.card ι) *
        ∑ᶠ B : ImageState P, (Nat.card B.1 : ℝ) ^ s * (Nat.card (ImageFull B.1) : ℝ) := by
  have hpt : ∀ H : Family P, (Nat.card H.1 : ℝ) ^ s ≤
      (3 : ℝ) ^ (s * Fintype.card ι) * (Nat.card (H.1.map contraction) : ℝ) ^ s := by
    intro H
    have h' : (Nat.card H.1 : ℝ) ≤ (3 : ℝ) ^ Fintype.card ι * Nat.card (H.1.map contraction) := by
      exact_mod_cast card_le_card_map_contraction H.1
    calc
      (Nat.card H.1 : ℝ) ^ s ≤ ((3 : ℝ) ^ Fintype.card ι * Nat.card (H.1.map contraction)) ^ s :=
        pow_le_pow_left₀ (by positivity) h' s
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (Fintype.card ι) s]
  have hsigma : ∑ᶠ H : Family P, (Nat.card (H.1.map contraction) : ℝ) ^ s =
      ∑ᶠ z : (Σ B : ImageState P, ImageFull B.1), (Nat.card z.1.1 : ℝ) ^ s :=
    finsum_comp_equiv (sigmaEquiv P) (f := fun z => (Nat.card z.1.1 : ℝ) ^ s)
  have hfibre : ∀ B : ImageState P,
      ∑ᶠ _H : ImageFull B.1, (Nat.card B.1 : ℝ) ^ s =
        (Nat.card B.1 : ℝ) ^ s * (Nat.card (ImageFull B.1) : ℝ) := by
    intro B
    letI := Fintype.ofFinite (ImageFull B.1)
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, mul_comm]
  calc
    ∑ᶠ H : Family P, (Nat.card H.1 : ℝ) ^ s ≤
        ∑ᶠ H : Family P, (3 : ℝ) ^ (s * Fintype.card ι) *
          (Nat.card (H.1.map contraction) : ℝ) ^ s :=
      finsum_le_finsum_of_le hpt
    _ = (3 : ℝ) ^ (s * Fintype.card ι) *
        ∑ᶠ H : Family P, (Nat.card (H.1.map contraction) : ℝ) ^ s := (mul_finsum _ _).symm
    _ = _ := by
      rw [hsigma, finsum_sigma_eq]
      congr 1
      exact finsum_congr hfibre

/-- The fibre over an image is counted by the weight of its presentation. -/
theorem card_imageFull_eq (hD : IsPGroup 2 D) (P : Subgroup ((ι → Sign) × D) → Prop)
    (B : ImageState P) :
    Nat.card (ImageFull B.1) = presentationWeight (present B.1) :=
  (RepeatedOddMarkerIsotypeCount.card_imageFull_product B.1 (image_isPGroup hD B.1) B.2.1).trans
    ((RepeatedOddMarkerPartitionSum.isotype_weight_eq_partitionWeight B.1).trans
      (presentationWeight_present B.1).symm)

/-- The retained subgroup of a presentation is isomorphic to the subgroup it presents. -/
theorem card_present (B : Subgroup ((ι → Sign) × D)) :
    Nat.card (present B).2.2 = Nat.card B := by
  rw [Nat.card_congr (allocationEquiv (present B).2.1.1 (present B).2.1.2 (present B).2.2).toEquiv]
  change Nat.card (original (present B)) = _
  rw [original_present]

/-- The image states inject into any presentation cover, keeping their weights. -/
theorem imageOrderSum_le_cover (P : Subgroup ((ι → Sign) × D) → Prop)
    (A : Presentation (ι := ι) (C := Sign) (D := D) → Prop)
    (hcover : ∀ B : ImageState P, A (present B.1)) (s : ℕ) :
    ∑ᶠ B : ImageState P, (Nat.card B.1 : ℝ) ^ s * (presentationWeight (present B.1) : ℝ) ≤
      ∑ᶠ z : {z // A z}, (presentationWeight z.1 : ℝ) * (Nat.card z.1.2.2 : ℝ) ^ s := by
  haveI : Finite {z // A z} := Finite.of_injective (fun z : {z // A z} => z.1) Subtype.val_injective
  apply finsum_le_of_injective (imageCoverEmbedding P A hcover).injective
    (fun z => by positivity)
  intro B
  change (Nat.card B.1 : ℝ) ^ s * (presentationWeight (present B.1) : ℝ) ≤
    (presentationWeight (present B.1) : ℝ) * (Nat.card (present B.1).2.2 : ℝ) ^ s
  rw [card_present, mul_comm]

local instance allocationFintype' (q : ℕ) : Fintype (Allocation (ι := ι) q) :=
  Fintype.ofFinite _

local instance modelFinite' (S : ∀ q : Width (ι := ι), Subgroup ((Fin q.1 → Sign) × D) → Prop)
    (q : Width (ι := ι)) : Finite (Model S q) :=
  Finite.of_injective (fun Y : Model S q => (Y.1 : Set ((Fin q.1 → Sign) × D)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

/-- The cover splits into the allocation weights and the retained subgroups. -/
theorem coverOrderSum_eq (S : ∀ q : Width (ι := ι), Subgroup ((Fin q.1 → Sign) × D) → Prop)
    (s : ℕ) :
    ∑ᶠ z : Cover S, (presentationWeight z.1 : ℝ) * (Nat.card z.1.2.2 : ℝ) ^ s =
      ∑ q : Width (ι := ι), (allocationSum (ι := ι) q.1 : ℝ) *
        ∑ᶠ Y : Model S q, (Nat.card Y.1 : ℝ) ^ s := by
  have h := finsum_comp_equiv (splitEquiv S).symm
    (f := fun z : Cover S => (presentationWeight z.1 : ℝ) * (Nat.card z.1.2.2 : ℝ) ^ s)
  rw [← h, finsum_sigma_eq, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro q _
  letI := Fintype.ofFinite (Model S q)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  unfold allocationSum
  push_cast
  rw [Finset.sum_mul_sum]
  rfl

/-- The weighted form of `familyWeight_le_factored`: the marker family weighted by `|H|^s`
is at most `3^{s|ι|}` times the factored cover weighted by `|Y|^s`. -/
theorem familyOrderSum_le_factored (hD : IsPGroup 2 D)
    (S : ∀ q : Width (ι := ι), Subgroup ((Fin q.1 → Sign) × D) → Prop)
    (P : Subgroup ((ι → Sign) × D) → Prop)
    (hcover : ∀ B : ImageState P, S (present B.1).1 (present B.1).2.2) (s : ℕ) :
    ∑ᶠ H : Family P, (Nat.card H.1 : ℝ) ^ s ≤
      (3 : ℝ) ^ (s * Fintype.card ι) *
        ∑ q : Width (ι := ι), (allocationSum (ι := ι) q.1 : ℝ) *
          ∑ᶠ Y : Model S q, (Nat.card Y.1 : ℝ) ^ s := by
  apply (familyOrderSum_le_image P s).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hw : ∑ᶠ B : ImageState P, (Nat.card B.1 : ℝ) ^ s * (Nat.card (ImageFull B.1) : ℝ) =
      ∑ᶠ B : ImageState P, (Nat.card B.1 : ℝ) ^ s * (presentationWeight (present B.1) : ℝ) :=
    finsum_congr fun B => by rw [card_imageFull_eq hD P B]
  rw [hw]
  apply (imageOrderSum_le_cover P (fun z => S z.1 z.2.2) hcover s).trans_eq
  exact coverOrderSum_eq S s

end SymmetricSubgroupAsymptotics.OrderMoments.MarkerImage

end
