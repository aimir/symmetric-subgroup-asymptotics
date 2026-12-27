module

public import SymmetricSubgroupAsymptotics.Nonbinary.RepeatedC3TailProfile
public import SymmetricSubgroupAsymptotics.Nonbinary.RepeatedC3PureProfile
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedSums
public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderSums

@[expose] public section

/-!
# The repeated regular-`C₃` profiles weighted by order

The degree-three packet is counted by two orbit-profile families: `c` regular `C₃` orbits with
a merged tail of degree `m` (`RepeatedC3TailProfile`), and `c` regular `C₃` orbits alone
(`RepeatedC3PureProfile`). This file bounds both families with each subgroup `H` weighted by
`|H|^s`.

* `assembledOrbitProfileOn_invariantSum_le` is the orbit-profile bound for a nonnegative
  isomorphism invariant. Unlike `assembledOrbitProfileOn_invariantSum` it needs no fullness.
* A subgroup `H` of `C₃^c × B` has `|H| ≤ 3^c |J|` with `J` its image in `B`. So the product
  graphs with capped tail rank are bounded by the unweighted fiber count times `3^{cs}` times
  the order moment of `B` (`tailRankCapped_orderSum_le`).
* A pure profile subgroup has order at most `3^c`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-! ### Sums of constants and orders of images -/

theorem finsum_const_eq {A : Type*} [Finite A] (r : ℝ) :
    ∑ᶠ _a : A, r = Nat.card A * r := by
  letI := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

theorem card_map_le_card {G G' : Type*} [Group G] [Group G'] [Finite G] (H : Subgroup G)
    (φ : G →* G') : Nat.card (H.map φ) ≤ Nat.card H :=
  Nat.card_le_card_of_surjective (φ.subgroupMap H) (φ.subgroupMap_surjective H)

/-! ### The orbit-profile bound for a nonnegative invariant -/

/-- The orbit-profile bound with each subgroup weighted by a nonnegative isomorphism invariant.
Each value of the invariant is a natural subfamily, so the unweighted bound applies to it. -/
theorem assembledOrbitProfileOn_invariantSum_le {ι X : Type} [Fintype ι] {Ω : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] {m : ι → ℕ}
    {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
    {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (e : OrbitProfilePoints Ω m ≃ X) (hnatural : OrbitProfileFamilyNatural Ω m U P)
    {f : ∀ (G : Type) [Group G], ℝ} (hf : IsGroupInvariant f)
    (hf0 : ∀ (G : Type) [Group G], 0 ≤ f G) :
    ∑ᶠ H : AssembledOrbitProfileOn P X, f H.1 ≤
      ((∑ i, m i * Fintype.card (Ω i)).factorial : ℝ) * (∑ᶠ K : {K // P K}, f K.1) /
        (∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m i *
          (m i).factorial) := by
  haveI : Finite X := Finite.of_equiv _ e
  haveI : Finite (AssembledOrbitProfileOn P X) :=
    Finite.of_injective (fun H : AssembledOrbitProfileOn P X => H.1) Subtype.val_injective
  obtain ⟨S, hS1, hS2⟩ : ∃ S : Finset ℝ, (∀ H : Subgroup (Equiv.Perm X), f H ∈ S) ∧
      ∀ K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)), f K ∈ S := by
    have h1 : (Set.range (fun H : Subgroup (Equiv.Perm X) ↦ f H)).Finite :=
      Set.finite_range _
    have h2 : (Set.range (fun K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) ↦
        f K)).Finite := Set.finite_range _
    refine ⟨(h1.union h2).toFinset, fun H ↦ ?_, fun K ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact Or.inl ⟨H, rfl⟩
    · rw [Set.Finite.mem_toFinset]
      exact Or.inr ⟨K, rfl⟩
  have hfib : ∀ v, (Nat.card {H : AssembledOrbitProfileOn P X // f H.1 = v} : ℝ) ≤
      ((∑ i, m i * Fintype.card (Ω i)).factorial : ℝ) * Nat.card {K // P K ∧ f K = v} /
        (∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m i *
          (m i).factorial) := by
    intro v
    rw [Nat.card_congr (assembledInvariantFiberEquivOn P hf v)]
    exact assembledOrbitProfileOn_card_le_real_of_model_bound
      (hnatural.and_invariant hf v) e le_rfl
  have hmod : ∑ᶠ K : {K // P K}, f K.1 = ∑ v ∈ S, v * Nat.card {K // P K ∧ f K = v} := by
    rw [finsum_eq_sum_value (fun K : {K // P K} ↦ f K.1) S (fun K ↦ hS2 K.1)]
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun K ↦ f K = v))]
  rw [finsum_eq_sum_value (fun H : AssembledOrbitProfileOn P X ↦ f H.1) S (fun H ↦ hS1 H.1),
    hmod, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : 0 ≤ v
  · calc
      v * (Nat.card {H : AssembledOrbitProfileOn P X // f H.1 = v} : ℝ) ≤
          v * (((∑ i, m i * Fintype.card (Ω i)).factorial : ℝ) *
            Nat.card {K // P K ∧ f K = v} /
              (∏ i, (Nat.card (Subgroup.normalizer
                (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m i * (m i).factorial)) :=
        mul_le_mul_of_nonneg_left (hfib v) hv
      _ = _ := by ring
  · haveI : IsEmpty {H : AssembledOrbitProfileOn P X // f H.1 = v} :=
      ⟨fun H => hv (by rw [← H.2]; exact hf0 _)⟩
    haveI : IsEmpty {K // P K ∧ f K = v} :=
      ⟨fun K => hv (by rw [← K.2.2]; exact hf0 _)⟩
    simp

/-! ### Product graphs with capped tail rank -/

namespace TernaryGraphOrder

open TernaryProductGraphBound

private instance subgroupFinite {G : Type*} [Group G] [Finite G] :
    Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

private instance homFinite {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) :=
  Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private instance quotientFinite (c : ℕ) (K : Subgroup (Elementary c)) :
    Finite (Elementary c ⧸ K) :=
  Finite.of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)

theorem elementary_card (c : ℕ) : Nat.card (Elementary c) = 3 ^ c := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
  simp [Space]

/-- The number of graphs over one tail subgroup of rank at most `d`. -/
theorem fiber_card_le (c d : ℕ) {B : Type*} [Group B] [Finite B] (L : Subgroup B)
    (hL : Module.finrank (ZMod 3) (PrimeCharacters 3 L) ≤ d) :
    Nat.card (Σ K : Subgroup (Elementary c), L →* Elementary c ⧸ K) ≤
      (c + 1) * 3 ^ (c * c / 4 + c + d * c) := by
  letI := Fintype.ofFinite (Subgroup (Elementary c))
  rw [Nat.card_sigma]
  calc
    (∑ K : Subgroup (Elementary c), Nat.card (L →* Elementary c ⧸ K))
        ≤ ∑ _K : Subgroup (Elementary c), 3 ^ (d * c) :=
      Finset.sum_le_sum (fun K _ => quotient_hom_card_le c d K hL)
    _ = Nat.card (Subgroup (Elementary c)) * 3 ^ (d * c) := by
      simp [Nat.card_eq_fintype_card]
    _ = Nat.card (Submodule (ZMod 3) (Space c)) * 3 ^ (d * c) := by
      rw [Nat.card_congr (subgroupOrderIso c).toEquiv]
    _ ≤ ((c + 1) * 3 ^ (c * c / 4 + c)) * 3 ^ (d * c) :=
      Nat.mul_le_mul_right _ (submodule_card_le c)
    _ = (c + 1) * 3 ^ (c * c / 4 + c + d * c) := by
      rw [pow_add]
      ring

/-- The product graphs with capped tail rank, each weighted by `|H|^s`. -/
theorem tailRankCapped_orderSum_le (c d s : ℕ) {B : Type*} [Group B] [Finite B] :
    ∑ᶠ H : {H : Subgroup (Elementary c × B) // TailRankCapped c d H},
        (Nat.card H.1 : ℝ) ^ s ≤
      ((3 : ℝ) ^ c) ^ s * (((c + 1) * 3 ^ (c * c / 4 + c + d * c) : ℕ) : ℝ) *
        ∑ᶠ L : Subgroup B, (Nat.card L : ℝ) ^ s := by
  let GoodTail := {L : Subgroup B // Module.finrank (ZMod 3) (PrimeCharacters 3 L) ≤ d}
  let Fiber : GoodTail → Type _ := fun L =>
    Σ K : Subgroup (Elementary c), L.1 →* Elementary c ⧸ K
  let f : {H : Subgroup (Elementary c × B) // TailRankCapped c d H} → Σ L : GoodTail, Fiber L :=
    fun H =>
      let z := AbelianProductGraphClassification.classification H.1
      ⟨⟨z.1, H.2⟩, z.2⟩
  have hf : Function.Injective f := by
    intro H K h
    apply Subtype.ext
    apply (AbelianProductGraphClassification.classification
      (E := Elementary c) (B := B)).injective
    exact congrArg (fun z : Σ L : GoodTail, Fiber L => (⟨z.1.1, z.2⟩ :
      Σ L : Subgroup B, Σ K : Subgroup (Elementary c),
        L →* Elementary c ⧸ K)) h
  let N : ℕ := (c + 1) * 3 ^ (c * c / 4 + c + d * c)
  have h1 : ∑ᶠ H : {H : Subgroup (Elementary c × B) // TailRankCapped c d H},
        (Nat.card H.1 : ℝ) ^ s ≤
      ∑ᶠ z : Σ L : GoodTail, Fiber L, ((3 : ℝ) ^ c * Nat.card z.1.1) ^ s := by
    refine finsum_le_of_injective hf (fun z => ?_) (fun H => ?_)
    · positivity
    have hc := card_le_card_mul_card_map_snd H.1
    rw [elementary_card] at hc
    have hc' : (Nat.card H.1 : ℝ) ≤
        (3 : ℝ) ^ c * Nat.card (H.1.map (MonoidHom.snd (Elementary c) B)) := by
      exact_mod_cast hc
    exact pow_le_pow_left₀ (by positivity) hc' s
  have h2 : ∑ᶠ z : Σ L : GoodTail, Fiber L, ((3 : ℝ) ^ c * Nat.card z.1.1) ^ s =
      ∑ᶠ L : GoodTail, (Nat.card (Fiber L) : ℝ) * ((3 : ℝ) ^ c * Nat.card L.1) ^ s := by
    rw [finsum_sigma_eq]
    apply finsum_congr
    intro L
    exact finsum_const_eq (A := Fiber L) (((3 : ℝ) ^ c * Nat.card L.1) ^ s)
  have h3 : ∑ᶠ L : GoodTail, (Nat.card (Fiber L) : ℝ) * ((3 : ℝ) ^ c * Nat.card L.1) ^ s ≤
      ∑ᶠ L : GoodTail, ((3 : ℝ) ^ c) ^ s * (N : ℝ) * (Nat.card L.1 : ℝ) ^ s := by
    apply finsum_le_finsum_of_le
    intro L
    have hN : (Nat.card (Fiber L) : ℝ) ≤ N := by exact_mod_cast fiber_card_le c d L.1 L.2
    calc
      (Nat.card (Fiber L) : ℝ) * ((3 : ℝ) ^ c * Nat.card L.1) ^ s ≤
          (N : ℝ) * ((3 : ℝ) ^ c * Nat.card L.1) ^ s :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have h4 : ∑ᶠ L : GoodTail, ((3 : ℝ) ^ c) ^ s * (N : ℝ) * (Nat.card L.1 : ℝ) ^ s =
      ((3 : ℝ) ^ c) ^ s * (N : ℝ) * ∑ᶠ L : GoodTail, (Nat.card L.1 : ℝ) ^ s := by
    letI := Fintype.ofFinite GoodTail
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  have h5 : ∑ᶠ L : GoodTail, (Nat.card L.1 : ℝ) ^ s ≤
      ∑ᶠ L : Subgroup B, (Nat.card L : ℝ) ^ s := by
    refine finsum_le_of_injective (f := fun L : GoodTail => L.1) Subtype.val_injective
      (fun _ => ?_) (fun _ => le_rfl)
    positivity
  calc
    _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ ((3 : ℝ) ^ c) ^ s * (N : ℝ) * ∑ᶠ L : Subgroup B, (Nat.card L : ℝ) ^ s :=
      mul_le_mul_of_nonneg_left h5 (by positivity)

end TernaryGraphOrder

/-! ### The repeated profile with a merged tail -/

namespace RepeatedC3TailOrder

open RepeatedC3TailProfile

private instance subgroupFinite {G : Type*} [Group G] [Finite G] :
    Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

/-- The capped model family, each subgroup weighted by `|K|^s`. -/
theorem model_orderSum_le (c d m s : ℕ) :
    ∑ᶠ K : {K : Subgroup (Equiv.Perm (ModelPoints c m)) // modelPredicate c d m K},
        (Nat.card K.1 : ℝ) ^ s ≤
      ((3 : ℝ) ^ c) ^ s * (((c + 1) * 3 ^ (c * c / 4 + c + d * c) : ℕ) : ℝ) *
        orderMoment s m := by
  haveI : Finite (Product c m) := Finite.of_equiv _ (sourceEquiv c m).symm.toEquiv
  let Source := {H : Subgroup (Product c m) // TailRankCapped c d m H}
  let f : Source → {K : Subgroup (Equiv.Perm (ModelPoints c m)) // modelPredicate c d m K} :=
    fun H => ⟨H.1.map (orbitProfileProductAction (RepeatedC3TailProfile.multiplicity c) (action m)), H.1, H.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨K, H, hH, rfl⟩
    exact ⟨⟨H, hH⟩, rfl⟩
  let Target := {H : Subgroup
      (TernaryProductGraphBound.Elementary c × Equiv.Perm (Fin m)) //
        TernaryProductGraphBound.TailRankCapped c d H}
  let g : Source → Target := fun H => ⟨H.1.map (sourceEquiv c m).toMonoidHom, H.2⟩
  have hg : Function.Injective g := by
    intro H K h
    apply Subtype.ext
    exact Subgroup.map_injective (sourceEquiv c m).injective (congrArg Subtype.val h)
  calc
    _ ≤ ∑ᶠ H : Source, (Nat.card H.1 : ℝ) ^ s := by
      refine finsum_le_of_surjective hf (fun _ => ?_) (fun H => ?_)
      · positivity
      have h := card_map_le_card H.1 (orbitProfileProductAction (RepeatedC3TailProfile.multiplicity c) (action m))
      have h' : (Nat.card (H.1.map (orbitProfileProductAction (RepeatedC3TailProfile.multiplicity c) (action m))) :
          ℝ) ≤ Nat.card H.1 := by exact_mod_cast h
      exact pow_le_pow_left₀ (by positivity) h' s
    _ ≤ ∑ᶠ H : Target, (Nat.card H.1 : ℝ) ^ s := by
      refine finsum_le_of_injective hg (fun _ => ?_) (fun H => ?_)
      · positivity
      change (Nat.card H.1 : ℝ) ^ s ≤
        (Nat.card (H.1.map (sourceEquiv c m).toMonoidHom) : ℝ) ^ s
      rw [Subgroup.card_map_of_injective (sourceEquiv c m).injective]
    _ ≤ _ := TernaryGraphOrder.tailRankCapped_orderSum_le c d s

/-- The assembled family of the capped model, each subgroup weighted by `|H|^s`. -/
theorem assembled_orderSum_le (c d m s : ℕ) (hm : 0 < m) {X : Type}
    (e : ModelPoints c m ≃ X) :
    ∑ᶠ H : AssembledOrbitProfileOn (modelPredicate c d m) X, (Nat.card H.1 : ℝ) ^ s ≤
      ((3 * c + m).factorial : ℝ) *
          (((3 : ℝ) ^ c) ^ s * (((c + 1) * 3 ^ (c * c / 4 + c + d * c) : ℕ) : ℝ) *
            orderMoment s m) /
        (((6 : ℝ) ^ c * (c.factorial : ℝ)) * (m.factorial : ℝ)) := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have h := assembledOrbitProfileOn_invariantSum_le e (modelPredicate_natural c d m)
    (orderWeight_isGroupInvariant s) (fun G _ => by unfold orderWeight; positivity)
  have htail : Nat.card (Subgroup.normalizer
      ((⊤ : Subgroup (Equiv.Perm (Fin m))) : Set (Equiv.Perm (Fin m)))) =
        m.factorial := by
    rw [Subgroup.normalizer_eq_top]
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm]
  have hdegree :
      (∑ i, RepeatedC3TailProfile.multiplicity c i * Fintype.card (points m i)) = 3 * c + m := by
    have hcard : Fintype.card TernaryCyclic = 3 := by
      norm_num [TernaryCyclic]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    change c * Fintype.card TernaryCyclic + 1 * Fintype.card (Fin m) = _
    rw [hcard, Fintype.card_fin]
    omega
  have hternaryF : Fintype.card (Subgroup.normalizer
      (ternaryRegularAction : Set (Equiv.Perm TernaryCyclic))) = 6 := by
    simpa only [Nat.card_eq_fintype_card] using!
      ternaryRegularAction_normalizer_card
  have htailF : Fintype.card (Subgroup.normalizer
      ((⊤ : Subgroup (Equiv.Perm (Fin m))) : Set (Equiv.Perm (Fin m)))) =
        m.factorial := by
    simpa only [Nat.card_eq_fintype_card] using! htail
  have hden :
      (∏ i, (Nat.card (Subgroup.normalizer
          (action m i : Set (Equiv.Perm (points m i)))) : ℝ) ^
            RepeatedC3TailProfile.multiplicity c i * ((RepeatedC3TailProfile.multiplicity c i).factorial : ℝ)) =
        ((6 : ℝ) ^ c * (c.factorial : ℝ)) * (m.factorial : ℝ) := by
    simp only [Fintype.prod_sum_type, Fintype.prod_unique]
    simp only [RepeatedC3TailProfile.multiplicity, action, points, Nat.card_eq_fintype_card]
    change (Fintype.card (Subgroup.normalizer
        (ternaryRegularAction : Set (Equiv.Perm TernaryCyclic))) : ℝ) ^ c *
          (c.factorial : ℝ) *
        ((Fintype.card (Subgroup.normalizer
          ((⊤ : Subgroup (Equiv.Perm (Fin m))) : Set (Equiv.Perm (Fin m)))) : ℝ) ^ 1 *
            ((1 : ℕ).factorial : ℝ)) = _
    rw [hternaryF, htailF]
    norm_num
  rw [hdegree, hden] at h
  have hmodel := model_orderSum_le c d m s
  have hD : 0 < ((6 : ℝ) ^ c * (c.factorial : ℝ)) * (m.factorial : ℝ) := by positivity
  calc
    _ = ∑ᶠ H : AssembledOrbitProfileOn (modelPredicate c d m) X, orderWeight s H.1 := rfl
    _ ≤ _ := h
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmodel (by positivity)) hD.le

end RepeatedC3TailOrder

/-! ### The pure repeated profile -/

namespace RepeatedC3PureOrder

open RepeatedC3PureProfile

/-- Every subgroup of the pure profile has order at most `3^c`. -/
theorem assembled_card_le_pow (c : ℕ) {X : Type}
    (H : AssembledOrbitProfileOn (modelPredicate c) X) : Nat.card H.1 ≤ 3 ^ c := by
  obtain ⟨H, e', K, hK, hKH⟩ := H
  obtain ⟨H', hH'⟩ := hK
  haveI : Finite (Product c) := Finite.of_equiv _ (sourceEquiv c).symm.toEquiv
  change Nat.card H ≤ 3 ^ c
  rw [← hKH, card_relabelSubgroup, ← hH']
  have h1 := card_map_le_card H' (orbitProfileProductAction (RepeatedC3PureProfile.multiplicity c) action)
  have h2 : Nat.card H' ≤ Nat.card (Product c) := Subgroup.card_le_card_group H'
  have h3 : Nat.card (Product c) = 3 ^ c := by
    rw [Nat.card_congr (sourceEquiv c).toEquiv, TernaryGraphOrder.elementary_card]
  omega

/-- The assembled pure family, each subgroup weighted by `|H|^s`. -/
theorem assembled_orderSum_le (c s : ℕ) {X : Type} (e : ModelPoints c ≃ X) :
    ∑ᶠ H : AssembledOrbitProfileOn (modelPredicate c) X, (Nat.card H.1 : ℝ) ^ s ≤
      ((3 : ℝ) ^ c) ^ s * (((3 * c).factorial : ℝ) * ((c + 1 : ℕ) * 3 ^ (c * c / 4 + c))) := by
  haveI : Finite X := Finite.of_equiv _ e
  haveI : Finite (AssembledOrbitProfileOn (modelPredicate c) X) :=
    Finite.of_injective (fun H : AssembledOrbitProfileOn (modelPredicate c) X => H.1)
      Subtype.val_injective
  have hbound : ∀ H : AssembledOrbitProfileOn (modelPredicate c) X,
      (Nat.card H.1 : ℝ) ^ s ≤ ((3 : ℝ) ^ c) ^ s := by
    intro H
    have h : (Nat.card H.1 : ℝ) ≤ (3 : ℝ) ^ c := by exact_mod_cast assembled_card_le_pow c H
    exact pow_le_pow_left₀ (by positivity) h s
  calc
    _ ≤ ∑ᶠ _H : AssembledOrbitProfileOn (modelPredicate c) X, ((3 : ℝ) ^ c) ^ s :=
      finsum_le_finsum_of_le hbound
    _ = Nat.card (AssembledOrbitProfileOn (modelPredicate c) X) * ((3 : ℝ) ^ c) ^ s :=
      finsum_const_eq _
    _ ≤ (((3 * c).factorial : ℝ) * ((c + 1 : ℕ) * 3 ^ (c * c / 4 + c))) * ((3 : ℝ) ^ c) ^ s :=
      mul_le_mul_of_nonneg_right (assembled_card_le c e) (by positivity)
    _ = _ := by ring

end RepeatedC3PureOrder

end SymmetricSubgroupAsymptotics.OrderMoments

end
