module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassInvariantSums
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalNoncanonicalClasses
public import SymmetricSubgroupAsymptotics.OrderMoments.CriticalModelOrderSum
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedSums

@[expose] public section

/-!
# Orbit sums of the profile symmetries weighted by the order

Let a finite group `A` act on a finite set, and let `φ ≥ 0` be invariant. By the weighted
Burnside lemma, `|A|` times the sum of `φ` over the orbits is the sum over `a ∈ A` of the sum of
`φ` over the points fixed by `a`. So for a subset `T` of `A` it is at most `|T| ∑ φ` plus bounds
`F a` for the fixed sums of the `a ∉ T` (`sum_orbits_mul_card_le_fixed`), and at least `|T|`
times the sum of `φ` over the points fixed by all of `T` (`card_mul_sum_le_sum_orbits_mul`).

A model subgroup `K` of a profile has order at most `|ker| 2^{dim V}`, where `V` is its binary
image (`card_le_profileKer_mul`). For a critical profile the kernel has order `2^t`, where
`t = d8 + e8` (`criticalProfileQuotient_ker_card`). A symmetry `w` that fixes a model subgroup
fixes its image. So the canonical subgroups fixed by `w`, weighted by `|K|^s`, are at most
`∑ 2^{s (t + dim V)}` over the subspaces `V` invariant under the linear map of `w`
(`sum_fixed_canonical_orderWeight_le`), and the noncanonical ones at most the same sum with the
factor `criticalImageLifts p V` (`sum_fixed_noncanonical_orderWeight_le`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance weightedProfileOrbitsPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open MulAction Module

/-- A sum over a filter is the sum over the subtype. -/
theorem sum_filter_eq_finsum_subtype {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ x ∈ Finset.univ.filter p, f x = ∑ᶠ x : {x // p x}, f x.1 := by
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_subtype _ (fun x ↦ by simp) f

section Generic

variable {A X : Type*} [Group A] [MulAction A X]

/-- The orbit sum of `φ` times `|A|` is at most `|T| ∑ φ` plus, for each `a ∉ T`, a bound
`F a` for the sum of `φ` over the points fixed by `a`. -/
theorem sum_orbits_mul_card_le_fixed [Fintype A] [Fintype X] [DecidableEq A]
    (φ : X → ℝ) (hφ : ∀ (a : A) (x : X), φ (a • x) = φ x) (hφ0 : ∀ x, 0 ≤ φ x)
    (T : Finset A) (F : A → ℝ)
    (hF : ∀ a, a ∉ T → ∑ᶠ x : {x : X // a • x = x}, φ x.1 ≤ F a) :
    (∑ᶠ q : orbitRel.Quotient A X, φ q.out) * Nat.card A ≤
      (T.card : ℝ) * ∑ x, φ x + ∑ a ∈ Tᶜ, F a := by
  classical
  rw [sum_orbits_mul_card_eq_sum_stabilizer_mul φ hφ]
  have hst : ∀ x : X, (Nat.card (stabilizer A x) : ℝ) * φ x =
      ∑ a : A, if a • x = x then φ x else 0 := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have h : Nat.card (stabilizer A x) = (Finset.univ.filter fun a : A ↦ a • x = x).card := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ mem_stabilizer_iff)
    exact_mod_cast h
  rw [Finset.sum_congr rfl fun x _ ↦ hst x, Finset.sum_comm, ← Finset.sum_add_sum_compl T]
  apply add_le_add
  · calc
      ∑ a ∈ T, ∑ x, (if a • x = x then φ x else 0) ≤ ∑ _a ∈ T, ∑ x, φ x :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun x _ ↦ by
          split_ifs
          exacts [le_rfl, hφ0 x]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · exact Finset.sum_le_sum fun a ha ↦ by
      rw [← Finset.sum_filter, sum_filter_eq_finsum_subtype]
      exact hF a (Finset.mem_compl.mp ha)

/-- If every element of `T` fixes every point with `P`, the orbit sum of `φ` times `|A|` is at
least `|T|` times the sum of `φ` over these points. -/
theorem card_mul_sum_le_sum_orbits_mul [Fintype A] [Fintype X]
    (φ : X → ℝ) (hφ : ∀ (a : A) (x : X), φ (a • x) = φ x) (hφ0 : ∀ x, 0 ≤ φ x)
    (P : X → Prop) [DecidablePred P] (T : Finset A) (hT : ∀ x, P x → ∀ a ∈ T, a • x = x) :
    (T.card : ℝ) * ∑ x ∈ Finset.univ.filter P, φ x ≤
      (∑ᶠ q : orbitRel.Quotient A X, φ q.out) * Nat.card A := by
  rw [sum_orbits_mul_card_eq_sum_stabilizer_mul φ hφ, Finset.mul_sum]
  have hstab : ∀ x, P x → (T.card : ℝ) ≤ Nat.card (stabilizer A x) := by
    intro x hx
    have h : T.card ≤ Nat.card (stabilizer A x) := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_le_card_of_injective (fun a ↦ ⟨a.1, hT x hx a.1 a.2⟩)
        fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    exact_mod_cast h
  calc
    ∑ x ∈ Finset.univ.filter P, (T.card : ℝ) * φ x ≤
        ∑ x ∈ Finset.univ.filter P, (Nat.card (stabilizer A x) : ℝ) * φ x :=
      Finset.sum_le_sum fun x hx ↦
        mul_le_mul_of_nonneg_right (hstab x (Finset.mem_filter.mp hx).2) (hφ0 x)
    _ ≤ ∑ x, (Nat.card (stabilizer A x) : ℝ) * φ x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hφ0 x)

end Generic

/-! ### Orders of model subgroups -/

section Orders

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  (Q : LocalBinaryQuotients U)

/-- A binary space has `2^{dim}` elements. -/
theorem natCard_binarySpace {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E] :
    Nat.card E = 2 ^ finrank (ZMod 2) E := by
  letI : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- A model subgroup has order at most `|ker|` times `2^{dim V}`, where `V` is its binary image. -/
theorem card_le_profileKer_mul [Finite ι] [∀ i, Finite (Ω i)]
    (K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)))
    (hK : K ≤ (orbitProfileProductAction m U).range) :
    Nat.card K ≤ Nat.card (profileQuotient (m := m) Q).ker *
      2 ^ finrank (ZMod 2) (profileImage Q (K.comap (orbitProfileProductAction m U))) := by
  set θ := orbitProfileProductAction m U
  set H := K.comap θ
  have h1 : Nat.card K = Nat.card H := by
    conv_lhs => rw [← Subgroup.map_comap_eq_self hK]
    exact Subgroup.card_map_of_injective (orbitProfileProductAction_injective m U)
  have h2 := OrderMoments.card_le_ker_mul_map (profileQuotient_surjective (m := m) Q) H
  have h3 : Nat.card (H.map (profileQuotient Q)) = 2 ^ finrank (ZMod 2) (profileImage Q H) := by
    have e : Nat.card (H.map (profileQuotient Q)) = Nat.card (profileImage Q H) :=
      Nat.card_congr (Multiplicative.toAdd.subtypeEquiv fun y ↦ by
        rw [Subgroup.mem_map, mem_profileImage]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, rfl⟩
        · rintro ⟨z, hz, he⟩
          exact ⟨z, hz, Multiplicative.toAdd.injective he⟩)
    rw [e, natCard_binarySpace]
  rw [h1]
  rw [h3] at h2
  exact h2

end Orders

/-! ### Critical profiles -/

section Critical

/-- The binary quotient of the product of a critical profile has a kernel of order `2^t`. -/
theorem criticalProfileQuotient_ker_card (p : CriticalProfile) :
    Nat.card (profileQuotient (m := p.multiplicity) criticalBinaryQuotients).ker =
      2 ^ p.kernelRank := by
  have h := Subgroup.card_ker_mul_card_of_surjective
    (profileQuotient_surjective (m := p.multiplicity) criticalBinaryQuotients)
  have hG : Nat.card (OrbitProfileProductGroup p.multiplicity criticalActionSubgroup) =
      2 ^ (p.rank + p.kernelRank) := by
    rw [← criticalOccurrenceProduct_card p]
    exact Nat.card_congr (criticalProfileOccurrenceEquiv p).toEquiv
  have hQ : Nat.card (Multiplicative (ProfileSpace p.multiplicity criticalBinaryQuotients)) =
      2 ^ p.rank := by
    rw [Nat.card_congr Multiplicative.toAdd, natCard_binarySpace, criticalProfileSpace_finrank]
  rw [hG, hQ, pow_add, mul_comm (2 ^ p.rank)] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

/-- A model subgroup of a critical profile has order at most `2^{t + dim V}`, where `V` is its
binary image. -/
theorem criticalModel_card_le_image (p : CriticalProfile)
    (K : Subgroup (Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)))
    (hK : K ≤ (orbitProfileProductAction p.multiplicity criticalActionSubgroup).range) :
    Nat.card K ≤ 2 ^ (p.kernelRank + finrank (ZMod 2) (profileImage criticalBinaryQuotients
      (K.comap (orbitProfileProductAction p.multiplicity criticalActionSubgroup)))) := by
  have h := card_le_profileKer_mul criticalBinaryQuotients K hK
  rw [criticalProfileQuotient_ker_card, ← pow_add] at h
  exact h

/-- The weight `|K|^s` is at most `2^{s (t + dim V)}`. -/
theorem criticalModel_orderWeight_le (p : CriticalProfile) (s : ℕ)
    (K : Subgroup (Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)))
    (hK : K ≤ (orbitProfileProductAction p.multiplicity criticalActionSubgroup).range) :
    (Nat.card K : ℝ) ^ s ≤ (2 : ℝ) ^ (s * (p.kernelRank + finrank (ZMod 2)
      (profileImage criticalBinaryQuotients
        (K.comap (orbitProfileProductAction p.multiplicity criticalActionSubgroup))))) := by
  have h := criticalModel_card_le_image p K hK
  have h' : (Nat.card K : ℝ) ≤ (2 : ℝ) ^ (p.kernelRank + finrank (ZMod 2)
      (profileImage criticalBinaryQuotients
        (K.comap (orbitProfileProductAction p.multiplicity criticalActionSubgroup)))) := by
    exact_mod_cast h
  calc
    _ ≤ ((2 : ℝ) ^ (p.kernelRank + finrank (ZMod 2) (profileImage criticalBinaryQuotients
          (K.comap (orbitProfileProductAction p.multiplicity criticalActionSubgroup))))) ^ s :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h' s
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

/-- The canonical subgroups fixed by a symmetry `w`, weighted by `|K|^s`, are at most
`∑ 2^{s (t + dim V)}` over the subspaces invariant under the linear map of `w`. -/
theorem sum_fixed_canonical_orderWeight_le (p : CriticalProfile) (s : ℕ)
    (w : orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) :
    letI := profileCanonicalAction (m := p.multiplicity) criticalBinaryQuotients
    ∑ᶠ K : {K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients //
        w • K = K}, (Nat.card K.1.1 : ℝ) ^ s ≤
      ∑ᶠ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
        (2 : ℝ) ^ (s * (p.kernelRank + finrank (ZMod 2) V.1)) := by
  letI := profileCanonicalAction (m := p.multiplicity) criticalBinaryQuotients
  refine OrderMoments.finsum_le_of_injective
    (f := fun K : {K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients //
        w • K = K} ↦
      (⟨profileImage criticalBinaryQuotients (K.1.1.comap
          (orbitProfileProductAction p.multiplicity criticalActionSubgroup)),
        profileImage_invariant_of_fixed criticalBinaryQuotients w
          (orbitProfileFull_le_product_range K.1.2.1) (congrArg Subtype.val K.2)⟩ :
        InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w)))
    ?_ (fun _ ↦ by positivity) ?_
  · intro K₁ K₂ h
    apply Subtype.ext
    apply Subtype.ext
    exact eq_of_profileImage_eq criticalBinaryQuotients
      (orbitProfileFull_le_product_range K₁.1.2.1) (orbitProfileFull_le_product_range K₂.1.2.1)
      K₁.1.2.2 K₂.1.2.2 (congrArg Subtype.val h)
  · intro K
    exact criticalModel_orderWeight_le p s K.1.1 (orbitProfileFull_le_product_range K.1.2.1)

/-- The noncanonical subgroups fixed by a symmetry `w`, weighted by `|K|^s`, are at most
`∑ 2^{s (t + dim V)}` times the noncanonical subgroups with image `V`, over the subspaces `V`
invariant under the linear map of `w`. -/
theorem sum_fixed_noncanonical_orderWeight_le (p : CriticalProfile) (s : ℕ)
    (w : orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) :
    letI := profileNoncanonicalAction (m := p.multiplicity) criticalBinaryQuotients
    ∑ᶠ K : {K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients //
        w • K = K}, (Nat.card K.1.1 : ℝ) ^ s ≤
      ∑ᶠ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
        (2 : ℝ) ^ (s * (p.kernelRank + finrank (ZMod 2) V.1)) *
          criticalImageLifts p Set.univ V.1 := by
  letI := profileNoncanonicalAction (m := p.multiplicity) criticalBinaryQuotients
  have hinj := OrderMoments.finsum_le_of_injective
    (f := fun K : {K : ProfileNoncanonicalSubgroups (m := p.multiplicity)
        criticalBinaryQuotients // w • K = K} ↦
      (⟨⟨profileImage criticalBinaryQuotients (K.1.1.comap
          (orbitProfileProductAction p.multiplicity criticalActionSubgroup)),
        profileImage_invariant_of_fixed criticalBinaryQuotients w
          (orbitProfileFull_le_product_range K.1.2.1) (congrArg Subtype.val K.2)⟩, ⟨K.1, rfl⟩⟩ :
        Σ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
          ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients V.1))
    (fun K₁ K₂ h ↦ Subtype.ext (congrArg (fun x : (Σ V : InvariantSubspaces
        (profileSymmetryLinear criticalBinaryQuotients w),
        ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients V.1) ↦
          x.2.1) h))
    (v := fun K ↦ (Nat.card K.1.1 : ℝ) ^ s)
    (w := fun x ↦ (2 : ℝ) ^ (s * (p.kernelRank + finrank (ZMod 2) x.1.1)))
    (fun _ ↦ by positivity)
    (fun K ↦ criticalModel_orderWeight_le p s K.1.1 (orbitProfileFull_le_product_range K.1.2.1))
  refine hinj.trans ?_
  letI : Fintype (InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w)) :=
    Fintype.ofFinite _
  letI : ∀ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
      Fintype (ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients V.1) :=
    fun _ ↦ Fintype.ofFinite _
  calc
    _ = ∑ᶠ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
        (2 : ℝ) ^ (s * (p.kernelRank + finrank (ZMod 2) V.1)) *
          Nat.card (ProfileNoncanonicalWithImage (m := p.multiplicity)
            criticalBinaryQuotients V.1) := by
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      rw [Finset.sum_congr rfl
        (g := fun _ ↦ (2 : ℝ) ^ (s * (p.kernelRank + finrank (ZMod 2) V.1))) (fun _ _ ↦ rfl),
        Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      exact Finset.sum_le_sum fun V _ ↦
        mul_le_mul_of_nonneg_left (card_noncanonicalWithImage_le p V.1) (by positivity)

end Critical

end SymmetricSubgroupAsymptotics
