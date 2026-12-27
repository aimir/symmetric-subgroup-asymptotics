module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.EvenClassInvariantTransfer
public import SymmetricSubgroupAsymptotics.GroupTheory.CriticalOrderSums

@[expose] public section

/-!
# The mean of a function of the order over the conjugacy classes, odd degree

Let `g` be a function with `|g| ≤ B` on `[1, (2R+1)!]`. Choose a conjugacy class of subgroups
of `S_{2R+1}` uniformly. If the class form of T1 holds, the mean of `g(|H|)` over the classes is
the odd class model mean up to `O(B 2^{-cR})` (`odd_classOrderMean_transfer_of_classT1`).

The classes of odd critical subgroups are, over the critical profiles `p` of rank `R`, the
classes with a fixed point, and over the profiles `p` of rank `R - 1`, the classes with an `S_3`
orbit. A class with a fixed point corresponds to a class of the profile `p` with the same order
(`singleton_orderClasses_eq`). A class with an `S_3` orbit corresponds to an orbit of the
symmetries of `p` with one more `C_2` block that keep that block in place, with three times the
order (`marker_orderClasses_eq`). On these orbits the sum of an isomorphism invariant is the class
weight of `p` times its sum over the canonical model subgroups of `p` with one more `C_2` block,
up to `B` times the errors of the class count (`markerProfileInvariantClasses_sub_le`).

In the odd class model (`oddClassOrderModelMean`), a profile of rank `R` or `R - 1` is chosen with
probability proportional to its class weight and a subspace `U` of `F_2^R` uniformly. The order is
that of the canonical model subgroup over `U`, times 3 for a profile of rank `R - 1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
open Filter

namespace SymmetricSubgroupAsymptotics

local instance oddClassOrderTransferPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open MulAction

/-! ### Functions of the order -/

/-- A function of the order, as an isomorphism invariant. -/
def orderInvariant (g : ℕ → ℝ) : ∀ (G : Type) [Group G], ℝ := fun G _ ↦ g (Nat.card G)

theorem isGroupInvariant_orderInvariant (g : ℕ → ℝ) : IsGroupInvariant (orderInvariant g) := by
  intro G H _ _ e
  exact congrArg g (Nat.card_congr e.toEquiv)

theorem orderInvariant_bound (g : ℕ → ℝ) {k j : ℕ} (B : ℝ)
    (hB : ∀ M : ℕ, 1 ≤ M → M ≤ k → |g M| ≤ B) (hjk : j ≤ k) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ j → |orderInvariant g G| ≤ B := by
  intro G _ _ hG
  show |g (Nat.card G)| ≤ B
  exact hB _ (Nat.succ_le_of_lt Nat.card_pos) (hG.trans hjk)

/-- Three times the order of a group of order at most `(2R)!` is at most `(2R + 1)!`. -/
theorem orderInvariant_three_bound (g : ℕ → ℝ) {R : ℕ} (hR : 0 < R) (B : ℝ)
    (hB : ∀ M : ℕ, 1 ≤ M → M ≤ (2 * R + 1).factorial → |g M| ≤ B) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial →
      |orderInvariant (fun n ↦ g (3 * n)) G| ≤ B := by
  intro G _ _ hG
  show |g (3 * Nat.card G)| ≤ B
  have h1 : 0 < Nat.card G := Nat.card_pos
  refine hB _ (by omega) ?_
  calc 3 * Nat.card G ≤ (2 * R + 1) * (2 * R).factorial := Nat.mul_le_mul (by omega) hG
    _ = (2 * R + 1).factorial := (Nat.factorial_succ (2 * R)).symm

/-- The model sum of one profile is at most `B G_R`. -/
theorem criticalProfileModelSum_abs_le (p : CriticalProfile) {R : ℕ} (hr : p.rank = R)
    (f : ∀ (G : Type) [Group G], ℝ) (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) :
    |criticalProfileModelSum p f| ≤ B * binaryGaussianSum R := by
  have h := finsum_abs_le_card
    (fun U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) ↦
      f (canonicalLift (criticalOccurrenceProductQuotient p) U)) B
    (fun U ↦ hB _ ((Subgroup.card_le_card_group _).trans
      (by rw [← hr]; exact criticalOccurrenceProduct_card_le p)))
  have hcard : (Nat.card (Submodule (ZMod 2) (Fin p.rank → ZMod 2)) : ℝ) =
      binaryGaussianSum R := by
    have h0 := binarySubspaceCount_eq_gaussianSum p.rank
    unfold binarySubspaceCount at h0
    rw [← hr]
    exact_mod_cast h0
  rw [hcard] at h
  exact h

/-! ### The classes with a fixed point and with an `S_3` orbit -/

section Classes

variable (p : CriticalProfile)

/-- The orbit sums of a relabelling-invariant function over the classes of the singleton model are
its orbit sums over the classes of the critical model. -/
theorem singletonClasses_sum_eq
    (φ : Subgroup (Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) → ℝ)
    (hφ : ∀ (σ : Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K,
      φ (relabelSubgroup σ K) = φ K) :
    ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
        (oddCriticalMultiplicity false p) oddCriticalActionSubgroup)
        (OddCriticalModelSubgroups false p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
          (oddCriticalMultiplicity false p) oddCriticalActionSubgroup)),
        φ (oddSingletonModelEquiv p q.out).1 =
      ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries criticalActionPoints p.multiplicity
          criticalActionSubgroup) (CriticalModelSubgroups p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural p.multiplicity
          criticalActionSubgroup)), φ q.out.1 := by
  letI := orbitProfileSymmetriesAction (orbitProfileFull_family_natural
    (oddCriticalMultiplicity false p) oddCriticalActionSubgroup)
  letI := orbitProfileSymmetriesAction (orbitProfileFull_family_natural p.multiplicity
    criticalActionSubgroup)
  have hval : ∀ K : OddCriticalModelSubgroups false p, (oddSingletonModelEquiv p K).1 =
      productModelMap (oddSingletonProductEquiv p).toMonoidHom K.1 := fun K ↦ rfl
  have key : ∀ (c : OrbitProfileCoordinates oddCriticalActionPoints
      (oddCriticalMultiplicity false p) oddCriticalActionSubgroup)
      (K : OddCriticalModelSubgroups false p),
      productModelMap (oddSingletonProductEquiv p).toMonoidHom
          (relabelSubgroup (orbitProfileCoordinatePerm c) K.1) =
        relabelSubgroup (orbitProfileCoordinatePerm (singletonRestrictCoordinates p c))
          (productModelMap (oddSingletonProductEquiv p).toMonoidHom K.1) :=
    fun c K ↦ productModelMap_relabel c _ _ (singletonProduct_conj p c)
      (orbitProfileFull_le_product_range K.2)
  refine sum_orbits_eq_of_equiv (oddSingletonModelEquiv p) ?_ ?_ (fun K ↦ φ K.1)
    (fun b K ↦ hφ (b : Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K.1)
  · intro a
    refine ⟨orbitProfileSymmetriesEquiv _ _ _ (singletonRestrictCoordinates p
      ((orbitProfileSymmetriesEquiv _ _ _).symm a)), fun K ↦ Subtype.ext ?_⟩
    rw [hval, orbitProfileSymmetriesAction_smul_val, orbitProfileSymmetriesAction_smul_val, hval,
      ← coordinatePerm_symm a, key, orbitProfileSymmetriesEquiv_coe]
  · intro b
    refine ⟨orbitProfileSymmetriesEquiv _ _ _ (singletonExtendCoordinates p
      ((orbitProfileSymmetriesEquiv _ _ _).symm b)), fun K ↦ Subtype.ext ?_⟩
    rw [hval, orbitProfileSymmetriesAction_smul_val, orbitProfileSymmetriesAction_smul_val, hval,
      orbitProfileSymmetriesEquiv_coe, key]
    exact congrArg (fun σ ↦ relabelSubgroup σ _) (coordinatePerm_symm b)

/-- The orbit sums of a relabelling-invariant function over the classes of the `S_3` model are
its orbit sums over the orbits of the symmetries of the larger model that keep the first `C_2`
block in place. -/
theorem markerClasses_sum_eq
    (φ : Subgroup (Equiv.Perm (OrbitProfilePoints criticalActionPoints p.addC2.multiplicity)) → ℝ)
    (hφ : ∀ (σ : Equiv.Perm (OrbitProfilePoints criticalActionPoints p.addC2.multiplicity)) K,
      φ (relabelSubgroup σ K) = φ K) :
    ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
        (oddCriticalMultiplicity true p) oddCriticalActionSubgroup)
        (OddCriticalModelSubgroups true p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
          (oddCriticalMultiplicity true p) oddCriticalActionSubgroup)),
        φ (oddS3ModelEquiv p q.out).1 =
      ∑ᶠ q : @orbitRel.Quotient (markerSymmetries p) (CriticalModelSubgroups p.addC2) _
        (subgroupRelabelAction (markerSymmetries p)
          (orbitProfileFull_family_natural p.addC2.multiplicity criticalActionSubgroup)),
        φ q.out.1 := by
  letI := orbitProfileSymmetriesAction (orbitProfileFull_family_natural
    (oddCriticalMultiplicity true p) oddCriticalActionSubgroup)
  letI := subgroupRelabelAction (markerSymmetries p)
    (orbitProfileFull_family_natural p.addC2.multiplicity criticalActionSubgroup)
  have key : ∀ (τ : Subgroup.normalizer (criticalActionSubgroup .c2 :
      Set (Equiv.Perm (criticalActionPoints .c2))))
      (c : OrbitProfileCoordinates oddCriticalActionPoints (oddCriticalMultiplicity true p)
        oddCriticalActionSubgroup)
      (K : OddCriticalModelSubgroups true p),
      productModelMap (markerProductMap p) (relabelSubgroup (orbitProfileCoordinatePerm c) K.1) =
        relabelSubgroup (orbitProfileCoordinatePerm (markerLiftCoordinates p τ c))
          (productModelMap (markerProductMap p) K.1) :=
    fun τ c K ↦ productModelMap_relabel c _ _ (markerProductMap_conj p τ c)
      (orbitProfileFull_le_product_range K.2)
  refine sum_orbits_eq_of_equiv (oddS3ModelEquiv p) ?_ ?_ (fun K ↦ φ K.1)
    (fun b K ↦ hφ ((b : orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
      criticalActionSubgroup) : Equiv.Perm (OrbitProfilePoints criticalActionPoints
        p.addC2.multiplicity)) K.1)
  · intro a
    refine ⟨⟨orbitProfileSymmetriesEquiv _ _ _ (markerLiftCoordinates p 1
      ((orbitProfileSymmetriesEquiv _ _ _).symm a)), ?_⟩, fun K ↦ Subtype.ext ?_⟩
    · apply mem_occurrenceStabilizer.mpr
      rw [Equiv.symm_apply_apply]
      exact Equiv.Perm.decomposeFin_symm_apply_zero _ _
    · rw [oddS3ModelEquiv_val, orbitProfileSymmetriesAction_smul_val,
        subgroupRelabelAction_smul_val, oddS3ModelEquiv_val, ← coordinatePerm_symm a, key 1]
      rfl
  · rintro ⟨b, hb⟩
    refine ⟨orbitProfileSymmetriesEquiv _ _ _ (markerDropCoordinates p
      ((orbitProfileSymmetriesEquiv _ _ _).symm b)), fun K ↦ Subtype.ext ?_⟩
    rw [oddS3ModelEquiv_val, orbitProfileSymmetriesAction_smul_val,
      subgroupRelabelAction_smul_val, oddS3ModelEquiv_val, orbitProfileSymmetriesEquiv_coe,
      key (((orbitProfileSymmetriesEquiv _ _ _).symm b).2 .c2 (0 : Fin (p.c2 + 1))),
      markerLift_drop p _ (mem_occurrenceStabilizer.mp hb), coordinatePerm_symm]

/-- The sum of an invariant over the orbits of the symmetries of `p` with one more `C_2` block
that keep that block in place, on its full model subgroups. -/
def markerProfileInvariantClasses (f : ∀ (G : Type) [Group G], ℝ) : ℝ :=
  ∑ᶠ q : @orbitRel.Quotient (markerSymmetries p) (CriticalModelSubgroups p.addC2) _
      (subgroupRelabelAction (markerSymmetries p)
        (orbitProfileFull_family_natural p.addC2.multiplicity criticalActionSubgroup)),
    f q.out.1

/-- The classes with a fixed point: the order sum over the classes of the singleton model is the
order sum over the classes of the profile. -/
theorem singleton_orderClasses_eq (g : ℕ → ℝ) :
    ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
        (oddCriticalMultiplicity false p) oddCriticalActionSubgroup)
        (OddCriticalModelSubgroups false p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
          (oddCriticalMultiplicity false p) oddCriticalActionSubgroup)),
        orderInvariant g q.out.1 =
      criticalProfileInvariantClasses p (orderInvariant g) := by
  have h := singletonClasses_sum_eq p (fun K ↦ g (Nat.card K))
    fun σ K ↦ (isGroupInvariant_orderInvariant g).relabel σ K
  refine Eq.trans (finsum_congr fun q ↦ ?_) h
  exact congrArg g (oddSingletonModelEquiv_card p q.out).symm

/-- The classes with an `S_3` orbit: the order sum over the classes of the `S_3` model is the sum
of three times the order over the orbits of the larger model. -/
theorem marker_orderClasses_eq (g : ℕ → ℝ) :
    ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
        (oddCriticalMultiplicity true p) oddCriticalActionSubgroup)
        (OddCriticalModelSubgroups true p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
          (oddCriticalMultiplicity true p) oddCriticalActionSubgroup)),
        orderInvariant g q.out.1 =
      markerProfileInvariantClasses p (orderInvariant fun n ↦ g (3 * n)) := by
  have h := markerClasses_sum_eq p (fun K ↦ g (3 * Nat.card K))
    fun σ K ↦ (isGroupInvariant_orderInvariant fun n ↦ g (3 * n)).relabel σ K
  refine Eq.trans (finsum_congr fun q ↦ ?_) h
  exact congrArg g (oddS3ModelEquiv_card p q.out)

end Classes

/-- The order sum over the classes of odd critical subgroups of `S_{2R+1}`, by profile. -/
theorem oddCriticalClasses_orderSum (R : ℕ) (hR : 0 < R) (g : ℕ → ℝ) :
    ∑ᶠ c : OddCriticalClasses R, orderInvariant g c.1.out =
      ∑ p ∈ criticalProfiles R, criticalProfileInvariantClasses p (orderInvariant g) +
        ∑ p ∈ criticalProfiles (R - 1),
          markerProfileInvariantClasses p (orderInvariant fun n ↦ g (3 * n)) := by
  have hf := isGroupInvariant_orderInvariant g
  refine (sum_assembledOrbitProfilesClasses (X := Fin (2 * R + 1))
    (P := fun t ↦ OrbitProfileFull (m := oddCriticalIndexMultiplicity R t)
      oddCriticalActionSubgroup 1)
    (oddCriticalIndexMultiplicity_injective R) (fun _ _ h ↦ h) oddCriticalAction_transitive
    oddCriticalAction_types_separated (fun c ↦ orderInvariant g c.out)).trans ?_
  have hclass : ∀ t : OddCriticalProfileIndex R,
      ∑ᶠ c : assembledOrbitProfileClasses
          (OrbitProfileFull (m := oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup 1)
          (Fin (2 * R + 1)), orderInvariant g c.1.out =
        ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
            (oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup)
          {K // OrbitProfileFull oddCriticalActionSubgroup 1 K} _
          (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
            (oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup)),
          orderInvariant g q.out.1 := by
    intro t
    have hcard : Nat.card (OrbitProfilePoints oddCriticalActionPoints
        (oddCriticalIndexMultiplicity R t)) = 2 * R + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact oddCriticalIndex_degree R t
    exact sum_assembledOrbitProfileClasses (fun _ h ↦ h) (orbitProfileFull_family_natural _ _)
      oddCriticalAction_transitive oddCriticalAction_types_separated
      (Finite.equivFinOfCardEq hcard) hf
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [← Finset.sum_coe_sort (criticalProfiles R)]
    exact Finset.sum_congr rfl fun p _ ↦
      (hclass (Sum.inl p)).trans (singleton_orderClasses_eq p.1 g)
  · rw [← Finset.sum_coe_sort (criticalProfiles (R - 1))]
    let e : {p : (criticalProfiles (R - 1)) // 0 < R} ≃ (criticalProfiles (R - 1)) :=
      { toFun := Subtype.val
        invFun := fun p ↦ ⟨p, hR⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv e _ _ fun p ↦
      (hclass (Sum.inr p)).trans (marker_orderClasses_eq p.1.1 g)

/-! ### Splitting the orbits of a subgroup -/

section Split

variable {ι : Type} {Ω : ι → Type} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  [Finite ι] [∀ i, Finite (Ω i)] {f : ∀ (G : Type) [Group G], ℝ}

/-- The orbit sum of an invariant under a subgroup of the symmetries, times its order, is the sum
weighted by the stabilizer orders. -/
theorem sum_subgroup_orbits_relabel_mul {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (W : Subgroup (orbitProfileSymmetries Ω m U)) (hnatural : OrbitProfileFamilyNatural Ω m U P)
    [Fintype {K // P K}] (hf : IsGroupInvariant f) :
    (∑ᶠ q : @orbitRel.Quotient W {K // P K} _ (subgroupRelabelAction W hnatural), f q.out.1) *
        Nat.card W =
      ∑ K : {K // P K}, (Nat.card {w : W //
        relabelSubgroup ((w : orbitProfileSymmetries Ω m U) : Equiv.Perm (OrbitProfilePoints Ω m))
          K.1 = K.1} : ℝ) * f K.1 := by
  letI := subgroupRelabelAction W hnatural
  rw [sum_orbits_mul_card_eq_sum_stabilizer_mul (A := W) (fun K : {K // P K} ↦ f K.1)
    (fun w K ↦ hf.relabel ((w : orbitProfileSymmetries Ω m U) :
      Equiv.Perm (OrbitProfilePoints Ω m)) K.1)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hst : Nat.card (stabilizer W K) = Nat.card {w : W //
      relabelSubgroup ((w : orbitProfileSymmetries Ω m U) : Equiv.Perm (OrbitProfilePoints Ω m))
        K.1 = K.1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ mem_stabilizer_iff.trans Subtype.ext_iff)
  rw [hst]

/-- The orbit sum of an invariant under a subgroup of the symmetries is the sum of its orbit sums
over two complementary natural subfamilies. -/
theorem sum_subgroup_orbits_split {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (W : Subgroup (orbitProfileSymmetries Ω m U))
    (C : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop)
    (hP : OrbitProfileFamilyNatural Ω m U P)
    (hPC : OrbitProfileFamilyNatural Ω m U fun K ↦ P K ∧ C K)
    (hPN : OrbitProfileFamilyNatural Ω m U fun K ↦ P K ∧ ¬ C K) (hf : IsGroupInvariant f) :
    ∑ᶠ q : @orbitRel.Quotient W {K // P K} _ (subgroupRelabelAction W hP), f q.out.1 =
      ∑ᶠ q : @orbitRel.Quotient W {K // P K ∧ C K} _ (subgroupRelabelAction W hPC), f q.out.1 +
        ∑ᶠ q : @orbitRel.Quotient W {K // P K ∧ ¬ C K} _ (subgroupRelabelAction W hPN),
          f q.out.1 := by
  classical
  letI : Fintype {K // P K} := Fintype.ofFinite _
  letI : Fintype {K // P K ∧ C K} := Fintype.ofFinite _
  letI : Fintype {K // P K ∧ ¬ C K} := Fintype.ofFinite _
  have hW : (0 : ℝ) < Nat.card W := by exact_mod_cast Nat.card_pos
  apply mul_right_cancel₀ hW.ne'
  rw [add_mul, sum_subgroup_orbits_relabel_mul W hP hf, sum_subgroup_orbits_relabel_mul W hPC hf,
    sum_subgroup_orbits_relabel_mul W hPN hf,
    ← Fintype.sum_subtype_add_sum_subtype (fun K : {K // P K} ↦ C K.1)
      (fun K : {K // P K} ↦ (Nat.card {w : W //
        relabelSubgroup ((w : orbitProfileSymmetries Ω m U) :
          Equiv.Perm (OrbitProfilePoints Ω m)) K.1 = K.1} : ℝ) * f K.1)]
  congr 1
  · exact Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter P C) _ _ fun K ↦ rfl
  · exact Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter P fun K ↦ ¬ C K) _ _
      fun K ↦ rfl

end Split

/-! ### One profile with an `S_3` orbit -/

section Marker

variable {f : ∀ (G : Type) [Group G], ℝ}

/-- On the canonical subgroups, the orbit sum under the symmetries that keep the first `C_2`
block in place is the class weight of `p` times the sum of `f`, up to `B` times the excess of the
orbit count. -/
theorem markerCanonicalOrbits_invariant_sub_le (p : CriticalProfile) (hf : IsGroupInvariant f)
    (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * p.addC2.rank).factorial →
      |f G| ≤ B) :
    |(∑ᶠ q : @orbitRel.Quotient (markerSymmetries p)
        (ProfileCanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients) _
        (subgroupRelabelAction (markerSymmetries p)
          (profileCanonicalFull_natural criticalBinaryQuotients)), f q.out.1) -
      (p.classWeight : ℝ) *
        ∑ᶠ K : ProfileCanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients,
          f K.1| ≤
      B * ((Nat.card (@orbitRel.Quotient (markerSymmetries p)
          (ProfileCanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients) _
          (subgroupRelabelAction (markerSymmetries p)
            (profileCanonicalFull_natural criticalBinaryQuotients))) : ℝ) -
        (p.classWeight : ℝ) * Nat.card (CriticalCanonicalModelSubgroups p.addC2)) := by
  classical
  letI := subgroupRelabelAction (markerSymmetries p)
    (profileCanonicalFull_natural (m := p.addC2.multiplicity) criticalBinaryQuotients)
  letI : Fintype (ProfileCanonicalSubgroups (m := p.addC2.multiplicity)
    criticalBinaryQuotients) := Fintype.ofFinite _
  letI : Fintype (markerSymmetries p) := Fintype.ofFinite _
  let T : Finset (markerSymmetries p) :=
    Finset.univ.filter (fun w ↦ profileSymmetryLinear criticalBinaryQuotients w.1 = LinearMap.id)
  have hfixT : ∀ K : ProfileCanonicalSubgroups (m := p.addC2.multiplicity)
      criticalBinaryQuotients, ∀ w ∈ T, w • K = K := by
    intro K w hw
    have hw' := (Finset.mem_filter.mp hw).2
    apply Subtype.ext
    change relabelSubgroup ((w : orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
      criticalActionSubgroup) : Equiv.Perm (OrbitProfilePoints criticalActionPoints
        p.addC2.multiplicity)) K.1 = K.1
    rw [← coordinatePerm_symm (w : orbitProfileSymmetries criticalActionPoints
      p.addC2.multiplicity criticalActionSubgroup)]
    exact relabel_eq_self_of_profileLinear_eq criticalBinaryQuotients _ hw' K.2.1 K.2.2
  have hTW : (T.card : ℝ) / Nat.card (markerSymmetries p) = p.classWeight := by
    have h1 : (T.card : ℝ) = Nat.card {w : orbitProfileSymmetries criticalActionPoints
        p.addC2.multiplicity criticalActionSubgroup //
          profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} := by
      exact_mod_cast (card_identity_subgroup criticalBinaryQuotients (markerSymmetries p)
        (mem_markerSymmetries_of_linear_eq p)).symm
    have h2 : Nat.card {w : orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
        criticalActionSubgroup //
          profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} =
        Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.addC2.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} :=
      Nat.card_congr ((orbitProfileSymmetriesEquiv criticalActionPoints p.addC2.multiplicity
        criticalActionSubgroup).symm.subtypeEquiv fun w ↦ Iff.rfl)
    have hwq : (Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.addC2.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ) /
        Nat.card (orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
          criticalActionSubgroup) = p.addC2.classWeight := by
      rw [← identityCoordinates_div_card p.addC2, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_natCast]
    have hk : (0 : ℝ) < (p.c2 : ℝ) + 1 := by positivity
    have hMA : (Nat.card (markerSymmetries p) : ℝ) * ((p.c2 : ℝ) + 1) =
        Nat.card (orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
          criticalActionSubgroup) := by
      exact_mod_cast markerSymmetries_card_mul p
    rw [h1, h2, ← classWeight_addC2_mul p, ← hwq, ← hMA, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hk.ne']
  have hBK : ∀ K : ProfileCanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients,
      |f K.1| ≤ B := fun K ↦ hB _ (criticalModel_card_le p.addC2 K.1)
  have h := abs_sum_orbits_sub_le (A := markerSymmetries p)
    (fun K : ProfileCanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients ↦ f K.1)
    (fun w K ↦ hf.relabel ((w : orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
      criticalActionSubgroup) : Equiv.Perm (OrbitProfilePoints criticalActionPoints
        p.addC2.multiplicity)) K.1) B hBK T hfixT
  rw [hTW] at h
  have hcard : (Fintype.card (ProfileCanonicalSubgroups (m := p.addC2.multiplicity)
      criticalBinaryQuotients) : ℝ) = Nat.card (CriticalCanonicalModelSubgroups p.addC2) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast profileCanonicalSubgroups_card_eq p.addC2
  rw [hcard] at h
  rw [finsum_eq_sum_of_fintype (fun K : ProfileCanonicalSubgroups (m := p.addC2.multiplicity)
    criticalBinaryQuotients ↦ f K.1)]
  exact h

/-- The error of a class sum split into canonical and noncanonical orbits, from the error of the
class count. -/
theorem abs_marker_split_le {Φc Φn Sc S w B Oc On can nc full G Z Y E D : ℝ}
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hG : 0 < G)
    (h1 : |Φc - w * Sc| ≤ B * (Oc - w * can)) (h2 : |Φn| ≤ B * On)
    (h3 : |Sc - S| ≤ B * (G - can)) (hM : |Oc + On - w * G| ≤ w * G * Z)
    (hfull : |full / G - 1| ≤ Y) (hsplit : full = can + nc) (hnc : nc ≤ E * G * D) :
    |Φc + Φn - w * S| ≤ B * (w * G * (Z + 2 * Y + 2 * E * D)) := by
  have hfG : G - full ≤ Y * G := by
    have h : full / G - 1 = (full - G) / G := by rw [sub_div, div_self hG.ne']
    rw [h, abs_div, abs_of_pos hG, div_le_iff₀ hG] at hfull
    linarith [(abs_le.mp hfull).1]
  have hGc : G - can ≤ Y * G + E * G * D := by
    rw [hsplit] at hfG
    linarith
  have hM' := mul_le_mul_of_nonneg_left (abs_le.mp hM).2 hB
  have a3 := mul_le_mul_of_nonneg_left hGc (mul_nonneg hw hB)
  have h3' : |w * (Sc - S)| ≤ w * B * (G - can) := by
    rw [abs_mul, abs_of_nonneg hw, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hw
  calc |Φc + Φn - w * S| = |(Φc - w * Sc) + Φn + w * (Sc - S)| := by
        congr 1
        ring
    _ ≤ |Φc - w * Sc| + |Φn| + |w * (Sc - S)| := abs_add_three _ _ _
    _ ≤ B * (Oc - w * can) + B * On + w * B * (G - can) := by linarith [h1, h2, h3']
    _ = B * (Oc + On - w * G) + 2 * (w * B * (G - can)) := by ring
    _ ≤ B * (w * G * Z) + 2 * (w * B * (Y * G + E * G * D)) := by linarith [hM', a3]
    _ = B * (w * G * (Z + 2 * Y + 2 * E * D)) := by ring

/-- The sum of `f` over the orbits of one `S_3`-orbit profile `p` is its class weight times the
model sum of `p` with one more `C_2` block, up to `B` times the errors of the class count. -/
theorem markerProfileInvariantClasses_sub_le (R : ℕ) (p : CriticalProfile)
    (hp : p.addC2.rank = R) (a C : ℝ)
    (hfull : |(Nat.card (CriticalModelSubgroups p.addC2) : ℝ) / (binaryGaussianSum R : ℝ) - 1| ≤
      C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) +
        (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8))))
    (hR : 2 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32))
    (ha : 72 * ((24 : ℝ) * R) ^ 256 ≤ (2 : ℝ) ^ a)
    (hf : IsGroupInvariant f) (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) :
    |markerProfileInvariantClasses p f -
        (p.classWeight : ℝ) * criticalProfileModelSum p.addC2 f| ≤
      B * ((p.classWeight : ℝ) * binaryGaussianSum R *
        ((4 / eulerProduct *
            (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
          C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)) +
          (C + exceptionalGaussianConstant / eulerProduct + criticalNoncanonicalConstant R a) *
            (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8))) +
          2 * (C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) +
            (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8)))) +
          2 * (exceptionalGaussianConstant / eulerProduct) *
            (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8)))) := by
  have hM := markerProfileClasses_sub_le R p hp a C hfull hR hP ha
  subst hp
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  have hw := classWeight_nonneg p
  have hG : (0 : ℝ) < binaryGaussianSum p.addC2.rank := by
    exact_mod_cast binaryGaussianSum_pos p.addC2.rank
  have hGs : (binaryGaussianSum p.addC2.rank : ℝ) = binarySubspaceCount p.addC2.rank := by
    exact_mod_cast (binarySubspaceCount_eq_gaussianSum p.addC2.rank).symm
  have hsplit := sum_subgroup_orbits_split (markerSymmetries p)
    (ProfileCanonical criticalBinaryQuotients)
    (orbitProfileFull_family_natural p.addC2.multiplicity criticalActionSubgroup)
    (profileCanonicalFull_natural criticalBinaryQuotients)
    (profileNoncanonicalFull_natural criticalBinaryQuotients) hf
  have h1 := markerCanonicalOrbits_invariant_sub_le p hf B hB
  have h2 : |∑ᶠ q : @orbitRel.Quotient (markerSymmetries p)
      (ProfileNoncanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients) _
      (subgroupRelabelAction (markerSymmetries p)
        (profileNoncanonicalFull_natural criticalBinaryQuotients)), f q.out.1| ≤
      B * Nat.card (@orbitRel.Quotient (markerSymmetries p)
        (ProfileNoncanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients) _
        (subgroupRelabelAction (markerSymmetries p)
          (profileNoncanonicalFull_natural criticalBinaryQuotients))) := by
    haveI : Finite (@orbitRel.Quotient (markerSymmetries p)
        (ProfileNoncanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients) _
        (subgroupRelabelAction (markerSymmetries p)
          (profileNoncanonicalFull_natural criticalBinaryQuotients))) :=
      Quotient.finite _
    exact finsum_abs_le_card _ B fun q ↦ hB _ (criticalModel_card_le p.addC2 q.out.1)
  have h3 := canonicalLift_invariantSum_sub_le p.addC2 B hB
  rw [← canonical_invariantSum_eq p.addC2 hf, ← hGs] at h3
  have hfull' : (Nat.card (CriticalModelSubgroups p.addC2) : ℝ) =
      Nat.card (CriticalCanonicalModelSubgroups p.addC2) +
        Nat.card (CriticalNoncanonicalModelSubgroups p.addC2) := by
    exact_mod_cast criticalModelSubgroups_card_split p.addC2
  unfold markerProfileClasses at hM
  rw [Nat.cast_add] at hM
  unfold markerProfileInvariantClasses
  rw [hsplit]
  exact abs_marker_split_le hB0 hw hG h1 h2 h3 hM hfull hfull'
    (criticalNoncanonicalModelSubgroups_card_le p.addC2)

/-- The sum of `f` over the orbits of the `S_3`-orbit profiles of rank `R - 1` is the marker model
sum up to `O(B 2^{-R/64} G_R c̃_{R-1})`. -/
theorem markerClasses_invariantSum_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∀ {f : ∀ (G : Type) [Group G], ℝ}, IsGroupInvariant f → ∀ B : ℝ,
      (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) →
      |∑ p ∈ criticalProfiles (R - 1), markerProfileInvariantClasses p f -
          ∑ p ∈ criticalProfiles (R - 1),
            (p.classWeight : ℝ) * criticalProfileModelSum p.addC2 f| ≤
        B * (K * (2 : ℝ) ^ (-(R : ℝ) / 64) *
          ((binaryGaussianSum R : ℝ) * classCoefficient (R - 1))) := by
  obtain ⟨C, hC, N₁, -, hfull⟩ := criticalModelSubgroups_relative_error
  obtain ⟨A, hA, hcoef⟩ := perturbedClassCoefficient_le
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_rigidityBase_pow_le.and eventually_parameter_le)
  have hφ := euler_positive
  have hEGC := exceptionalGaussianConstant_pos
  have hH := halfLatticeGaussianSum_pos
  have hE : 0 < exceptionalGaussianConstant / eulerProduct := div_pos hEGC hφ
  refine ⟨evenCriticalClassConstant (2 * A) (3 * C + 2 * (exceptionalGaussianConstant /
    eulerProduct)), by unfold evenCriticalClassConstant; positivity,
    max (max N₁ N₂) 25, fun R hR f hf B hB ↦ ?_⟩
  have hR₁ : N₁ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR₂ : N₂ ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR25 : 25 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨hP, ha⟩ := hN₂ R hR₂
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hKn : 0 ≤ criticalNoncanonicalConstant R (criticalClassParameter R) := by
    unfold criticalNoncanonicalConstant
    have hB' : 0 ≤ rigidityBase R := le_trans zero_le_one (one_le_rigidityBase R)
    positivity
  have hV0 : 0 ≤ 3 * C + 2 * (exceptionalGaussianConstant / eulerProduct) +
      exceptionalGaussianConstant / eulerProduct +
        criticalNoncanonicalConstant R (criticalClassParameter R) := by positivity
  have hr : 0 ≤ (R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) := by positivity
  have hprof : ∀ p ∈ criticalProfiles (R - 1),
      |markerProfileInvariantClasses p f -
          (p.classWeight : ℝ) * criticalProfileModelSum p.addC2 f| ≤
        B * ((p.classWeight : ℝ) * (binaryGaussianSum R : ℝ) *
          ((4 / eulerProduct *
              (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
            (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct)) *
              ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2))) +
          (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct) +
            exceptionalGaussianConstant / eulerProduct +
              criticalNoncanonicalConstant R (criticalClassParameter R)) *
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) := by
    intro p hp
    have hpR := (mem_criticalProfiles (R - 1) p).mp hp
    have hqR : p.addC2.rank = R := by
      rw [CriticalProfile.addC2_rank, hpR]
      omega
    have h := hfull p.addC2 (by rw [hqR]; exact hR₁)
    rw [hqR] at h
    refine (markerProfileInvariantClasses_sub_le R p hqR (criticalClassParameter R) C h
      (by omega) hP ha hf B hB).trans ?_
    have hD := addC2_gap_le p
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (classWeight_nonneg p) hG.le)) hB0
    have hVD := mul_le_mul_of_nonneg_left hD hV0
    have hEr := mul_nonneg hE.le hr
    linarith
  have hsum := sum_profile_weighted_error_le (s := criticalProfiles (R - 1))
    (fun p ↦ markerProfileInvariantClasses p f) (fun p ↦ (p.classWeight : ℝ))
    (fun p ↦ criticalProfileModelSum p.addC2 f)
    (fun p ↦ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) (G := (binaryGaussianSum R : ℝ))
    (Z := 4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct)) *
          ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)))
    (V := 3 * C + 2 * (exceptionalGaussianConstant / eulerProduct) +
      exceptionalGaussianConstant / eulerProduct +
        criticalNoncanonicalConstant R (criticalClassParameter R)) (B := B) hprof
  beta_reduce at hsum
  have hw : ∑ p ∈ criticalProfiles (R - 1), (p.classWeight : ℝ) = classCoefficient (R - 1) := rfl
  rw [hw] at hsum
  -- The profile factors at rank `R - 1`.
  have hshift : (2 : ℝ) ^ (-(3 * ((R - 1 : ℕ) : ℝ)) / 16) ≤
      2 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) := by
    have hR1 : ((R - 1 : ℕ) : ℝ) = R - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hR1]
    calc
      (2 : ℝ) ^ (-(3 * ((R : ℝ) - 1)) / 16) ≤ (2 : ℝ) ^ (1 + -(3 * (R : ℝ)) / 16) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hcoef' : ∑ p ∈ criticalProfiles (R - 1),
      (p.classWeight : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) ≤
      2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * classCoefficient (R - 1) := by
    refine (hcoef (R - 1)).trans ?_
    calc
      A * (2 : ℝ) ^ (-(3 * ((R - 1 : ℕ) : ℝ)) / 16) * classCoefficient (R - 1) ≤
          A * (2 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) * classCoefficient (R - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hA.le)
          (classCoefficient_pos (R - 1)).le
      _ = _ := by ring
  have hV : (0 : ℝ) ≤ (binaryGaussianSum R : ℝ) *
      (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct) +
        exceptionalGaussianConstant / eulerProduct +
          criticalNoncanonicalConstant R (criticalClassParameter R)) :=
    mul_nonneg hG.le hV0
  have hcoefR := mul_le_mul_of_nonneg_left hcoef' hV
  have herr := criticalClassError_le hR25 (by linarith : (0 : ℝ) ≤ 2 * A)
    (by linarith : (0 : ℝ) ≤ 3 * C + 2 * (exceptionalGaussianConstant / eulerProduct)) hP
  have hc := classCoefficient_pos (R - 1)
  have hGc : 0 ≤ (binaryGaussianSum R : ℝ) * classCoefficient (R - 1) := (mul_pos hG hc).le
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hB0)
  calc (binaryGaussianSum R : ℝ) *
        (4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct)) *
          ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2))) * classCoefficient (R - 1) +
        (binaryGaussianSum R : ℝ) * (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct) +
          exceptionalGaussianConstant / eulerProduct +
            criticalNoncanonicalConstant R (criticalClassParameter R)) *
          ∑ p ∈ criticalProfiles (R - 1),
            (p.classWeight : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))
      ≤ (binaryGaussianSum R : ℝ) *
        (4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct)) *
          ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2))) * classCoefficient (R - 1) +
        (binaryGaussianSum R : ℝ) * (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct) +
          exceptionalGaussianConstant / eulerProduct +
            criticalNoncanonicalConstant R (criticalClassParameter R)) *
          (2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * classCoefficient (R - 1)) := by
        linarith [hcoefR]
    _ = ((binaryGaussianSum R : ℝ) * classCoefficient (R - 1)) *
        (4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct)) *
          ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)) +
        (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct) +
          exceptionalGaussianConstant / eulerProduct +
            criticalNoncanonicalConstant R (criticalClassParameter R)) *
          (2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16))) := by ring
    _ ≤ ((binaryGaussianSum R : ℝ) * classCoefficient (R - 1)) *
        (evenCriticalClassConstant (2 * A)
          (3 * C + 2 * (exceptionalGaussianConstant / eulerProduct)) *
          (2 : ℝ) ^ (-(R : ℝ) / 64)) :=
        mul_le_mul_of_nonneg_left herr hGc
    _ = _ := by ring

end Marker

/-! ### The transfer -/

/-- The classes met by the critical subgroups of `S_{2R+1}` are the odd critical classes. -/
theorem familyClasses_critical_odd (R : ℕ) :
    familyClasses (IsCriticalSubgroup (2 * R + 1)) = OddCriticalClasses R := by
  ext c
  constructor
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨J, rfl⟩ := (isCriticalSubgroup_odd_iff R H).mp hH
    exact ⟨J, rfl⟩
  · rintro ⟨J, rfl⟩
    exact ⟨J.val, (isCriticalSubgroup_odd_iff R _).mpr ⟨J, rfl⟩, rfl⟩

/-- The class sum over the critical subgroups of `S_{2R+1}` is the sum over the odd critical
classes. -/
theorem criticalClassInvariantSum_odd (R : ℕ) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) :
    ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) // IsCriticalSubgroup (2 * R + 1) H},
        classTerm 0 H.1 * f H.1 =
      ∑ᶠ c : OddCriticalClasses R, f c.1.out := by
  rw [sum_classTerm_mul_eq (IsCriticalSubgroup (2 * R + 1))
    (fun σ H hH ↦ (isCriticalSubgroup_relabel_iff _ σ H).mpr hH) hf,
    familyClasses_critical_odd]

/-- The class model mean of `g` of the order at degree `2R + 1`: a profile of rank `R` or `R - 1`
is chosen with probability proportional to its class weight and a subspace `U` of `F_2^R`
uniformly; the order is that of the canonical model subgroup over `U`, times 3 for a profile of
rank `R - 1`, whose canonical model subgroup is that of the profile with one more `C_2` block. -/
def oddClassOrderModelMean (R : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * criticalProfileModelSum p (orderInvariant g) +
      ∑ p ∈ criticalProfiles (R - 1), (p.classWeight : ℝ) *
        criticalProfileModelSum p.addC2 (orderInvariant fun n ↦ g (3 * n))) /
    ((binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1)))

theorem oddClassOrderModelMean_abs_le (R : ℕ) (hR : 0 < R) (g : ℕ → ℝ) (B : ℝ)
    (hB : ∀ M : ℕ, 1 ≤ M → M ≤ (2 * R + 1).factorial → |g M| ≤ B) :
    |oddClassOrderModelMean R g| ≤ B := by
  unfold oddClassOrderModelMean
  have hc := classCoefficient_pos R
  have hc' := classCoefficient_pos (R - 1)
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hD : (0 : ℝ) < (binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1)) :=
    mul_pos hG (add_pos hc hc')
  have hBe := orderInvariant_bound g B hB (Nat.factorial_le (by omega : 2 * R ≤ 2 * R + 1))
  have hB3 := orderInvariant_three_bound g hR B hB
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have h1 : |∑ p ∈ criticalProfiles R,
      (p.classWeight : ℝ) * criticalProfileModelSum p (orderInvariant g)| ≤
      B * binaryGaussianSum R * classCoefficient R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * (B * binaryGaussianSum R) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [abs_mul, abs_of_nonneg (classWeight_nonneg p)]
          exact mul_le_mul_of_nonneg_left (criticalProfileModelSum_abs_le p
            ((mem_criticalProfiles R p).mp hp) _ B hBe) (classWeight_nonneg p)
      _ = B * binaryGaussianSum R * classCoefficient R := by
          rw [← Finset.sum_mul]
          change classCoefficient R * (B * binaryGaussianSum R) = _
          ring
  have h2 : |∑ p ∈ criticalProfiles (R - 1), (p.classWeight : ℝ) *
      criticalProfileModelSum p.addC2 (orderInvariant fun n ↦ g (3 * n))| ≤
      B * binaryGaussianSum R * classCoefficient (R - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ p ∈ criticalProfiles (R - 1),
          (p.classWeight : ℝ) * (B * binaryGaussianSum R) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hqR : p.addC2.rank = R := by
            rw [CriticalProfile.addC2_rank, (mem_criticalProfiles (R - 1) p).mp hp]
            omega
          rw [abs_mul, abs_of_nonneg (classWeight_nonneg p)]
          exact mul_le_mul_of_nonneg_left (criticalProfileModelSum_abs_le p.addC2 hqR _ B hB3)
            (classWeight_nonneg p)
      _ = B * binaryGaussianSum R * classCoefficient (R - 1) := by
          rw [← Finset.sum_mul]
          change classCoefficient (R - 1) * (B * binaryGaussianSum R) = _
          ring
  refine (abs_add_le _ _).trans ?_
  linarith [h1, h2]

/-- If the class form of T1 holds, the mean of `g(|H|)` over the conjugacy classes of subgroups of
`S_{2R+1}` is the odd class model mean up to `O(B 2^{-cR})`, for every `g` with `|g| ≤ B` on
`[1, (2R+1)!]`. -/
theorem odd_classOrderMean_transfer_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ (g : ℕ → ℝ) (B : ℝ),
      (∀ M : ℕ, 1 ≤ M → M ≤ (2 * R + 1).factorial → |g M| ≤ B) →
      |classInvariantSum (2 * R + 1) (orderInvariant g) / subgroupClassCount (2 * R + 1) -
          oddClassOrderModelMean R g| ≤ K * B * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c1, K1, hc1, hK1, N1, hnon⟩ := noncriticalClassCount_le_of_classT1 hT
  obtain ⟨cT, KT, hcT, hKT, NT, hTn⟩ := hT
  obtain ⟨K2, hK2, N2, hcritE⟩ := evenCriticalClasses_invariantSum_error
  obtain ⟨K3, hK3, N3, hcritM⟩ := markerClasses_invariantSum_error
  obtain ⟨Nh, hNh⟩ := eventually_small (K := KT) (by linarith : (0 : ℝ) < 2 * cT)
  set c : ℝ := min (min (2 * c1) (2 * cT)) (1 / 64) with hcdef
  have hc0 : 0 < c := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hc1' : c ≤ 2 * c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hcT' : c ≤ 2 * cT := (min_le_left _ _).trans (min_le_right _ _)
  have hc64 : c ≤ 1 / 64 := min_le_right _ _
  refine ⟨c, K1 + 2 * (K2 + K3) + 2 * KT, hc0, by linarith,
    max (max NT N1) (max (max N2 N3) (max Nh 1)), fun R hR g B hB ↦ ?_⟩
  have hm1 : NT ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hm2 : N1 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR2 : N2 ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
  have hR3 : N3 ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
  have hRh : Nh ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
  have hRone : 1 ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
  have hR0' : 0 < R := by omega
  have hRT : NT ≤ 2 * R + 1 := by omega
  have hR1 : N1 ≤ 2 * R + 1 := by omega
  have hB0 : 0 ≤ B := (abs_nonneg _).trans
    (hB 1 le_rfl (Nat.succ_le_of_lt (Nat.factorial_pos _)))
  have hf := isGroupInvariant_orderInvariant g
  have hf3 := isGroupInvariant_orderInvariant fun n ↦ g (3 * n)
  have hBe := orderInvariant_bound g B hB (Nat.factorial_le (by omega : 2 * R ≤ 2 * R + 1))
  have hB3 := orderInvariant_three_bound g hR0' B hB
  have hBo := orderInvariant_bound g B hB (le_refl (2 * R + 1).factorial)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hcast : ((2 * R + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by push_cast; ring
  set s : ℝ := (subgroupClassCount (2 * R + 1) : ℝ) with hs
  set L : ℝ := classBenchmark 0 (2 * R + 1) with hLdef
  set μ := oddClassOrderModelMean R g with hμ
  have hs0 : 0 < s := by
    have h : 0 < subgroupClassCount (2 * R + 1) :=
      Nat.card_pos_iff.mpr ⟨⟨subgroupConjClass ⊥⟩, inferInstance⟩
    rw [hs]
    exact_mod_cast h
  have hc := classCoefficient_pos R
  have hc' := classCoefficient_pos (R - 1)
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hL : L = (binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1)) :=
    classBenchmark_zero_odd R hR0'
  have hL0 : 0 < L := by rw [hL]; exact mul_pos hG (add_pos hc hc')
  have hLμ : L * μ = ∑ p ∈ criticalProfiles R,
        (p.classWeight : ℝ) * criticalProfileModelSum p (orderInvariant g) +
      ∑ p ∈ criticalProfiles (R - 1), (p.classWeight : ℝ) *
        criticalProfileModelSum p.addC2 (orderInvariant fun n ↦ g (3 * n)) := by
    have hL0' : (binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1)) ≠ 0 :=
      (mul_pos hG (add_pos hc hc')).ne'
    rw [hμ, oddClassOrderModelMean, hL, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hL0'
  -- The critical classes.
  have hcrit : ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) //
        IsCriticalSubgroup (2 * R + 1) H}, classTerm 0 H.1 * orderInvariant g H.1 =
      ∑ p ∈ criticalProfiles R, criticalProfileInvariantClasses p (orderInvariant g) +
        ∑ p ∈ criticalProfiles (R - 1),
          markerProfileInvariantClasses p (orderInvariant fun n ↦ g (3 * n)) := by
    rw [criticalClassInvariantSum_odd R hf]
    exact oddCriticalClasses_orderSum R hR0' g
  have hE := hcritE R hR2 hf B hBe
  rw [evenCriticalClasses_invariantSum R hf] at hE
  have hM := hcritM R hR3 hf3 B hB3
  -- The noncritical classes.
  have hn := noncriticalClassInvariantSum_abs_le (2 * R + 1) B hBo
  have hn' := hnon (2 * R + 1) hR1
  have hx1 : (2 : ℝ) ^ (-c1 * ((2 * R + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(2 * c1) * R) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hcast]
    linarith
  have hn'' : (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) ↦
      ¬ IsCriticalSubgroup (2 * R + 1) H)) : ℝ) ≤ K1 * (2 : ℝ) ^ (-(2 * c1) * R) * s := by
    refine hn'.trans ?_
    rw [hs]
    have h0 : (0 : ℝ) ≤ subgroupClassCount (2 * R + 1) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 hK1.le) h0
  have ht : (0 : ℝ) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) := by positivity
  have hA : |classInvariantSum (2 * R + 1) (orderInvariant g) - L * μ| ≤
      B * (K1 * (2 : ℝ) ^ (-(2 * c1) * R)) * s +
        B * ((K2 + K3) * (2 : ℝ) ^ (-(R : ℝ) / 64)) * L := by
    rw [classInvariantSum_split, hLμ, hcrit]
    have hid : ∀ a b n x y : ℝ, a + b + n - (x + y) = (a - x) + (b - y) + n := fun _ _ _ _ _ ↦ by
      ring
    rw [hid]
    refine (abs_add_three _ _ _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left hn'' hB0
    have hpos : 0 ≤ B * (2 : ℝ) ^ (-(R : ℝ) / 64) * (binaryGaussianSum R : ℝ) *
        (K2 * classCoefficient (R - 1) + K3 * classCoefficient R) :=
      mul_nonneg (mul_nonneg (mul_nonneg hB0 ht) hG.le)
        (add_nonneg (mul_nonneg hK2.le hc'.le) (mul_nonneg hK3.le hc.le))
    rw [hL]
    linarith [hE, hM, hn, h2, hpos]
  have hTR := hTn (2 * R + 1) hRT
  have hx2 : (2 : ℝ) ^ (-cT * ((2 * R + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(2 * cT) * R) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hcast]
    linarith
  have hsmall : KT * (2 : ℝ) ^ (-(2 * cT) * R) ≤ 1 / 2 := hNh R hRh
  have hTR' : |s / L - 1| ≤ KT * (2 : ℝ) ^ (-(2 * cT) * R) :=
    hTR.trans (mul_le_mul_of_nonneg_left hx2 hKT.le)
  have hμB : |μ| ≤ B := oddClassOrderModelMean_abs_le R hR0' g B hB
  have he₂0 : 0 ≤ (K2 + K3) * (2 : ℝ) ^ (-(R : ℝ) / 64) := mul_nonneg (by linarith) ht
  have hmain := transfer_algebra hs0 hL0 hB0 he₂0 hsmall hμB hA hTR'
  refine hmain.trans ?_
  have hx1' : (2 : ℝ) ^ (-(2 * c1) * R) ≤ (2 : ℝ) ^ (-c * R) := two_rpow_mono hR0 hc1'
  have hx2' : (2 : ℝ) ^ (-(2 * cT) * R) ≤ (2 : ℝ) ^ (-c * R) := two_rpow_mono hR0 hcT'
  have hx3 : (2 : ℝ) ^ (-(R : ℝ) / 64) ≤ (2 : ℝ) ^ (-c * R) := by
    rw [show -(R : ℝ) / 64 = -(1 / 64) * R by ring]
    exact two_rpow_mono hR0 hc64
  calc B * (K1 * (2 : ℝ) ^ (-(2 * c1) * R) + 2 * ((K2 + K3) * (2 : ℝ) ^ (-(R : ℝ) / 64)) +
        2 * (KT * (2 : ℝ) ^ (-(2 * cT) * R)))
      ≤ B * (K1 * (2 : ℝ) ^ (-c * R) + 2 * ((K2 + K3) * (2 : ℝ) ^ (-c * R)) +
          2 * (KT * (2 : ℝ) ^ (-c * R))) := by
        refine mul_le_mul_of_nonneg_left ?_ hB0
        have := mul_le_mul_of_nonneg_left hx1' hK1.le
        have := mul_le_mul_of_nonneg_left hx2' hKT.le
        have := mul_le_mul_of_nonneg_left hx3 (by linarith : (0 : ℝ) ≤ K2 + K3)
        linarith
    _ = _ := by ring

end SymmetricSubgroupAsymptotics
