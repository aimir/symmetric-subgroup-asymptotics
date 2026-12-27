module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.SymmetrySubgroupOrbits
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.EvenCriticalClassAsymptotic
public import SymmetricSubgroupAsymptotics.GroupTheory.OddCriticalProfiles
public import SymmetricSubgroupAsymptotics.Counting.OddProfileAssembly

@[expose] public section

/-!
# Conjugacy classes of odd critical subgroups

A subgroup of `S_{2R+1}` with an odd critical profile has a fixed point and a critical profile
of rank `R`, or an orbit on which it acts as `S_3` and a critical profile `p` of rank `R - 1`.

With a fixed point, the model subgroups are the critical model subgroups of the profile, and the
symmetries act in the same way (`singletonClasses_eq`). So these classes are the classes of the
even critical subgroups of `S_{2R}`.

With an `S_3` orbit, the model subgroups are the critical model subgroups of `p` with one more
`C_2` block, through the sign of `S_3` (`oddS3ModelEquiv`). The symmetries of the `S_3` orbit act
trivially, and the others act as the symmetries of the larger profile that keep the new block in
place (`markerClasses_eq`). So these classes are the orbits of that subgroup.

Hence the classes of subgroups of `S_{2R+1}` with an odd critical profile are the even critical
classes of `S_{2R}` plus, over the profiles `p` of rank `R - 1`, the orbits of the subgroup on
the canonical and the noncanonical subgroups of `p` with one more `C_2` block
(`oddCriticalClasses_card`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open MulAction

/-- The permutations of the two points of a `C_2` block commute. -/
theorem criticalC2_perm_mul_comm (a b : Equiv.Perm (criticalActionPoints .c2)) :
    a * b = b * a := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (Equiv.Perm (criticalActionPoints .c2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, criticalAction_point_card]
    rfl
  haveI := isCyclic_of_prime_card hcard
  exact IsCyclic.commGroup.mul_comm a b

/-- Conjugation by a normalizer element of a `C_2` block is trivial. -/
theorem normalizerConj_c2
    (τ : Subgroup.normalizer (criticalActionSubgroup .c2 :
      Set (Equiv.Perm (criticalActionPoints .c2))))
    (u : criticalActionSubgroup .c2) :
    normalizerConj (U := criticalActionSubgroup) .c2 τ u = u := by
  apply Subtype.ext
  rw [normalizerConj_apply_coe, Subgroup.coe_inv,
    criticalC2_perm_mul_comm (τ : Equiv.Perm _) (u : Equiv.Perm _), mul_inv_cancel_right]

theorem oddMarkerSign_conj (n u : OddMarkerGroup) :
    oddMarkerSign (n * u * n⁻¹) = oddMarkerSign u := by
  rw [map_mul, map_mul, map_inv, mul_comm (oddMarkerSign n) (oddMarkerSign u), mul_assoc,
    mul_inv_cancel, mul_one]

theorem decomposeFin_symm_zero_symm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.decomposeFin.symm (0, σ)).symm 0 = 0 := by
  rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_zero]

theorem decomposeFin_symm_zero_symm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (Equiv.Perm.decomposeFin.symm (0, σ)).symm k.succ = (σ.symm k).succ := by
  rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
    Equiv.refl_apply, Equiv.apply_symm_apply]

/-- A permutation fixing `0` is determined by its action on the successors. -/
theorem decomposeFin_symm_zero_of_apply_zero {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ 0 = 0) : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ).2) = σ := by
  have h1 : (Equiv.Perm.decomposeFin σ).1 = 0 := by
    have h2 := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin σ).1
      (Equiv.Perm.decomposeFin σ).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at h2
    rw [← h2, h]
  calc
    Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ).2) =
        Equiv.Perm.decomposeFin.symm
          ((Equiv.Perm.decomposeFin σ).1, (Equiv.Perm.decomposeFin σ).2) := by rw [h1]
    _ = σ := by rw [Prod.mk.eta, Equiv.symm_apply_apply]

section Singleton

variable (p : CriticalProfile)

/-- The coordinates of a symmetry of the singleton model on the critical blocks. -/
def singletonRestrictCoordinates
    (c : OrbitProfileCoordinates oddCriticalActionPoints (oddCriticalMultiplicity false p)
      oddCriticalActionSubgroup) :
    OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup :=
  (fun i ↦ c.1 (.binary i), fun i ↦ c.2 (.binary i))

/-- The singleton-model coordinates with the critical coordinates `d`. -/
def singletonExtendCoordinates
    (d : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup) :
    OrbitProfileCoordinates oddCriticalActionPoints (oddCriticalMultiplicity false p)
      oddCriticalActionSubgroup :=
  (fun i ↦ match i with
    | .fixed => 1
    | .marker => 1
    | .binary i => d.1 i,
   fun i ↦ match i with
    | .fixed => fun _ ↦ 1
    | .marker => fun _ ↦ 1
    | .binary i => d.2 i)

theorem singletonProduct_conj
    (c : OrbitProfileCoordinates oddCriticalActionPoints (oddCriticalMultiplicity false p)
      oddCriticalActionSubgroup)
    (y : OrbitProfileProductGroup (oddCriticalMultiplicity false p) oddCriticalActionSubgroup) :
    (oddSingletonProductEquiv p).toMonoidHom (profileProductConj c y) =
      profileProductConj (singletonRestrictCoordinates p c)
        ((oddSingletonProductEquiv p).toMonoidHom y) :=
  rfl

/-- The classes of the singleton model are the classes of the critical model. -/
theorem singletonClasses_eq :
    Nat.card (@orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
        (oddCriticalMultiplicity false p) oddCriticalActionSubgroup)
        (OddCriticalModelSubgroups false p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
          (oddCriticalMultiplicity false p) oddCriticalActionSubgroup))) =
      Nat.card (@orbitRel.Quotient (orbitProfileSymmetries criticalActionPoints p.multiplicity
          criticalActionSubgroup) (CriticalModelSubgroups p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural p.multiplicity
          criticalActionSubgroup))) := by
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
  apply card_orbits_eq_of_equiv (oddSingletonModelEquiv p)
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

/-- The classes of the singleton model are the classes of the profile. -/
theorem singletonClasses_eq_criticalProfileClasses :
    Nat.card (@orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
        (oddCriticalMultiplicity false p) oddCriticalActionSubgroup)
        (OddCriticalModelSubgroups false p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
          (oddCriticalMultiplicity false p) oddCriticalActionSubgroup))) =
      criticalProfileClasses p := by
  rw [singletonClasses_eq]
  unfold criticalProfileClasses
  exact orbitProfile_orbits_split (ProfileCanonical criticalBinaryQuotients) _ _ _

end Singleton

section Marker

variable (p : CriticalProfile)

/-- The homomorphism from the product group of the `S_3` model onto the product group of the
model with one more `C_2` block: the sign on the `S_3` orbit, which becomes the first `C_2`
block. -/
def markerProductMap :
    OrbitProfileProductGroup (oddCriticalMultiplicity true p) oddCriticalActionSubgroup →*
      OrbitProfileProductGroup p.addC2.multiplicity criticalActionSubgroup :=
  (criticalAddC2ProductEquiv p).toMonoidHom.comp
    ((oddMarkerContraction (D := CriticalOriginalProduct p)).comp
      (oddS3OriginalProductEquiv p).toMonoidHom)

theorem oddS3ModelEquiv_val (K : OddCriticalModelSubgroups true p) :
    (oddS3ModelEquiv p K).1 = productModelMap (markerProductMap p) K.1 := by
  rw [productModelMap, markerProductMap, ← Subgroup.map_map, ← Subgroup.map_map]
  rfl

/-- The coordinates of a symmetry of the `S_3` model on the model with one more `C_2` block:
the new block comes first, stays in place, and carries the normalizer element `τ`. -/
def markerLiftCoordinates
    (τ : Subgroup.normalizer (criticalActionSubgroup .c2 :
      Set (Equiv.Perm (criticalActionPoints .c2))))
    (c : OrbitProfileCoordinates oddCriticalActionPoints (oddCriticalMultiplicity true p)
      oddCriticalActionSubgroup) :
    OrbitProfileCoordinates criticalActionPoints p.addC2.multiplicity criticalActionSubgroup :=
  (fun i ↦ match i with
    | .c2 => (Equiv.Perm.decomposeFin (n := p.c2)).symm (0, c.1 (.binary .c2))
    | .v4 => c.1 (.binary .v4)
    | .d8 => c.1 (.binary .d8)
    | .e8 => c.1 (.binary .e8),
   fun i ↦ match i with
    | .c2 => Fin.cons τ (c.2 (.binary .c2))
    | .v4 => c.2 (.binary .v4)
    | .d8 => c.2 (.binary .d8)
    | .e8 => c.2 (.binary .e8))

/-- The coordinates of a symmetry of the `S_3` model from coordinates of the larger model that
keep the first `C_2` block in place. -/
def markerDropCoordinates
    (d : OrbitProfileCoordinates criticalActionPoints p.addC2.multiplicity
      criticalActionSubgroup) :
    OrbitProfileCoordinates oddCriticalActionPoints (oddCriticalMultiplicity true p)
      oddCriticalActionSubgroup :=
  (fun i ↦ match i with
    | .fixed => 1
    | .marker => 1
    | .binary .c2 => (Equiv.Perm.decomposeFin (n := p.c2) (d.1 .c2)).2
    | .binary .v4 => d.1 .v4
    | .binary .d8 => d.1 .d8
    | .binary .e8 => d.1 .e8,
   fun i ↦ match i with
    | .fixed => fun _ ↦ 1
    | .marker => fun _ ↦ 1
    | .binary .c2 => fun k ↦ d.2 .c2 k.succ
    | .binary .v4 => d.2 .v4
    | .binary .d8 => d.2 .d8
    | .binary .e8 => d.2 .e8)

theorem markerLift_drop
    (d : OrbitProfileCoordinates criticalActionPoints p.addC2.multiplicity
      criticalActionSubgroup)
    (hd : d.1 .c2 (0 : Fin (p.c2 + 1)) = (0 : Fin (p.c2 + 1))) :
    markerLiftCoordinates p (d.2 .c2 (0 : Fin (p.c2 + 1))) (markerDropCoordinates p d) = d := by
  apply Prod.ext
  · funext i
    cases i with
    | c2 => exact decomposeFin_symm_zero_of_apply_zero _ hd
    | v4 => rfl
    | d8 => rfl
    | e8 => rfl
  · funext i
    cases i with
    | c2 => exact Fin.cons_self_tail (d.2 .c2)
    | v4 => rfl
    | d8 => rfl
    | e8 => rfl

theorem markerProductMap_conj
    (τ : Subgroup.normalizer (criticalActionSubgroup .c2 :
      Set (Equiv.Perm (criticalActionPoints .c2))))
    (c : OrbitProfileCoordinates oddCriticalActionPoints (oddCriticalMultiplicity true p)
      oddCriticalActionSubgroup)
    (y : OrbitProfileProductGroup (oddCriticalMultiplicity true p) oddCriticalActionSubgroup) :
    markerProductMap p (profileProductConj c y) =
      profileProductConj (markerLiftCoordinates p τ c) (markerProductMap p y) := by
  funext i j
  cases i with
  | c2 =>
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · have h0 : ((markerLiftCoordinates p τ c).1 .c2).symm (0 : Fin (p.c2 + 1)) =
          (0 : Fin (p.c2 + 1)) :=
        decomposeFin_symm_zero_symm_zero _
      have hm : (c.1 .marker).symm (0 : Fin 1) = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
      change binaryMarkerLocalEquiv (oddMarkerSign
          (normalizerConj (U := oddCriticalActionSubgroup) .marker
            (c.2 .marker ((c.1 .marker).symm (0 : Fin 1)))
            (y .marker ((c.1 .marker).symm (0 : Fin 1)))).1) =
        normalizerConj (U := criticalActionSubgroup) .c2
          ((markerLiftCoordinates p τ c).2 .c2
            (((markerLiftCoordinates p τ c).1 .c2).symm (0 : Fin (p.c2 + 1))))
          (markerProductMap p y .c2
            (((markerLiftCoordinates p τ c).1 .c2).symm (0 : Fin (p.c2 + 1))))
      rw [h0, hm, normalizerConj_c2, normalizerConj_apply_coe, Subgroup.coe_inv]
      exact congrArg binaryMarkerLocalEquiv (oddMarkerSign_conj _ _)
    · have hs : ((markerLiftCoordinates p τ c).1 .c2).symm k.succ =
          ((c.1 (.binary .c2)).symm k).succ :=
        decomposeFin_symm_zero_symm_succ _ k
      change profileProductConj c y (.binary .c2) k =
        normalizerConj (U := criticalActionSubgroup) .c2
          ((markerLiftCoordinates p τ c).2 .c2
            (((markerLiftCoordinates p τ c).1 .c2).symm k.succ))
          (markerProductMap p y .c2
            (((markerLiftCoordinates p τ c).1 .c2).symm k.succ))
      rw [hs]
      rfl
  | v4 => rfl
  | d8 => rfl
  | e8 => rfl

/-- The symmetries of the model with one more `C_2` block that keep the first `C_2` block in
place. -/
abbrev markerSymmetries : Subgroup (orbitProfileSymmetries criticalActionPoints
    p.addC2.multiplicity criticalActionSubgroup) :=
  occurrenceStabilizer (Ω := criticalActionPoints) (m := p.addC2.multiplicity)
    (U := criticalActionSubgroup) .c2 (0 : Fin (p.c2 + 1))

/-- The classes of the `S_3` model are the orbits of the symmetries of the larger model that
keep the first `C_2` block in place. -/
theorem markerClasses_eq :
    Nat.card (@orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
        (oddCriticalMultiplicity true p) oddCriticalActionSubgroup)
        (OddCriticalModelSubgroups true p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
          (oddCriticalMultiplicity true p) oddCriticalActionSubgroup))) =
      Nat.card (@orbitRel.Quotient (markerSymmetries p) (CriticalModelSubgroups p.addC2) _
        (subgroupRelabelAction (markerSymmetries p)
          (orbitProfileFull_family_natural p.addC2.multiplicity criticalActionSubgroup))) := by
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
  apply card_orbits_eq_of_equiv (oddS3ModelEquiv p)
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

/-- The classes of one `S_3`-orbit profile `p`: the orbits of the symmetries of `p` with one
more `C_2` block that keep that block in place, on the canonical and on the noncanonical
subgroups. -/
def markerProfileClasses (p : CriticalProfile) : ℕ :=
  Nat.card (@orbitRel.Quotient (markerSymmetries p)
      (ProfileCanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients) _
      (subgroupRelabelAction (markerSymmetries p)
        (profileCanonicalFull_natural criticalBinaryQuotients))) +
    Nat.card (@orbitRel.Quotient (markerSymmetries p)
      (ProfileNoncanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients) _
      (subgroupRelabelAction (markerSymmetries p)
        (profileNoncanonicalFull_natural criticalBinaryQuotients)))

theorem markerClasses_eq_markerProfileClasses :
    Nat.card (@orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
        (oddCriticalMultiplicity true p) oddCriticalActionSubgroup)
        (OddCriticalModelSubgroups true p) _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
          (oddCriticalMultiplicity true p) oddCriticalActionSubgroup))) =
      markerProfileClasses p := by
  rw [markerClasses_eq]
  unfold markerProfileClasses
  exact subgroup_orbits_split (markerSymmetries p) (ProfileCanonical criticalBinaryQuotients)
    _ _ _

end Marker

/-- The conjugacy classes of subgroups of `S_{2R+1}` with an odd critical profile. -/
abbrev OddCriticalClasses (R : ℕ) :=
  assembledOrbitProfilesClasses (oddCriticalIndexMultiplicity R)
    (fun p ↦ OrbitProfileFull (m := oddCriticalIndexMultiplicity R p) oddCriticalActionSubgroup 1)
    (Fin (2 * R + 1))

/-- The classes of subgroups of `S_{2R+1}` with an odd critical profile are the even critical
classes of `S_{2R}` and the classes of the `S_3`-orbit profiles of rank `R - 1`. -/
theorem oddCriticalClasses_card (R : ℕ) (hR : 0 < R) :
    Nat.card (OddCriticalClasses R) =
      Nat.card (EvenCriticalClasses R) + ∑ p ∈ criticalProfiles (R - 1), markerProfileClasses p := by
  rw [assembledOrbitProfilesClasses_card (oddCriticalIndexMultiplicity_injective R)
    (fun _ _ h ↦ h) oddCriticalAction_transitive oddCriticalAction_types_separated]
  have hclass : ∀ t : OddCriticalProfileIndex R,
      Nat.card (assembledOrbitProfileClasses
          (OrbitProfileFull (m := oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup 1)
          (Fin (2 * R + 1))) =
        Nat.card (@orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
            (oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup)
          {K // OrbitProfileFull oddCriticalActionSubgroup 1 K} _
          (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
            (oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup))) := by
    intro t
    have hcard : Nat.card (OrbitProfilePoints oddCriticalActionPoints
        (oddCriticalIndexMultiplicity R t)) = 2 * R + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact oddCriticalIndex_degree R t
    exact assembledOrbitProfileClasses_card (fun _ h ↦ h) (orbitProfileFull_family_natural _ _)
      oddCriticalAction_transitive oddCriticalAction_types_separated
      (Finite.equivFinOfCardEq hcard)
  rw [Finset.sum_congr rfl fun t _ ↦ hclass t, Fintype.sum_sum_type]
  congr 1
  · rw [evenCriticalClasses_card_eq, ← Finset.sum_coe_sort (criticalProfiles R)]
    exact Finset.sum_congr rfl fun p _ ↦ singletonClasses_eq_criticalProfileClasses p.1
  · rw [← Finset.sum_coe_sort (criticalProfiles (R - 1))]
    let e : {p : (criticalProfiles (R - 1)) // 0 < R} ≃ (criticalProfiles (R - 1)) :=
      { toFun := Subtype.val
        invFun := fun p ↦ ⟨p, hR⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv e _ _ fun p ↦ markerClasses_eq_markerProfileClasses p.1.1

end SymmetricSubgroupAsymptotics
