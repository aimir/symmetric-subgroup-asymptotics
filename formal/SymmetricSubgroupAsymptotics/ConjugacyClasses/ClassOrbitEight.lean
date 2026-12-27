module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassStructureCoefficients
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddCriticalClassAsymptotic
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassFractions
public import SymmetricSubgroupAsymptotics.GroupTheory.CriticalSubgroupSectors
public import SymmetricSubgroupAsymptotics.GroupTheory.OrderTransfer

@[expose] public section

/-!
# Almost every conjugacy class of subgroups has an orbit of length 8

The class form of `OrbitOfLengthEight`. A critical subgroup has an orbit of length 8 exactly when
its orbit profile has a block with the action of `2^{1+4}_+`. So the classes of critical
subgroups without an orbit of length 8 are among the classes of the profiles without such a
block (`card_critical_noOrbitEight_classes_even`, `card_critical_noOrbitEight_classes_odd`). The
class estimates of the profiles hold uniformly over any set of profiles
(`evenProfileClasses_subset_le`, `markerProfileClasses_subset_le`), and the class weights of the
profiles without a block of `2^{1+4}_+` are `O(2^{-R/8} c̃_R)` (`noEightClassCoefficient_le`).
Hence, if the class form of T1 holds, only an `O(2^{-cn})` fraction of the conjugacy classes of
subgroups of `S_n` have no orbit of length 8 (`classCount_no_orbit_eight_le_of_classT1`), and all
but an `O(2^{-cn})` fraction have all orbits of length at most 8 and some orbit of length 8
(`classCount_not_orbit_profile_le_of_classT1`).
-/

set_option autoImplicit false
noncomputable section

open Filter MulAction

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### Orbits of length 8 -/

/-- A subgroup with a full even orbit profile that has a block of `2^{1+4}_+` has an orbit of
length 8. -/
theorem exists_orbit_eight_of_even_profile {R : ℕ} {p : CriticalProfile} (hp : p.e8 ≠ 0)
    (e : OrbitProfilePoints criticalActionPoints p.multiplicity ≃ Fin (2 * R))
    {K : Subgroup (Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity))}
    (hK : OrbitProfileFull criticalActionSubgroup 1 K) :
    ∃ x : Fin (2 * R), (MulAction.orbit (relabelSubgroup e K) x).ncard = 8 := by
  have hfull := ((orbitProfileFullOn_iff criticalActionSubgroup 1 K).mpr hK).relabel e
  have hj : 0 < p.multiplicity .e8 := Nat.pos_of_ne_zero hp
  obtain ⟨x0⟩ : Nonempty (criticalActionPoints .e8) := inferInstance
  refine ⟨_, (hfull.orbit_ncard_eq criticalAction_transitive .e8 ⟨0, hj⟩ x0).trans ?_⟩
  rw [Nat.card_eq_fintype_card, criticalAction_point_card]
  rfl

/-- A subgroup with a full odd orbit profile that has a block of `2^{1+4}_+` has an orbit of
length 8. -/
theorem exists_orbit_eight_of_odd_profile {R : ℕ} {b : Bool} {p : CriticalProfile}
    (hp : p.e8 ≠ 0)
    (e : OrbitProfilePoints oddCriticalActionPoints (oddCriticalMultiplicity b p) ≃
      Fin (2 * R + 1))
    {K : Subgroup (Equiv.Perm (OrbitProfilePoints oddCriticalActionPoints
      (oddCriticalMultiplicity b p)))}
    (hK : OrbitProfileFull oddCriticalActionSubgroup 1 K) :
    ∃ x : Fin (2 * R + 1), (MulAction.orbit (relabelSubgroup e K) x).ncard = 8 := by
  have hfull := ((orbitProfileFullOn_iff oddCriticalActionSubgroup 1 K).mpr hK).relabel e
  have hj : 0 < oddCriticalMultiplicity b p (.binary .e8) := Nat.pos_of_ne_zero hp
  obtain ⟨x0⟩ : Nonempty (criticalActionPoints .e8) := inferInstance
  refine ⟨_,
    (hfull.orbit_ncard_eq oddCriticalAction_transitive (.binary .e8) ⟨0, hj⟩ x0).trans ?_⟩
  change Nat.card (criticalActionPoints .e8) = 8
  rw [Nat.card_eq_fintype_card, criticalAction_point_card]
  rfl

/-! ### Covering a set of classes by profiles -/

theorem sum_subtype_eq_sum_ite_real {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) :
    ∑ s : {a // P a}, f s.1 = ∑ a, if P a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun a ↦ by simp) f).symm

/-- A set covered by the members `A t` with `T t` has at most their total size. -/
theorem card_le_sum_of_cover {X τ : Type} [Fintype τ] [Finite X] (S : Set X)
    (A : τ → Set X) (T : τ → Prop) [DecidablePred T]
    (h : ∀ c ∈ S, ∃ t, T t ∧ c ∈ A t) :
    (Nat.card S : ℝ) ≤ ∑ t, if T t then (Nat.card (A t) : ℝ) else 0 := by
  have hex : ∀ c : S, ∃ y : (Σ t : {t // T t}, A t.1), (y.2 : X) = c.1 := by
    rintro ⟨c, hc⟩
    obtain ⟨t, ht, hct⟩ := h c hc
    exact ⟨⟨⟨t, ht⟩, ⟨c, hct⟩⟩, rfl⟩
  choose F hF using hex
  have hinj : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    rw [← hF a, ← hF b, hab]
  have h1 : Nat.card S ≤ Nat.card (Σ t : {t // T t}, A t.1) :=
    Nat.card_le_card_of_injective F hinj
  rw [Nat.card_sigma] at h1
  have h1' : (Nat.card S : ℝ) ≤ ∑ t : {t // T t}, (Nat.card (A t.1) : ℝ) := by exact_mod_cast h1
  rwa [sum_subtype_eq_sum_ite_real T (fun t ↦ (Nat.card (A t) : ℝ))] at h1'

/-- A set covered by the members `A₁ t` with `T₁ t` and `A₂ t` with `T₂ t` has at most their
total size. -/
theorem card_le_sum_of_cover₂ {X τ₁ τ₂ : Type} [Fintype τ₁] [Fintype τ₂] [Finite X] (S : Set X)
    (A₁ : τ₁ → Set X) (A₂ : τ₂ → Set X) (T₁ : τ₁ → Prop) (T₂ : τ₂ → Prop)
    [DecidablePred T₁] [DecidablePred T₂]
    (h : ∀ c ∈ S, (∃ t, T₁ t ∧ c ∈ A₁ t) ∨ ∃ t, T₂ t ∧ c ∈ A₂ t) :
    (Nat.card S : ℝ) ≤ (∑ t, if T₁ t then (Nat.card (A₁ t) : ℝ) else 0) +
      ∑ t, if T₂ t then (Nat.card (A₂ t) : ℝ) else 0 := by
  have hex : ∀ c : S, ∃ y : (Σ t : {t // T₁ t}, A₁ t.1) ⊕ (Σ t : {t // T₂ t}, A₂ t.1),
      Sum.elim (fun z ↦ (z.2 : X)) (fun z ↦ (z.2 : X)) y = c.1 := by
    rintro ⟨c, hc⟩
    rcases h c hc with ⟨t, ht, hct⟩ | ⟨t, ht, hct⟩
    · exact ⟨Sum.inl ⟨⟨t, ht⟩, ⟨c, hct⟩⟩, rfl⟩
    · exact ⟨Sum.inr ⟨⟨t, ht⟩, ⟨c, hct⟩⟩, rfl⟩
  choose F hF using hex
  have hinj : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    rw [← hF a, ← hF b, hab]
  have h1 : Nat.card S ≤
      Nat.card ((Σ t : {t // T₁ t}, A₁ t.1) ⊕ (Σ t : {t // T₂ t}, A₂ t.1)) :=
    Nat.card_le_card_of_injective F hinj
  rw [Nat.card_sum, Nat.card_sigma, Nat.card_sigma] at h1
  have h1' : (Nat.card S : ℝ) ≤ (∑ t : {t // T₁ t}, (Nat.card (A₁ t.1) : ℝ)) +
      ∑ t : {t // T₂ t}, (Nat.card (A₂ t.1) : ℝ) := by exact_mod_cast h1
  rwa [sum_subtype_eq_sum_ite_real T₁ (fun t ↦ (Nat.card (A₁ t) : ℝ)),
    sum_subtype_eq_sum_ite_real T₂ (fun t ↦ (Nat.card (A₂ t) : ℝ))] at h1'

/-! ### The classes of one profile -/

theorem evenProfileClasses_card (R : ℕ) (p : criticalProfiles R) :
    Nat.card (assembledOrbitProfileClasses
        (OrbitProfileFull (m := p.1.multiplicity) criticalActionSubgroup 1) (Fin (2 * R))) =
      criticalProfileClasses p.1 := by
  have hcard : Nat.card (OrbitProfilePoints criticalActionPoints p.1.multiplicity) = 2 * R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [p.1.physical_degree, (mem_criticalProfiles R p.1).mp p.2]
  rw [assembledOrbitProfileClasses_card (fun _ h ↦ h)
    (orbitProfileFull_family_natural p.1.multiplicity criticalActionSubgroup)
    criticalAction_transitive criticalAction_types_separated (Finite.equivFinOfCardEq hcard)]
  exact orbitProfile_orbits_split (ProfileCanonical criticalBinaryQuotients) _ _ _

theorem oddProfileClasses_card (R : ℕ) (t : OddCriticalProfileIndex R) :
    Nat.card (assembledOrbitProfileClasses
        (OrbitProfileFull (m := oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup 1)
        (Fin (2 * R + 1))) =
      Nat.card (@orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
          (oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup)
        {K // OrbitProfileFull oddCriticalActionSubgroup 1 K} _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
          (oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup))) := by
  have hcard : Nat.card (OrbitProfilePoints oddCriticalActionPoints
      (oddCriticalIndexMultiplicity R t)) = 2 * R + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact oddCriticalIndex_degree R t
  exact assembledOrbitProfileClasses_card (fun _ h ↦ h) (orbitProfileFull_family_natural _ _)
    oddCriticalAction_transitive oddCriticalAction_types_separated
    (Finite.equivFinOfCardEq hcard)

/-! ### The critical classes without an orbit of length 8 -/

/-- The classes of critical subgroups of `S_{2R}` without an orbit of length 8 are among the
classes of the profiles without a block of `2^{1+4}_+`. -/
theorem card_critical_noOrbitEight_classes_even (R : ℕ) :
    (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin (2 * R))) ↦
        IsCriticalSubgroup (2 * R) H ∧
          ¬ ∃ x : Fin (2 * R), (MulAction.orbit H x).ncard = 8)) : ℝ) ≤
      ∑ p ∈ criticalProfiles R, if p.e8 = 0 then (criticalProfileClasses p : ℝ) else 0 := by
  refine (card_le_sum_of_cover (τ := criticalProfiles R) _
    (fun t ↦ assembledOrbitProfileClasses
      (OrbitProfileFull (m := t.1.multiplicity) criticalActionSubgroup 1) (Fin (2 * R)))
    (fun t ↦ t.1.e8 = 0) ?_).trans (le_of_eq ?_)
  · rintro c ⟨H, ⟨hcrit, hno⟩, rfl⟩
    obtain ⟨J, rfl⟩ := (isCriticalSubgroup_even_iff R H).mp hcrit
    obtain ⟨t, e, K, hK, hJ⟩ := J.property
    refine ⟨t, ?_, ⟨⟨J.val, e, K, hK, hJ⟩, rfl⟩⟩
    by_contra h8
    apply hno
    rw [← hJ]
    exact exists_orbit_eight_of_even_profile h8 e hK
  · rw [← Finset.sum_coe_sort (criticalProfiles R)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [evenProfileClasses_card R t]

/-- The classes of critical subgroups of `S_{2R+1}` without an orbit of length 8 are among the
classes of the profiles without a block of `2^{1+4}_+`, with a fixed point or with an `S_3`-orbit. -/
theorem card_critical_noOrbitEight_classes_odd (R : ℕ) (hR : 0 < R) :
    (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) ↦
        IsCriticalSubgroup (2 * R + 1) H ∧
          ¬ ∃ x : Fin (2 * R + 1), (MulAction.orbit H x).ncard = 8)) : ℝ) ≤
      (∑ p ∈ criticalProfiles R, if p.e8 = 0 then (criticalProfileClasses p : ℝ) else 0) +
        ∑ p ∈ criticalProfiles (R - 1),
          if p.e8 = 0 then (markerProfileClasses p : ℝ) else 0 := by
  refine (card_le_sum_of_cover₂ (τ₁ := criticalProfiles R) (τ₂ := criticalProfiles (R - 1)) _
    (fun t ↦ assembledOrbitProfileClasses
      (OrbitProfileFull (m := oddCriticalIndexMultiplicity R (Sum.inl t))
        oddCriticalActionSubgroup 1) (Fin (2 * R + 1)))
    (fun t ↦ assembledOrbitProfileClasses
      (OrbitProfileFull (m := oddCriticalIndexMultiplicity R (Sum.inr ⟨t, hR⟩))
        oddCriticalActionSubgroup 1) (Fin (2 * R + 1)))
    (fun t ↦ t.1.e8 = 0) (fun t ↦ t.1.e8 = 0) ?_).trans (le_of_eq ?_)
  · rintro c ⟨H, ⟨hcrit, hno⟩, rfl⟩
    obtain ⟨J, rfl⟩ := (isCriticalSubgroup_odd_iff R H).mp hcrit
    obtain ⟨t, e, K, hK, hJ⟩ := J.property
    rcases t with p | ⟨q, hq⟩
    · refine Or.inl ⟨p, ?_, ⟨⟨J.val, e, K, hK, hJ⟩, rfl⟩⟩
      by_contra h8
      apply hno
      rw [← hJ]
      exact exists_orbit_eight_of_odd_profile (b := false) (p := p.1) h8 e hK
    · refine Or.inr ⟨q, ?_, ⟨⟨J.val, e, K, hK, hJ⟩, rfl⟩⟩
      by_contra h8
      apply hno
      rw [← hJ]
      exact exists_orbit_eight_of_odd_profile (b := true) (p := q.1) h8 e hK
  · congr 1
    · rw [← Finset.sum_coe_sort (criticalProfiles R)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(oddProfileClasses_card R (Sum.inl p)).trans
        (singletonClasses_eq_criticalProfileClasses p.1)]
    · rw [← Finset.sum_coe_sort (criticalProfiles (R - 1))]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [(oddProfileClasses_card R (Sum.inr ⟨q, hR⟩)).trans
        (markerClasses_eq_markerProfileClasses q.1)]

/-! ### The class estimates over a set of profiles -/

/-- The class estimate holds uniformly over any set of profiles of rank `R`. -/
theorem evenProfileClasses_subset_le :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ s ⊆ criticalProfiles R,
      ∑ p ∈ s, (criticalProfileClasses p : ℝ) ≤
        (binaryGaussianSum R : ℝ) * ∑ p ∈ s, (p.classWeight : ℝ) +
          K * (2 : ℝ) ^ (-(R : ℝ) / 64) * ((binaryGaussianSum R : ℝ) * classCoefficient R) := by
  obtain ⟨C, hC, N₁, -, hfull⟩ := criticalModelSubgroups_relative_error
  obtain ⟨A, hA, hcoef⟩ := perturbedClassCoefficient_le
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_rigidityBase_pow_le.and eventually_parameter_le)
  have hφ := euler_positive
  have hEGC := exceptionalGaussianConstant_pos
  have hH := halfLatticeGaussianSum_pos
  refine ⟨evenCriticalClassConstant A C, by unfold evenCriticalClassConstant; positivity,
    max (max N₁ N₂) 25, fun R hR s hs ↦ ?_⟩
  have hR₁ : N₁ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR₂ : N₂ ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR25 : 25 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨hP, ha⟩ := hN₂ R hR₂
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hB0 : 0 ≤ rigidityBase R := le_trans zero_le_one (one_le_rigidityBase R)
  have hKn : 0 ≤ criticalNoncanonicalConstant R (criticalClassParameter R) := by
    unfold criticalNoncanonicalConstant
    positivity
  have herr := criticalClassError_le hR25 hA.le hC.le hP
  have hsum := sum_profile_error_le (s := s)
    (fun p ↦ (criticalProfileClasses p : ℝ)) (fun p ↦ (p.classWeight : ℝ))
    (fun p ↦ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) (G := (binaryGaussianSum R : ℝ))
    (Z := 4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)))
    (V := C + exceptionalGaussianConstant / eulerProduct +
      criticalNoncanonicalConstant R (criticalClassParameter R)) fun p hp ↦ by
      have hpR := (mem_criticalProfiles R p).mp (hs hp)
      refine criticalProfileClasses_sub_le R p hpR (criticalClassParameter R) C ?_ (by omega)
        hP ha
      have h := hfull p (by rw [hpR]; exact hR₁)
      rw [hpR] at h
      exact h
  beta_reduce at hsum
  have hw : ∑ p ∈ s, (p.classWeight : ℝ) ≤ classCoefficient R :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦ classWeight_nonneg p
  have hwD : ∑ p ∈ s, (p.classWeight : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) ≤
      A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * classCoefficient R :=
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦
      mul_nonneg (classWeight_nonneg p) (by positivity)).trans (hcoef R)
  set Z : ℝ := 4 / eulerProduct *
      (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
    C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)) with hZdef
  set V : ℝ := C + exceptionalGaussianConstant / eulerProduct +
      criticalNoncanonicalConstant R (criticalClassParameter R) with hVdef
  have hZ : 0 ≤ Z := by
    rw [hZdef]
    positivity
  have hV : 0 ≤ V := by
    rw [hVdef]
    positivity
  have habs := (abs_le.mp hsum).2
  have t1 := mul_le_mul_of_nonneg_left hw (mul_nonneg hG.le hZ)
  have t2 := mul_le_mul_of_nonneg_left hwD (mul_nonneg hG.le hV)
  have t4 := mul_le_mul_of_nonneg_right herr (mul_nonneg hG.le (classCoefficient_pos R).le)
  have t3 : (binaryGaussianSum R : ℝ) * Z * classCoefficient R +
      (binaryGaussianSum R : ℝ) * V *
        (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * classCoefficient R) =
      (Z + V * (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16))) *
        ((binaryGaussianSum R : ℝ) * classCoefficient R) := by ring
  linarith

/-- The class estimate of the `S_3`-orbit profiles holds uniformly over any set of profiles of
rank `R - 1`. -/
theorem markerProfileClasses_subset_le :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ s ⊆ criticalProfiles (R - 1),
      ∑ p ∈ s, (markerProfileClasses p : ℝ) ≤
        (binaryGaussianSum R : ℝ) * ∑ p ∈ s, (p.classWeight : ℝ) +
          K * (2 : ℝ) ^ (-(R : ℝ) / 64) *
            ((binaryGaussianSum R : ℝ) * classCoefficient (R - 1)) := by
  obtain ⟨C, hC, N₁, -, hfull⟩ := criticalModelSubgroups_relative_error
  obtain ⟨A, hA, hcoef⟩ := perturbedClassCoefficient_le
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_rigidityBase_pow_le.and eventually_parameter_le)
  have hφ := euler_positive
  have hEGC := exceptionalGaussianConstant_pos
  have hH := halfLatticeGaussianSum_pos
  refine ⟨evenCriticalClassConstant (2 * A) C, by unfold evenCriticalClassConstant; positivity,
    max (max N₁ N₂) 25, fun R hR s hs ↦ ?_⟩
  have hR₁ : N₁ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR₂ : N₂ ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR25 : 25 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨hP, ha⟩ := hN₂ R hR₂
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hB0 : 0 ≤ rigidityBase R := le_trans zero_le_one (one_le_rigidityBase R)
  have hKn : 0 ≤ criticalNoncanonicalConstant R (criticalClassParameter R) := by
    unfold criticalNoncanonicalConstant
    positivity
  have hV0 : 0 ≤ C + exceptionalGaussianConstant / eulerProduct +
      criticalNoncanonicalConstant R (criticalClassParameter R) := by positivity
  have herr := criticalClassError_le hR25 (by positivity : (0 : ℝ) ≤ 2 * A) hC.le hP
  have hsum := sum_profile_error_le (s := s)
    (fun p ↦ (markerProfileClasses p : ℝ)) (fun p ↦ (p.classWeight : ℝ))
    (fun p ↦ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) (G := (binaryGaussianSum R : ℝ))
    (Z := 4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)))
    (V := C + exceptionalGaussianConstant / eulerProduct +
      criticalNoncanonicalConstant R (criticalClassParameter R)) fun p hp ↦ by
      have hpR := (mem_criticalProfiles (R - 1) p).mp (hs hp)
      have hqR : p.addC2.rank = R := by
        rw [CriticalProfile.addC2_rank, hpR]
        omega
      have h := hfull p.addC2 (by rw [hqR]; exact hR₁)
      rw [hqR] at h
      refine (markerProfileClasses_sub_le R p hqR (criticalClassParameter R) C h (by omega) hP
        ha).trans ?_
      have hD : (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8)) ≤
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        simp only [CriticalProfile.addC2, Nat.cast_add, Nat.cast_one]
        linarith
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD hV0))
        (mul_nonneg (classWeight_nonneg p) hG.le)
  beta_reduce at hsum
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
  have hw : ∑ p ∈ s, (p.classWeight : ℝ) ≤ classCoefficient (R - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦ classWeight_nonneg p
  have hwD : ∑ p ∈ s, (p.classWeight : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) ≤
      2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * classCoefficient (R - 1) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦
      mul_nonneg (classWeight_nonneg p) (by positivity)).trans ((hcoef (R - 1)).trans ?_)
    calc
      A * (2 : ℝ) ^ (-(3 * ((R - 1 : ℕ) : ℝ)) / 16) * classCoefficient (R - 1) ≤
          A * (2 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) * classCoefficient (R - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hA.le)
          (classCoefficient_pos (R - 1)).le
      _ = _ := by ring
  set Z : ℝ := 4 / eulerProduct *
      (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
    C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)) with hZdef
  set V : ℝ := C + exceptionalGaussianConstant / eulerProduct +
      criticalNoncanonicalConstant R (criticalClassParameter R) with hVdef
  have hZ : 0 ≤ Z := by
    rw [hZdef]
    positivity
  have habs := (abs_le.mp hsum).2
  have t1 := mul_le_mul_of_nonneg_left hw (mul_nonneg hG.le hZ)
  have t2 := mul_le_mul_of_nonneg_left hwD (mul_nonneg hG.le hV0)
  have t4 := mul_le_mul_of_nonneg_right herr
    (mul_nonneg hG.le (classCoefficient_pos (R - 1)).le)
  have t3 : (binaryGaussianSum R : ℝ) * Z * classCoefficient (R - 1) +
      (binaryGaussianSum R : ℝ) * V *
        (2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * classCoefficient (R - 1)) =
      (Z + V * (2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16))) *
        ((binaryGaussianSum R : ℝ) * classCoefficient (R - 1)) := by ring
  linarith

/-! ### The number of critical classes without an orbit of length 8 -/

theorem sum_filter_classWeight_noEight (R : ℕ) :
    ∑ p ∈ (criticalProfiles R).filter (fun p ↦ p.e8 = 0), (p.classWeight : ℝ) =
      noEightClassCoefficient R := by
  rw [Finset.sum_filter]
  rfl

theorem two_rpow_shift_le {R : ℕ} (hR : 1 ≤ R) :
    (2 : ℝ) ^ (-(1 / 8) * ((R - 1 : ℕ) : ℝ)) ≤ 2 * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  have hR1 : ((R - 1 : ℕ) : ℝ) = R - 1 := by
    rw [Nat.cast_sub hR, Nat.cast_one]
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  rw [hR1]
  calc (2 : ℝ) ^ (-(1 / 8) * ((R : ℝ) - 1)) ≤ (2 : ℝ) ^ (1 + -(R : ℝ) / 64) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]

/-- The classes of critical subgroups of `S_{2R}` without an orbit of length 8 number
`O(2^{-R/64} G_R c̃_R)`. -/
theorem evenCritical_noOrbitEight_classes_le :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin (2 * R))) ↦
          IsCriticalSubgroup (2 * R) H ∧
            ¬ ∃ x : Fin (2 * R), (MulAction.orbit H x).ncard = 8)) : ℝ) ≤
        K * (2 : ℝ) ^ (-(R : ℝ) / 64) * ((binaryGaussianSum R : ℝ) * classCoefficient R) := by
  obtain ⟨K₁, hK₁, N₁, hsub⟩ := evenProfileClasses_subset_le
  obtain ⟨D, hD, N₂, hnoEight⟩ := noEightClassCoefficient_le
  refine ⟨D + K₁, by positivity, max (max N₁ N₂) 1, le_max_right _ _, fun R hR ↦ ?_⟩
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hc := classCoefficient_pos R
  have h1 := card_critical_noOrbitEight_classes_even R
  rw [← Finset.sum_filter] at h1
  have h2 := hsub R (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR))
    ((criticalProfiles R).filter (fun p ↦ p.e8 = 0)) (Finset.filter_subset _ _)
  rw [sum_filter_classWeight_noEight] at h2
  have h3 := hnoEight R (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR))
  have e1 : (2 : ℝ) ^ (-(1 / 8) * (R : ℝ)) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : (binaryGaussianSum R : ℝ) * noEightClassCoefficient R ≤
      D * (2 : ℝ) ^ (-(R : ℝ) / 64) * ((binaryGaussianSum R : ℝ) * classCoefficient R) := by
    have g1 := mul_le_mul_of_nonneg_left h3 hG.le
    have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hD.le)
      (mul_nonneg hG.le hc.le)
    linarith
  linarith

/-- The classes of critical subgroups of `S_{2R+1}` without an orbit of length 8 number
`O(2^{-R/64} G_R (c̃_R + c̃_{R-1}))`. -/
theorem oddCritical_noOrbitEight_classes_le :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) ↦
          IsCriticalSubgroup (2 * R + 1) H ∧
            ¬ ∃ x : Fin (2 * R + 1), (MulAction.orbit H x).ncard = 8)) : ℝ) ≤
        K * (2 : ℝ) ^ (-(R : ℝ) / 64) *
          ((binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1))) := by
  obtain ⟨K₁, hK₁, N₁, hsub⟩ := evenProfileClasses_subset_le
  obtain ⟨K₂, hK₂, N₂, hmark⟩ := markerProfileClasses_subset_le
  obtain ⟨D, hD, N₃, hnoEight⟩ := noEightClassCoefficient_le
  refine ⟨2 * D + K₁ + K₂, by positivity, max (max N₁ N₂) (N₃ + 1), by omega,
    fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := by omega
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hc := classCoefficient_pos R
  have hc' := classCoefficient_pos (R - 1)
  have h1 := card_critical_noOrbitEight_classes_odd R (by omega)
  rw [← Finset.sum_filter, ← Finset.sum_filter] at h1
  have h2 := hsub R (by omega) ((criticalProfiles R).filter (fun p ↦ p.e8 = 0))
    (Finset.filter_subset _ _)
  rw [sum_filter_classWeight_noEight] at h2
  have h2' := hmark R (by omega) ((criticalProfiles (R - 1)).filter (fun p ↦ p.e8 = 0))
    (Finset.filter_subset _ _)
  rw [sum_filter_classWeight_noEight] at h2'
  have h3 := hnoEight R (by omega)
  have h3' := hnoEight (R - 1) (by omega)
  have e1 : (2 : ℝ) ^ (-(1 / 8) * (R : ℝ)) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e2 := two_rpow_shift_le hR1
  have h4 : (binaryGaussianSum R : ℝ) * noEightClassCoefficient R ≤
      D * (2 : ℝ) ^ (-(R : ℝ) / 64) * ((binaryGaussianSum R : ℝ) * classCoefficient R) := by
    have g1 := mul_le_mul_of_nonneg_left h3 hG.le
    have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hD.le)
      (mul_nonneg hG.le hc.le)
    linarith
  have h4' : (binaryGaussianSum R : ℝ) * noEightClassCoefficient (R - 1) ≤
      2 * D * (2 : ℝ) ^ (-(R : ℝ) / 64) *
        ((binaryGaussianSum R : ℝ) * classCoefficient (R - 1)) := by
    have g1 := mul_le_mul_of_nonneg_left h3' hG.le
    have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hD.le)
      (mul_nonneg hG.le hc'.le)
    linarith
  have hv : (0 : ℝ) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) := by positivity
  have g3 := mul_le_mul_of_nonneg_left hv (mul_nonneg hG.le hc'.le)
  have g4 : 0 ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) * ((binaryGaussianSum R : ℝ) * classCoefficient R) :=
    mul_nonneg hv (mul_nonneg hG.le hc.le)
  have g5 : 0 ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) *
      ((binaryGaussianSum R : ℝ) * classCoefficient (R - 1)) :=
    mul_nonneg hv (mul_nonneg hG.le hc'.le)
  have g6 := mul_le_mul_of_nonneg_left (le_refl ((2 : ℝ) ^ (-(R : ℝ) / 64))) hD.le
  nlinarith [mul_nonneg hD.le g4, mul_nonneg hD.le g5, mul_nonneg hK₁.le g5,
    mul_nonneg hK₂.le g4]

/-! ### The lower bounds for the class counts -/

theorem subgroupClassCount_even_half :
    ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      (binaryGaussianSum R : ℝ) * classCoefficient R ≤ 2 * subgroupClassCount (2 * R) := by
  obtain ⟨K, hK, N₁, -, h⟩ := evenCriticalClasses_relative_error
  obtain ⟨N₂, hN₂⟩ := eventually_small (K := K) (by norm_num : (0 : ℝ) < 1 / 64)
  refine ⟨max N₁ N₂, fun R hR ↦ ?_⟩
  have hpos : 0 < (binaryGaussianSum R : ℝ) * classCoefficient R :=
    mul_pos (by exact_mod_cast binaryGaussianSum_pos R) (classCoefficient_pos R)
  have hl := (abs_le.mp (h R (le_trans (le_max_left _ _) hR))).1
  have hs := hN₂ R (le_trans (le_max_right _ _) hR)
  have hx : (2 : ℝ) ^ (-(R : ℝ) / 64) = (2 : ℝ) ^ (-(1 / 64) * (R : ℝ)) := by
    congr 1
    ring
  rw [hx] at hl
  have hc : (Nat.card (EvenCriticalClasses R) : ℝ) ≤ subgroupClassCount (2 * R) := by
    exact_mod_cast (Finite.card_subtype_le _ : Nat.card (EvenCriticalClasses R) ≤ _)
  have hd : (1 / 2 : ℝ) ≤ (Nat.card (EvenCriticalClasses R) : ℝ) /
      ((binaryGaussianSum R : ℝ) * classCoefficient R) := by linarith
  rw [le_div_iff₀ hpos] at hd
  linarith

theorem subgroupClassCount_odd_half :
    ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      (binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1)) ≤
        2 * subgroupClassCount (2 * R + 1) := by
  obtain ⟨K, hK, N₁, -, h⟩ := subgroupClassCount_odd_lower
  obtain ⟨N₂, hN₂⟩ := eventually_small (K := K) (by norm_num : (0 : ℝ) < 1 / 64)
  refine ⟨max N₁ N₂, fun R hR ↦ ?_⟩
  have hpos : 0 < (binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1)) :=
    mul_pos (by exact_mod_cast binaryGaussianSum_pos R)
      (add_pos (classCoefficient_pos R) (classCoefficient_pos (R - 1)))
  have hl := h R (le_trans (le_max_left _ _) hR)
  have hs := hN₂ R (le_trans (le_max_right _ _) hR)
  have hx : (2 : ℝ) ^ (-(R : ℝ) / 64) = (2 : ℝ) ^ (-(1 / 64) * (R : ℝ)) := by
    congr 1
    ring
  rw [hx] at hl
  have hd : (1 / 2 : ℝ) ≤ (subgroupClassCount (2 * R + 1) : ℝ) /
      ((binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1))) := by
    linarith
  rw [le_div_iff₀ hpos] at hd
  linarith

theorem two_rpow_R_le {R n : ℕ} (hn : n ≤ 2 * R + 1) :
    (2 : ℝ) ^ (-(R : ℝ) / 64) ≤ 2 * (2 : ℝ) ^ (-(1 / 128) * (n : ℝ)) := by
  have hn' : (n : ℝ) ≤ 2 * R + 1 := by exact_mod_cast hn
  calc (2 : ℝ) ^ (-(R : ℝ) / 64) ≤ (2 : ℝ) ^ (1 + -(1 / 128) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 * (2 : ℝ) ^ (-(1 / 128) * (n : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]

/-- The classes of critical subgroups of `S_n` without an orbit of length 8 are an `O(2^{-n/128})`
fraction of all classes of subgroups. -/
theorem critical_noOrbitEight_classCount_le :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          IsCriticalSubgroup n H ∧ ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8)) : ℝ) ≤
        K * (2 : ℝ) ^ (-(1 / 128) * (n : ℝ)) * subgroupClassCount n := by
  obtain ⟨K₁, hK₁, N₁, -, he⟩ := evenCritical_noOrbitEight_classes_le
  obtain ⟨K₂, hK₂, N₂, -, ho⟩ := oddCritical_noOrbitEight_classes_le
  obtain ⟨N₃, he2⟩ := subgroupClassCount_even_half
  obtain ⟨N₄, ho2⟩ := subgroupClassCount_odd_half
  refine ⟨4 * (K₁ + K₂), by positivity, 2 * (max (max N₁ N₂) (max N₃ N₄)) + 2,
    fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 128) * (n : ℝ)) := by positivity
  obtain ⟨R, hRn | hRn⟩ := Nat.even_or_odd' n
  · subst hRn
    have hR1 : N₁ ≤ R := by omega
    have hR3 : N₃ ≤ R := by omega
    have hv := two_rpow_R_le (R := R) (n := 2 * R) (by omega)
    have hb := he R hR1
    have hl := he2 R hR3
    have hs : (0 : ℝ) ≤ subgroupClassCount (2 * R) := Nat.cast_nonneg _
    have hGc : 0 ≤ (binaryGaussianSum R : ℝ) * classCoefficient R :=
      mul_nonneg (by exact_mod_cast (binaryGaussianSum_pos R).le) (classCoefficient_pos R).le
    calc _ ≤ K₁ * (2 : ℝ) ^ (-(R : ℝ) / 64) * ((binaryGaussianSum R : ℝ) * classCoefficient R) :=
          hb
      _ ≤ K₁ * (2 * (2 : ℝ) ^ (-(1 / 128) * ((2 * R : ℕ) : ℝ))) *
            (2 * subgroupClassCount (2 * R)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv hK₁.le) hl hGc (by positivity)
      _ = 4 * K₁ * (2 : ℝ) ^ (-(1 / 128) * ((2 * R : ℕ) : ℝ)) * subgroupClassCount (2 * R) := by
          ring
      _ ≤ 4 * (K₁ + K₂) * (2 : ℝ) ^ (-(1 / 128) * ((2 * R : ℕ) : ℝ)) *
            subgroupClassCount (2 * R) := by
          apply mul_le_mul_of_nonneg_right _ hs
          apply mul_le_mul_of_nonneg_right _ hn0
          linarith
  · subst hRn
    have hR2 : N₂ ≤ R := by omega
    have hR4 : N₄ ≤ R := by omega
    have hv := two_rpow_R_le (R := R) (n := 2 * R + 1) le_rfl
    have hb := ho R hR2
    have hl := ho2 R hR4
    have hs : (0 : ℝ) ≤ subgroupClassCount (2 * R + 1) := Nat.cast_nonneg _
    have hGc : 0 ≤ (binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1)) :=
      mul_nonneg (by exact_mod_cast (binaryGaussianSum_pos R).le)
        (add_pos (classCoefficient_pos R) (classCoefficient_pos (R - 1))).le
    calc _ ≤ K₂ * (2 : ℝ) ^ (-(R : ℝ) / 64) *
            ((binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1))) := hb
      _ ≤ K₂ * (2 * (2 : ℝ) ^ (-(1 / 128) * ((2 * R + 1 : ℕ) : ℝ))) *
            (2 * subgroupClassCount (2 * R + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv hK₂.le) hl hGc (by positivity)
      _ = 4 * K₂ * (2 : ℝ) ^ (-(1 / 128) * ((2 * R + 1 : ℕ) : ℝ)) *
            subgroupClassCount (2 * R + 1) := by ring
      _ ≤ 4 * (K₁ + K₂) * (2 : ℝ) ^ (-(1 / 128) * ((2 * R + 1 : ℕ) : ℝ)) *
            subgroupClassCount (2 * R + 1) := by
          apply mul_le_mul_of_nonneg_right _ hs
          apply mul_le_mul_of_nonneg_right _ hn0
          linarith

/-! ### The class fractions -/

theorem natCard_familyClasses_union_le {X : Type} [Finite X]
    (P Q₁ Q₂ : Subgroup (Equiv.Perm X) → Prop) (h : ∀ H, P H → Q₁ H ∨ Q₂ H) :
    Nat.card (familyClasses P) ≤ Nat.card (familyClasses Q₁) + Nat.card (familyClasses Q₂) := by
  have hsub : familyClasses P ⊆ familyClasses Q₁ ∪ familyClasses Q₂ := by
    rintro _ ⟨H, hH, rfl⟩
    rcases h H hH with h1 | h2
    · exact Or.inl ⟨H, h1, rfl⟩
    · exact Or.inr ⟨H, h2, rfl⟩
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)

/-- If the class form of T1 holds, then only an `O(2^{-cn})` fraction of the conjugacy classes of
subgroups of `S_n` have no orbit of length 8. -/
theorem classCount_no_orbit_eight_le_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8)) : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupClassCount n := by
  obtain ⟨c₁, K₁, hc₁, hK₁, N₁, hnon⟩ := noncriticalClassCount_le_of_classT1 hT
  obtain ⟨K₂, hK₂, N₂, hcrit⟩ := critical_noOrbitEight_classCount_le
  refine ⟨min c₁ (1 / 128), K₁ + K₂, lt_min hc₁ (by norm_num), by positivity, max N₁ N₂,
    fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : (0 : ℝ) ≤ subgroupClassCount n := Nat.cast_nonneg _
  have hu := natCard_familyClasses_union_le
    (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8)
    (fun H ↦ ¬ IsCriticalSubgroup n H)
    (fun H ↦ IsCriticalSubgroup n H ∧ ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8)
    (fun H hH ↦ by
      by_cases hc : IsCriticalSubgroup n H
      · exact Or.inr ⟨hc, hH⟩
      · exact Or.inl hc)
  have hu' : (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
      ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8)) : ℝ) ≤
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
        ¬ IsCriticalSubgroup n H)) : ℝ) +
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
        IsCriticalSubgroup n H ∧ ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8)) : ℝ) := by
    exact_mod_cast hu
  have h1 := hnon n (le_trans (le_max_left _ _) hn)
  have h2 := hcrit n (le_trans (le_max_right _ _) hn)
  have e1 : (2 : ℝ) ^ (-c₁ * (n : ℝ)) ≤ (2 : ℝ) ^ (-(min c₁ (1 / 128)) * (n : ℝ)) :=
    two_rpow_mono hn0 (min_le_left _ _)
  have e2 : (2 : ℝ) ^ (-(1 / 128) * (n : ℝ)) ≤ (2 : ℝ) ^ (-(min c₁ (1 / 128)) * (n : ℝ)) :=
    two_rpow_mono hn0 (min_le_right _ _)
  have f1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hK₁.le) hs
  have f2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hK₂.le) hs
  have heq : (K₁ + K₂) * (2 : ℝ) ^ (-(min c₁ (1 / 128)) * (n : ℝ)) * subgroupClassCount n =
      K₁ * (2 : ℝ) ^ (-(min c₁ (1 / 128)) * (n : ℝ)) * subgroupClassCount n +
        K₂ * (2 : ℝ) ^ (-(min c₁ (1 / 128)) * (n : ℝ)) * subgroupClassCount n := by ring
  linarith

/-- If the class form of T1 holds, then all but an `O(2^{-cn})` fraction of the conjugacy classes
of subgroups of `S_n` consist of subgroups with all orbits of length at most 8 and some orbit of
length 8. -/
theorem classCount_not_orbit_profile_le_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          ¬ ((∀ x : Fin n, (MulAction.orbit H x).ncard ≤ 8) ∧
            ∃ x : Fin n, (MulAction.orbit H x).ncard = 8))) : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupClassCount n := by
  obtain ⟨c₁, K₁, hc₁, hK₁, N₁, h1⟩ := classCount_orbit_gt_eight_le_of_classT1 hT
  obtain ⟨c₂, K₂, hc₂, hK₂, N₂, h2⟩ := classCount_no_orbit_eight_le_of_classT1 hT
  refine ⟨min c₁ c₂, K₁ + K₂, lt_min hc₁ hc₂, by positivity, max N₁ N₂, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : (0 : ℝ) ≤ subgroupClassCount n := Nat.cast_nonneg _
  have hu := natCard_familyClasses_union_le
    (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ ((∀ x : Fin n, (MulAction.orbit H x).ncard ≤ 8) ∧
      ∃ x : Fin n, (MulAction.orbit H x).ncard = 8))
    (fun H ↦ ∃ x : Fin n, 8 < (MulAction.orbit H x).ncard)
    (fun H ↦ ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8)
    (fun H hH ↦ by
      by_cases hle : ∀ x : Fin n, (MulAction.orbit H x).ncard ≤ 8
      · exact Or.inr fun h8 ↦ hH ⟨hle, h8⟩
      · obtain ⟨x, hx⟩ := not_forall.mp hle
        exact Or.inl ⟨x, not_le.mp hx⟩)
  have hu' : (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
      ¬ ((∀ x : Fin n, (MulAction.orbit H x).ncard ≤ 8) ∧
        ∃ x : Fin n, (MulAction.orbit H x).ncard = 8))) : ℝ) ≤
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
        ∃ x : Fin n, 8 < (MulAction.orbit H x).ncard)) : ℝ) +
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
        ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8)) : ℝ) := by
    exact_mod_cast hu
  have g1 := h1 n (le_trans (le_max_left _ _) hn)
  have g2 := h2 n (le_trans (le_max_right _ _) hn)
  have e1 : (2 : ℝ) ^ (-c₁ * (n : ℝ)) ≤ (2 : ℝ) ^ (-(min c₁ c₂) * (n : ℝ)) :=
    two_rpow_mono hn0 (min_le_left _ _)
  have e2 : (2 : ℝ) ^ (-c₂ * (n : ℝ)) ≤ (2 : ℝ) ^ (-(min c₁ c₂) * (n : ℝ)) :=
    two_rpow_mono hn0 (min_le_right _ _)
  have f1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hK₁.le) hs
  have f2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hK₂.le) hs
  have heq : (K₁ + K₂) * (2 : ℝ) ^ (-(min c₁ c₂) * (n : ℝ)) * subgroupClassCount n =
      K₁ * (2 : ℝ) ^ (-(min c₁ c₂) * (n : ℝ)) * subgroupClassCount n +
        K₂ * (2 : ℝ) ^ (-(min c₁ c₂) * (n : ℝ)) * subgroupClassCount n := by ring
  linarith

end SymmetricSubgroupAsymptotics
