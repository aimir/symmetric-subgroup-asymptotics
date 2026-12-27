module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassBenchmark
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddCriticalClassAsymptotic
public import SymmetricSubgroupAsymptotics.Markers.EvenCriticalLiteral
public import SymmetricSubgroupAsymptotics.Markers.OddCriticalLiteral
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedSums
public import SymmetricSubgroupAsymptotics.Analysis.Recurrence
public import SymmetricSubgroupAsymptotics.Analysis.AsymptoticTransfer

@[expose] public section

/-!
# Class sums

A uniformly random conjugacy class of subgroups of `S_n`, with a uniform member `G`, picks `G`
with probability `|N(G)| / (n! s̃_n)`. So the class analogue of `∑_G |G|^s` is the class sum
`∑_G |N(G)| |G|^s / n!` (`classMoment`). At `s = 0` it is the number `s̃_n` of conjugacy classes
of subgroups (`classMoment_zero`): by Burnside's lemma, for a family `F` closed under
relabelling, `∑_{G ∈ F} |N(G)| = n!` times the number of classes met by `F`
(`sum_card_normalizer_eq`).

The class sum splits into the critical subgroups and the remainder, as the count does
(`classMoment_partition`). At `s = 0` the critical part is the number of critical classes of
Appendix D (`criticalClassMoment_zero_even`, `criticalClassMoment_zero_odd`), so it is
`B̃_0(n) (1 + O(2^{-n/128}))` (`criticalClassMoment_relative_error`).

As for the count, a backward recurrence for the remainder with exponentially small scalar and row
sums gives `classMoment s n = B̃_s(n) (1 + O(2^{-cn}))` (`classMoment_asymptotic_of_recurrence`).
At `s = 0` the critical estimate is proved, so only the recurrence is needed
(`subgroupClassCount_asymptotic_of_recurrence`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

/-! ### Normalizers and relabelling -/

section Normalizers

variable {X : Type*}

theorem finite_subgroup_perm [Finite X] : Finite (Subgroup (Equiv.Perm X)) :=
  Finite.of_injective (fun H : Subgroup (Equiv.Perm X) ↦ (H : Set (Equiv.Perm X)))
    SetLike.coe_injective

theorem permCongr_symm_eq_conj (σ p : Equiv.Perm X) : σ.symm.permCongr p = σ⁻¹ * p * σ := by
  ext x
  simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- `σ` normalizes `H` exactly when relabelling by `σ` fixes `H`. -/
theorem mem_normalizer_iff_relabel (σ : Equiv.Perm X) (H : Subgroup (Equiv.Perm X)) :
    σ ∈ Subgroup.normalizer (H : Set (Equiv.Perm X)) ↔ relabelSubgroup σ H = H := by
  rw [Subgroup.mem_normalizer_iff'', SetLike.ext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [mem_relabelSubgroup, permCongr_symm_eq_conj]
  exact Iff.comm

theorem card_relabelSubgroup_eq {Y : Type*} (e : X ≃ Y) (H : Subgroup (Equiv.Perm X)) :
    Nat.card (relabelSubgroup e H) = Nat.card H :=
  (Nat.card_congr (e.permCongrHom.subgroupMap H).toEquiv).symm

/-- Relabelling keeps the order of the normalizer. -/
theorem card_normalizer_relabel {Y : Type*} (e : X ≃ Y) (H : Subgroup (Equiv.Perm X)) :
    Nat.card (Subgroup.normalizer (relabelSubgroup e H : Set (Equiv.Perm Y))) =
      Nat.card (Subgroup.normalizer (H : Set (Equiv.Perm X))) := by
  have hrel : relabelSubgroup e H = H.map e.permCongrHom.toMonoidHom := rfl
  rw [hrel, ← Subgroup.map_equiv_normalizer_eq H e.permCongrHom]
  exact (Nat.card_congr (e.permCongrHom.subgroupMap _).toEquiv).symm

end Normalizers

/-! ### Class terms and family sums -/

section Terms

variable {X : Type*}

/-- The class term `|N(H)| |H|^s / |Perm X|` of a subgroup. -/
def classTerm (s : ℕ) (H : Subgroup (Equiv.Perm X)) : ℝ :=
  (Nat.card (Subgroup.normalizer (H : Set (Equiv.Perm X))) : ℝ) * (Nat.card H : ℝ) ^ s /
    Nat.card (Equiv.Perm X)

theorem classTerm_nonneg (s : ℕ) (H : Subgroup (Equiv.Perm X)) : 0 ≤ classTerm s H := by
  unfold classTerm
  positivity

theorem classTerm_relabel (s : ℕ) {Y : Type*} (e : X ≃ Y) (H : Subgroup (Equiv.Perm X)) :
    classTerm s (relabelSubgroup e H) = classTerm s H := by
  unfold classTerm
  rw [card_normalizer_relabel, card_relabelSubgroup_eq, Nat.card_congr e.permCongr]

/-- The class sum of a family of subgroups. -/
def familyClassSum (s : ℕ) (F : Set (Subgroup (Equiv.Perm X))) : ℝ :=
  ∑ᶠ H : F, classTerm s H.1

theorem familyClassSum_nonneg (s : ℕ) (F : Set (Subgroup (Equiv.Perm X))) :
    0 ≤ familyClassSum s F :=
  finsum_nonneg fun H ↦ classTerm_nonneg s H.1

variable [Finite X]

theorem familyClassSum_mono (s : ℕ) {F A : Set (Subgroup (Equiv.Perm X))} (h : F ⊆ A) :
    familyClassSum s F ≤ familyClassSum s A := by
  haveI := finite_subgroup_perm (X := X)
  exact finsum_le_of_injective (f := Set.inclusion h) (Set.inclusion_injective h)
    (fun H ↦ classTerm_nonneg s H.1) (fun _ ↦ le_rfl)

/-- The union bound for class sums. -/
theorem familyClassSum_union_le (s : ℕ) {ι : Type*} [Fintype ι]
    (F : Set (Subgroup (Equiv.Perm X))) (A : ι → Set (Subgroup (Equiv.Perm X)))
    (hcover : ∀ H ∈ F, ∃ i, H ∈ A i) :
    familyClassSum s F ≤ ∑ i, familyClassSum s (A i) := by
  haveI := finite_subgroup_perm (X := X)
  let B : Set (Subgroup (Equiv.Perm X)) := {H | ∃ i, H ∈ A i}
  have hFB : familyClassSum s F ≤ familyClassSum s B :=
    familyClassSum_mono s (fun H hH ↦ hcover H hH)
  let f : (Σ i, A i) → B := fun d ↦ ⟨d.2.1, d.1, d.2.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨H, i, hi⟩
    exact ⟨⟨i, H, hi⟩, rfl⟩
  have hBA : familyClassSum s B ≤ ∑ᶠ d : (Σ i, A i), classTerm s d.2.1 :=
    finsum_le_of_surjective hf (fun d ↦ classTerm_nonneg s d.2.1) (fun _ ↦ le_rfl)
  rw [finsum_sigma_eq, finsum_eq_sum_of_fintype] at hBA
  exact hFB.trans hBA

end Terms

/-! ### Burnside's lemma for families closed under relabelling -/

section Burnside

variable {X : Type*} (P : Subgroup (Equiv.Perm X) → Prop)

/-- The conjugacy classes met by the subgroups satisfying `P`. -/
def familyClasses : Set (SubgroupConjClasses X) :=
  {c | ∃ H, P H ∧ subgroupConjClass H = c}

variable (hP : ∀ (σ : Equiv.Perm X) H, P H → P (relabelSubgroup σ H))

/-- Relabelling, as an action on a family closed under relabelling. -/
def relabelFamilyAction : MulAction (Equiv.Perm X) {H // P H} where
  smul σ H := ⟨relabelSubgroup σ H.1, hP σ H.1 H.2⟩
  one_smul H := Subtype.ext (relabelSubgroup_one H.1)
  mul_smul σ τ H := Subtype.ext (relabelSubgroup_mul σ τ H.1).symm

include hP in
/-- Burnside's lemma: over a family closed under relabelling, the normalizer orders sum to
`|Perm X|` times the number of classes met. -/
theorem sum_card_normalizer_eq [Finite X] :
    ∑ᶠ H : {H // P H}, (Nat.card (Subgroup.normalizer (H.1 : Set (Equiv.Perm X))) : ℝ) =
      Nat.card (Equiv.Perm X) * Nat.card (familyClasses P) := by
  classical
  haveI := finite_subgroup_perm (X := X)
  letI := relabelFamilyAction P hP
  letI : Fintype {H // P H} := Fintype.ofFinite _
  have hb := card_orbits_mul_card_eq_sum_stabilizer (A := Equiv.Perm X) (X := {H // P H})
  have hstab : ∀ H : {H // P H}, Nat.card (stabilizer (Equiv.Perm X) H) =
      Nat.card (Subgroup.normalizer (H.1 : Set (Equiv.Perm X))) := fun H ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦
      (mem_stabilizer_iff.trans Subtype.ext_iff).trans (mem_normalizer_iff_relabel σ H.1).symm)
  have horb : Nat.card (orbitRel.Quotient (Equiv.Perm X) {H // P H}) =
      Nat.card (familyClasses P) := by
    apply Nat.card_congr
    refine Equiv.ofBijective (fun q ↦ Quotient.liftOn q
      (fun H ↦ (⟨subgroupConjClass H.1, H.1, H.2, rfl⟩ : familyClasses P)) ?_) ⟨?_, ?_⟩
    · intro H K hHK
      obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hHK)
      apply Subtype.ext
      change subgroupConjClass H.1 = subgroupConjClass K.1
      rw [← hσ]
      exact subgroupConjClass_relabel σ K.1
    · intro q q'
      induction q using Quotient.inductionOn with
      | h H =>
        induction q' using Quotient.inductionOn with
        | h K =>
          intro h
          have hc : subgroupConjClass H.1 = subgroupConjClass K.1 := congrArg Subtype.val h
          obtain ⟨σ, hσ⟩ := (subgroupConjClass_eq_iff _ _).mp hc
          apply Quotient.sound
          apply MulAction.orbitRel_apply.mpr
          exact MulAction.mem_orbit_iff.mpr ⟨σ, Subtype.ext hσ⟩
    · rintro ⟨c, H, hH, rfl⟩
      exact ⟨Quotient.mk _ ⟨H, hH⟩, rfl⟩
  rw [finsum_eq_sum_of_fintype]
  have hsum : (∑ H : {H // P H},
      (Nat.card (Subgroup.normalizer (H.1 : Set (Equiv.Perm X))) : ℝ)) =
      ((∑ H : {H // P H}, Nat.card (stabilizer (Equiv.Perm X) H) : ℕ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun H _ ↦ by rw [hstab]
  rw [hsum, ← hb, horb]
  push_cast
  ring

include hP in
/-- At `s = 0` the class sum of a family closed under relabelling is the number of classes it
meets. -/
theorem familyClassSum_zero_eq [Finite X] :
    familyClassSum 0 {H | P H} = Nat.card (familyClasses P) := by
  classical
  haveI := finite_subgroup_perm (X := X)
  letI : Fintype {H // P H} := Fintype.ofFinite _
  have h := sum_card_normalizer_eq P hP
  rw [finsum_eq_sum_of_fintype] at h
  unfold familyClassSum classTerm
  simp only [pow_zero, mul_one]
  change ∑ᶠ H : {H // P H}, _ = _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_div, h]
  have hA : (0 : ℝ) < Nat.card (Equiv.Perm X) := by exact_mod_cast Nat.card_pos
  field_simp

end Burnside

/-- A relabelled member of a union of assembled profile families is again a member. -/
theorem assembledOrbitProfilesOn_relabel {τ ι : Type*} {Ω : ι → Type*} {m : τ → ι → ℕ}
    {P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop} {X : Type*}
    (σ : Equiv.Perm X) (J : AssembledOrbitProfilesOn m P X) :
    ∃ J' : AssembledOrbitProfilesOn m P X, J'.val = relabelSubgroup σ J.val := by
  obtain ⟨t, e, K, hK, hKJ⟩ := J.property
  exact ⟨⟨relabelSubgroup σ J.val, t, e.trans σ, K, hK, by
    rw [← relabelSubgroup_trans, hKJ]⟩, rfl⟩

/-! ### The class moments -/

/-- `∑ |N(H)| |H|^s / n!` over the subgroups `H` of `S_n`. -/
def classMoment (s n : ℕ) : ℝ :=
  ∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), classTerm s H

/-- The class sum over the critical subgroups of `S_n`. -/
def criticalClassMoment (s n : ℕ) : ℝ :=
  ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin n)) // IsCriticalSubgroup n H}, classTerm s H.1

/-- The class sum over the other subgroups of `S_n`. -/
def remainderClassMoment (s n : ℕ) : ℝ :=
  ∑ᶠ H : OrdinaryRemainderSubgroups n, classTerm s H.1

theorem classMoment_partition (s n : ℕ) :
    classMoment s n = criticalClassMoment s n + remainderClassMoment s n := by
  classical
  haveI := finite_subgroup_perm (X := Fin n)
  letI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  unfold classMoment criticalClassMoment remainderClassMoment OrdinaryRemainderSubgroups
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_subtype_add_sum_subtype (IsCriticalSubgroup n)
    (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ classTerm s H)).symm

theorem criticalClassMoment_nonneg (s n : ℕ) : 0 ≤ criticalClassMoment s n :=
  finsum_nonneg fun H ↦ classTerm_nonneg s H.1

theorem remainderClassMoment_nonneg (s n : ℕ) : 0 ≤ remainderClassMoment s n :=
  finsum_nonneg fun H ↦ classTerm_nonneg s H.1

/-- At `s = 0` the class sum is the number of conjugacy classes of subgroups. -/
theorem classMoment_zero (n : ℕ) : classMoment 0 n = subgroupClassCount n := by
  have h := familyClassSum_zero_eq (X := Fin n) (fun _ ↦ True) (fun _ _ _ ↦ trivial)
  have hsum : classMoment 0 n = familyClassSum 0 {H : Subgroup (Equiv.Perm (Fin n)) | True} :=
    (finsum_comp_equiv (Equiv.subtypeUnivEquiv (p := fun H : Subgroup (Equiv.Perm (Fin n)) ↦
      H ∈ {H : Subgroup (Equiv.Perm (Fin n)) | True}) fun _ ↦ trivial)
      (f := fun H ↦ classTerm 0 H)).symm
  rw [hsum, h]
  unfold subgroupClassCount
  congr 1
  apply Nat.card_congr
  refine Equiv.subtypeUnivEquiv fun c ↦ ?_
  induction c using Quotient.inductionOn with
  | h H => exact ⟨H, trivial, rfl⟩

/-- The critical classes of even degree are those of Appendix D. -/
theorem criticalClassMoment_zero_even (R : ℕ) :
    criticalClassMoment 0 (2 * R) = Nat.card (EvenCriticalClasses R) := by
  have hP : ∀ (σ : Equiv.Perm (Fin (2 * R))) H, IsCriticalSubgroup (2 * R) H →
      IsCriticalSubgroup (2 * R) (relabelSubgroup σ H) := by
    intro σ H hH
    obtain ⟨J, rfl⟩ := (isCriticalSubgroup_even_iff R H).mp hH
    obtain ⟨J', hJ'⟩ := assembledOrbitProfilesOn_relabel σ J
    exact (isCriticalSubgroup_even_iff R _).mpr ⟨J', hJ'⟩
  have h := familyClassSum_zero_eq (IsCriticalSubgroup (2 * R)) hP
  change familyClassSum 0 {H | IsCriticalSubgroup (2 * R) H} = _
  rw [h]
  congr 1
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun c ↦ ?_
  constructor
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨J, rfl⟩ := (isCriticalSubgroup_even_iff R H).mp hH
    exact ⟨J, rfl⟩
  · rintro ⟨J, rfl⟩
    exact ⟨J.val, (isCriticalSubgroup_even_iff R _).mpr ⟨J, rfl⟩, rfl⟩

/-- The critical classes of odd degree are those of Appendix D. -/
theorem criticalClassMoment_zero_odd (R : ℕ) :
    criticalClassMoment 0 (2 * R + 1) = Nat.card (OddCriticalClasses R) := by
  have hP : ∀ (σ : Equiv.Perm (Fin (2 * R + 1))) H, IsCriticalSubgroup (2 * R + 1) H →
      IsCriticalSubgroup (2 * R + 1) (relabelSubgroup σ H) := by
    intro σ H hH
    obtain ⟨J, rfl⟩ := (isCriticalSubgroup_odd_iff R H).mp hH
    obtain ⟨J', hJ'⟩ := assembledOrbitProfilesOn_relabel σ J
    exact (isCriticalSubgroup_odd_iff R _).mpr ⟨J', hJ'⟩
  have h := familyClassSum_zero_eq (IsCriticalSubgroup (2 * R + 1)) hP
  change familyClassSum 0 {H | IsCriticalSubgroup (2 * R + 1) H} = _
  rw [h]
  congr 1
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun c ↦ ?_
  constructor
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨J, rfl⟩ := (isCriticalSubgroup_odd_iff R H).mp hH
    exact ⟨J, rfl⟩
  · rintro ⟨J, rfl⟩
    exact ⟨J.val, (isCriticalSubgroup_odd_iff R _).mpr ⟨J, rfl⟩, rfl⟩

/-! ### Ratios -/

def classMomentRatio (s n : ℕ) : ℝ := classMoment s n / classBenchmark s n

def criticalClassMomentRatio (s n : ℕ) : ℝ := criticalClassMoment s n / classBenchmark s n

def remainderClassMomentRatio (s n : ℕ) : ℝ := remainderClassMoment s n / classBenchmark s n

theorem classMomentRatio_partition (s n : ℕ) :
    classMomentRatio s n = criticalClassMomentRatio s n + remainderClassMomentRatio s n := by
  unfold classMomentRatio criticalClassMomentRatio remainderClassMomentRatio
  rw [classMoment_partition, add_div]

theorem remainderClassMomentRatio_nonneg (s n : ℕ) : 0 ≤ remainderClassMomentRatio s n :=
  div_nonneg (remainderClassMoment_nonneg s n) (classBenchmark_pos s n).le

theorem classMomentRatio_nonneg (s n : ℕ) : 0 ≤ classMomentRatio s n := by
  rw [classMomentRatio_partition]
  exact add_nonneg (div_nonneg (criticalClassMoment_nonneg s n) (classBenchmark_pos s n).le)
    (remainderClassMomentRatio_nonneg s n)

theorem two_rpow_half_le (R n : ℕ) (hn : n ≤ 2 * R + 1) :
    (2 : ℝ) ^ (-(R : ℝ) / 64) ≤ 2 * (2 : ℝ) ^ (-(1 / 128 : ℝ) * (n : ℝ)) := by
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(1 / 128 : ℝ) * (n : ℝ)) =
      (2 : ℝ) ^ (1 + -(1 / 128 : ℝ) * (n : ℝ)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hn' : (n : ℝ) ≤ 2 * R + 1 := by exact_mod_cast hn
  linarith

/-- The critical classes at `s = 0`: `B̃_0(n) (1 + O(2^{-n/128}))`. -/
theorem criticalClassMoment_relative_error :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      |criticalClassMomentRatio 0 n - 1| ≤ A * (2 : ℝ) ^ (-a * (n : ℝ)) := by
  obtain ⟨K₁, hK₁, N₁, hN₁, h₁⟩ := evenCriticalClasses_relative_error
  obtain ⟨K₂, hK₂, N₂, hN₂, h₂⟩ := oddCriticalClasses_relative_error
  refine ⟨2 * max K₁ K₂, 1 / 128, by positivity, by norm_num, 2 * (N₁ + N₂) + 2, ?_⟩
  intro n hn
  obtain ⟨R, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hR₁ : N₁ ≤ R := by omega
    have h := h₁ R hR₁
    unfold criticalClassMomentRatio
    rw [criticalClassMoment_zero_even, classBenchmark_zero_even]
    calc
      _ ≤ K₁ * (2 : ℝ) ^ (-(R : ℝ) / 64) := h
      _ ≤ max K₁ K₂ * (2 * (2 : ℝ) ^ (-(1 / 128 : ℝ) * ((2 * R : ℕ) : ℝ))) :=
        mul_le_mul (le_max_left _ _) (two_rpow_half_le R (2 * R) (by omega)) (by positivity)
          (by positivity)
      _ = _ := by ring
  · have hR₂ : N₂ ≤ R := by omega
    have hR : 0 < R := by omega
    have h := h₂ R hR₂
    unfold criticalClassMomentRatio
    rw [criticalClassMoment_zero_odd, classBenchmark_zero_odd R hR]
    calc
      _ ≤ K₂ * (2 : ℝ) ^ (-(R : ℝ) / 64) := h
      _ ≤ max K₁ K₂ * (2 * (2 : ℝ) ^ (-(1 / 128 : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) :=
        mul_le_mul (le_max_right _ _) (two_rpow_half_le R (2 * R + 1) le_rfl) (by positivity)
          (by positivity)
      _ = _ := by ring

/-! ### From a recurrence to the asymptotic -/

/-- The class analogue of `orderMoment_asymptotic_of_recurrence`: the critical estimate, the
recurrence for the remainder, and its exponential scalar and row bounds give
`classMoment s n = B̃_s(n) (1 + O(2^{-cn}))`. -/
theorem classMoment_asymptotic_of_recurrence (s : ℕ)
    {scalar : ℕ → ℝ} {kernel : ℕ → ℕ → ℝ} {N : ℕ} {c Cs Ck a A : ℝ}
    (hc : 0 < c) (hCs : 0 < Cs) (hCk : 0 ≤ Ck) (ha : 0 < a) (hA : 0 < A)
    (hcritical : ∀ n, N ≤ n →
      |criticalClassMomentRatio s n - 1| ≤ A * (2 : ℝ) ^ (-a * (n : ℝ)))
    (hkernel : ∀ n, N ≤ n → ∀ m ∈ Finset.range n, 0 ≤ kernel n m)
    (hrecurrence : ∀ n, N ≤ n → remainderClassMomentRatio s n ≤
      scalar n + ∑ m ∈ Finset.range n, kernel n m * classMomentRatio s m)
    (hscalar : ∀ n, N ≤ n → scalar n ≤ Cs * (2 : ℝ) ^ (-c * (n : ℝ)))
    (hrow : ∀ n, N ≤ n →
      (∑ m ∈ Finset.range n, kernel n m) ≤ Ck * (2 : ℝ) ^ (-c * (n : ℝ))) :
    ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |classMoment s n / classBenchmark s n - 1| ≤ K * (2 : ℝ) ^ (-c' * (n : ℝ)) := by
  have hpow : ∀ b : ℝ, 0 < b → ∀ n : ℕ, (2 : ℝ) ^ (-b * (n : ℝ)) ≤ 1 := by
    intro b hb n
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hscalarBound : ∀ n, N ≤ n → scalar n ≤ Cs := by
    intro n hn
    have h1 := hpow c hc n
    have h2 := hscalar n hn
    nlinarith
  have hcriticalBound : ∀ n, N ≤ n → criticalClassMomentRatio s n ≤ 1 + A := by
    intro n hn
    have h1 := (abs_le.mp (hcritical n hn)).2
    have h2 := hpow a ha n
    nlinarith
  obtain ⟨NE, hdecay⟩ :=
    Filter.eventually_atTop.mp (eventually_exponential_le_inv_rpow hc 1)
  let NC : ℕ := max N (max NE (max 1 ⌈2 * Ck⌉₊))
  have hN : N ≤ NC := le_max_left _ _
  have hNE : NE ≤ NC := (le_max_left NE _).trans (le_max_right N _)
  have hlarge : max 1 ⌈2 * Ck⌉₊ ≤ NC :=
    (le_max_right NE _).trans (le_max_right N _)
  have hcontract : ∀ n, NC ≤ n → (∑ m ∈ Finset.range n, kernel n m) ≤ (1 / 2 : ℝ) := by
    intro n hn
    have hnlarge := hlarge.trans hn
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hnlarge
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnC : 2 * Ck ≤ (n : ℝ) := (Nat.le_ceil (2 * Ck)).trans
      (by exact_mod_cast (le_max_right _ _).trans hnlarge)
    have he := hdecay n (hNE.trans hn)
    rw [Real.rpow_one] at he
    apply (hrow n (hN.trans hn)).trans
      ((mul_le_mul_of_nonneg_left he hCk).trans ?_)
    rw [mul_one_div]
    exact (div_le_iff₀ hnpos).mpr (by linarith)
  have hbounded := bounded_of_eventual_row_contraction
    (a := classMomentRatio s) (forcing := fun n ↦ criticalClassMomentRatio s n + scalar n)
    (N := NC) (B := 1 + A + Cs) (q := (1 / 2 : ℝ)) (classMomentRatio_nonneg s)
    (by linarith) (by norm_num) (fun n hn ↦ hkernel n (hN.trans hn))
    (fun n hn ↦ by
      have h1 := hcriticalBound n (hN.trans hn)
      have h2 := hscalarBound n (hN.trans hn)
      change criticalClassMomentRatio s n + scalar n ≤ 1 + A + Cs
      linarith)
    hcontract
    (fun n hn ↦ by
      rw [classMomentRatio_partition]
      linarith [hrecurrence n (hN.trans hn)])
  obtain ⟨c', K, hc', hK, herror⟩ := exponential_error_of_bounded_targets
    hc hCs hCk hbounded hkernel hrecurrence hscalar hrow
  refine ⟨min c' a, A + K, lt_min hc' ha, by positivity, N, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpa : (2 : ℝ) ^ (-a * (n : ℝ)) ≤ (2 : ℝ) ^ (-min c' a * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [min_le_right c' a])
  have hpc : (2 : ℝ) ^ (-c' * (n : ℝ)) ≤ (2 : ℝ) ^ (-min c' a * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [min_le_left c' a])
  change |classMomentRatio s n - 1| ≤ _
  calc
    |classMomentRatio s n - 1| =
        |(criticalClassMomentRatio s n - 1) + remainderClassMomentRatio s n| := by
      rw [classMomentRatio_partition]
      congr 1
      ring
    _ ≤ |criticalClassMomentRatio s n - 1| + |remainderClassMomentRatio s n| :=
      abs_add_le _ _
    _ = |criticalClassMomentRatio s n - 1| + remainderClassMomentRatio s n := by
      rw [abs_of_nonneg (remainderClassMomentRatio_nonneg s n)]
    _ ≤ A * (2 : ℝ) ^ (-a * (n : ℝ)) + K * (2 : ℝ) ^ (-c' * (n : ℝ)) :=
      add_le_add (hcritical n hn) (herror n hn)
    _ ≤ A * (2 : ℝ) ^ (-min c' a * (n : ℝ)) + K * (2 : ℝ) ^ (-min c' a * (n : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hpa hA.le)
        (mul_le_mul_of_nonneg_left hpc hK.le)
    _ = (A + K) * (2 : ℝ) ^ (-min c' a * (n : ℝ)) := by ring

/-- At `s = 0` the critical estimate is proved: a recurrence for the remainder classes with
exponentially small scalar and row sums gives `s̃_n = B̃_0(n) (1 + O(2^{-cn}))`. -/
theorem subgroupClassCount_asymptotic_of_recurrence
    {scalar : ℕ → ℝ} {kernel : ℕ → ℕ → ℝ} {N : ℕ} {c Cs Ck : ℝ}
    (hc : 0 < c) (hCs : 0 < Cs) (hCk : 0 ≤ Ck)
    (hkernel : ∀ n, N ≤ n → ∀ m ∈ Finset.range n, 0 ≤ kernel n m)
    (hrecurrence : ∀ n, N ≤ n → remainderClassMomentRatio 0 n ≤
      scalar n + ∑ m ∈ Finset.range n, kernel n m * classMomentRatio 0 m)
    (hscalar : ∀ n, N ≤ n → scalar n ≤ Cs * (2 : ℝ) ^ (-c * (n : ℝ)))
    (hrow : ∀ n, N ≤ n →
      (∑ m ∈ Finset.range n, kernel n m) ≤ Ck * (2 : ℝ) ^ (-c * (n : ℝ))) :
    ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |(subgroupClassCount n : ℝ) / classBenchmark 0 n - 1| ≤
        K * (2 : ℝ) ^ (-c' * (n : ℝ)) := by
  obtain ⟨A, a, hA, ha, NA, hcrit⟩ := criticalClassMoment_relative_error
  obtain ⟨c', K, hc', hK, N₀, h⟩ := classMoment_asymptotic_of_recurrence 0
    (N := max N NA) hc hCs hCk ha hA
    (fun n hn ↦ hcrit n ((le_max_right _ _).trans hn))
    (fun n hn ↦ hkernel n ((le_max_left _ _).trans hn))
    (fun n hn ↦ hrecurrence n ((le_max_left _ _).trans hn))
    (fun n hn ↦ hscalar n ((le_max_left _ _).trans hn))
    (fun n hn ↦ hrow n ((le_max_left _ _).trans hn))
  refine ⟨c', K, hc', hK, N₀, fun n hn ↦ ?_⟩
  rw [← classMoment_zero]
  exact h n hn

end SymmetricSubgroupAsymptotics

end
