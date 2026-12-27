module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.MarkerClassRecurrence
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddMarkerClasses
public import SymmetricSubgroupAsymptotics.OrderMoments.RemainderOrderFrontier

@[expose] public section

/-!
# The class remainder frontier

The class form of `RemainderOrderFrontier`. The remainder classes of degree `2N+ε` lie in the
positive-defect marker family, the zero-defect family, and the subgroups outside `Fits`
(`remainderClassMoment_le`). The positive family gives the class marker row
(`MarkerClassKernel`). In even degree the zero-defect family consists of noncritical binary
subgroups. In odd degree it lies in the singleton sector and the natural `S₃` marker sector.

A subgroup of the singleton sector is a noncritical binary subgroup `H` with one fixed point
added. That point is its only fixed point, so its normalizer fixes it and restricts injectively
into the normalizer of `H` (`card_normalizer_extension_le`). Summing over the `2N+1` choices of
the point cancels the extra factor of the factorial, so the singleton sector costs at most one
binary error class sum (`singleton_classSum_le`). With the natural marker sector
(`OddMarkerClass.natural_classSum_le`), the odd zero-defect family is at most `1 + 2N·3^s` times
the binary error class ratio (`oddZero_classRatio_le`). The result is
`remainderClassMomentRatio_le`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments

namespace RemainderClassFrontier

open RepeatedMarkerOwnerBound OddMarkerClass RepeatedMarkerOrbitProfiles

/-! ### The binary error class ratio -/

/-- The class sum of the noncritical binary subgroups of degree `2N`. -/
def binaryErrorClassSum (s N : ℕ) : ℝ := familyClassSum s (noncriticalClassFamily N)

/-- The binary error class sum over the class benchmark of degree `2N`. -/
def binaryErrorClassRatio (s N : ℕ) : ℝ := binaryErrorClassSum s N / classBenchmark s (2 * N)

theorem binaryErrorClassSum_nonneg (s N : ℕ) : 0 ≤ binaryErrorClassSum s N :=
  familyClassSum_nonneg s _

theorem binaryErrorClassRatio_nonneg (s N : ℕ) : 0 ≤ binaryErrorClassRatio s N :=
  div_nonneg (binaryErrorClassSum_nonneg s N) (classBenchmark_pos s _).le

/-! ### The singleton sector -/

/-- A permutation normalizing a subgroup with a unique fixed point fixes that point. -/
theorem fixes_of_mem_normalizer {X : Type*} (K : Subgroup (Equiv.Perm X)) (x : X)
    (huniq : ∀ y, (∀ k ∈ K, k y = y) → y = x) (hx : ∀ k ∈ K, k x = x)
    (g : Equiv.Perm X) (hg : g ∈ Subgroup.normalizer (K : Set (Equiv.Perm X))) : g x = x := by
  apply huniq
  intro k hk
  have hk' : g⁻¹ * k * g ∈ K := by
    have h := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) k).mp hk
    simpa only [inv_inv] using h
  have h1 := hx _ hk'
  simp only [Equiv.Perm.mul_apply] at h1
  have h2 := congrArg g h1
  simpa using h2

/-- Extending a subgroup without fixed points by one fixed point does not enlarge its
normalizer. -/
theorem card_normalizer_extension_le {α X : Type*} [Finite α] [Finite X]
    (e : X ≃ Option α) (x : X) (hx : e x = none) (H : Subgroup (Equiv.Perm α))
    (hfree : HasNoFixedPoints H) :
    Nat.card (Subgroup.normalizer
        ((H.map (SingletonExtension.extensionHom e) : Subgroup (Equiv.Perm X)) :
          Set (Equiv.Perm X))) ≤
      Nat.card (Subgroup.normalizer (H : Set (Equiv.Perm α))) := by
  set K := H.map (SingletonExtension.extensionHom e) with hK
  have hinj := SingletonExtension.extensionHom_injective e
  have hfix : ∀ k ∈ K, k x = x := by
    intro k hk
    obtain ⟨u, _, rfl⟩ := Subgroup.mem_map.mp hk
    exact SingletonExtension.extensionHom_fixes e x hx u
  have huniq : ∀ y, (∀ k ∈ K, k y = y) → y = x := by
    intro y hy
    by_contra hne
    obtain ⟨a, ha⟩ : ∃ a, e y = some a := by
      cases h : e y with
      | none => exact absurd (e.injective (h.trans hx.symm)) hne
      | some a => exact ⟨a, rfl⟩
    obtain ⟨u, hu⟩ := hfree a
    have hk := hy (SingletonExtension.extensionHom e u) (Subgroup.mem_map_of_mem _ u.2)
    rw [SingletonExtension.extensionHom_apply, ha, Option.map_some] at hk
    apply hu
    have h3 := congrArg e hk
    rw [Equiv.apply_symm_apply, ha] at h3
    exact Option.some_injective _ h3
  have hle : Subgroup.normalizer (K : Set (Equiv.Perm X)) ≤
      (Subgroup.normalizer (H : Set (Equiv.Perm α))).map (SingletonExtension.extensionHom e) := by
    intro g hg
    obtain ⟨a, rfl⟩ := SingletonExtension.exists_preimage_of_fixes e x hx g
      (fixes_of_mem_normalizer K x huniq hfix g hg)
    refine Subgroup.mem_map_of_mem _ ?_
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      have h1 : SingletonExtension.extensionHom e h ∈ K := Subgroup.mem_map_of_mem _ hh
      have h2 := (Subgroup.mem_normalizer_iff.mp hg _).mp h1
      rw [← map_inv, ← map_mul, ← map_mul] at h2
      exact (Subgroup.mem_map_iff_mem hinj).mp h2
    · intro hh
      have h1 : SingletonExtension.extensionHom e (a * h * a⁻¹) ∈ K :=
        Subgroup.mem_map_of_mem _ hh
      rw [map_mul, map_mul, map_inv] at h1
      have h2 := (Subgroup.mem_normalizer_iff.mp hg _).mpr h1
      exact (Subgroup.mem_map_iff_mem hinj).mp h2
  calc
    _ ≤ Nat.card ((Subgroup.normalizer (H : Set (Equiv.Perm α))).map
        (SingletonExtension.extensionHom e)) := Subgroup.card_le_of_le hle
    _ = _ := Subgroup.card_map_of_injective hinj

/-- The singleton sector costs at most one binary error class sum. -/
theorem singleton_classSum_le (N s : ℕ) :
    familyClassSum s (Set.range (fun H : NoncriticalBinaryOddSingleton.Family N ↦ H.1)) ≤
      binaryErrorClassSum s N := by
  haveI := finite_subgroup_perm (X := Fin (2 * N + 1))
  haveI := finite_subgroup_perm (X := Fin (2 * N))
  let decode : Fin (2 * N + 1) × NoncriticalBinarySubgroups N →
      Set.range (fun H : NoncriticalBinaryOddSingleton.Family N ↦ H.1) := fun z ↦
    ⟨(z.2.val).map (SingletonExtension.extensionHom (finSuccEquiv' z.1)),
      ⟨⟨_, z.1, z.2, rfl⟩, rfl⟩⟩
  have hdec : Function.Surjective decode := by
    rintro ⟨_, ⟨⟨_, x, f, rfl⟩, rfl⟩⟩
    exact ⟨(x, f), rfl⟩
  have h1 := finsum_le_of_surjective hdec
    (v := fun H : Set.range (fun H : NoncriticalBinaryOddSingleton.Family N ↦ H.1) ↦
      classTerm s H.1)
    (w := fun z : Fin (2 * N + 1) × NoncriticalBinarySubgroups N ↦
      (Nat.card (Subgroup.normalizer (z.2.val : Set (Equiv.Perm (Fin (2 * N))))) : ℝ) *
        (Nat.card z.2.val : ℝ) ^ s / ((2 * N + 1).factorial : ℝ))
    (fun _ ↦ by positivity)
    (fun z ↦ by
      change classTerm s ((z.2.val).map (SingletonExtension.extensionHom (finSuccEquiv' z.1))) ≤ _
      unfold classTerm
      rw [Subgroup.card_map_of_injective (SingletonExtension.extensionHom_injective _),
        Nat.card_perm, Nat.card_fin]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_normalizer_extension_le (finSuccEquiv' z.1) z.1 (finSuccEquiv'_at z.1)
        z.2.val z.2.2.1.2)
  refine h1.trans (le_of_eq ?_)
  change ∑ᶠ z : Fin (2 * N + 1) × NoncriticalBinarySubgroups N, _ =
    ∑ᶠ H : NoncriticalBinarySubgroups N, classTerm s H.1
  letI := Fintype.ofFinite (NoncriticalBinarySubgroups N)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  unfold classTerm
  rw [Nat.card_perm, Nat.card_fin, Nat.factorial_succ]
  have h0 : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : ((2 * N).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-! ### The zero-defect sectors -/

theorem evenZero_classSum_le (N s : ℕ) :
    familyClassSum s (Set.range (fun H : OrdinaryZeroFamily N 0 ↦ H.1)) ≤
      binaryErrorClassSum s N := by
  apply familyClassSum_mono
  rintro _ ⟨H, rfl⟩
  exact ⟨RepeatedMarkerZeroDefect.even_isFixedPointFreeBinary N H,
    RepeatedMarkerZeroDefect.even_notCritical N H⟩

theorem oddZero_classSum_le (N s : ℕ) :
    familyClassSum s (Set.range (fun H : OddZeroDefectCoverage.ZeroFamily N ↦ H.1)) ≤
      (1 + ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s) * binaryErrorClassSum s N := by
  let A : Bool → Set (Subgroup (Equiv.Perm (Fin (2 * N + 1)))) := fun b ↦
    bif b then naturalClassFamily N
    else Set.range (fun H : NoncriticalBinaryOddSingleton.Family N ↦ H.1)
  have hcover : ∀ H ∈ Set.range (fun H : OddZeroDefectCoverage.ZeroFamily N ↦ H.1),
      ∃ b, H ∈ A b := by
    rintro _ ⟨H, rfl⟩
    obtain ⟨z, hz⟩ := OddZeroDefectCoverage.mem_sector N H
    rcases z with K | K
    · exact ⟨false, K, hz⟩
    · exact ⟨true, K, hz⟩
  have h := familyClassSum_union_le s _ A hcover
  rw [Fintype.sum_bool] at h
  have hn : familyClassSum s (naturalClassFamily N) ≤
      ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s * binaryErrorClassSum s N := natural_classSum_le N s
  have hs := singleton_classSum_le N s
  refine h.trans ?_
  change familyClassSum s (naturalClassFamily N) +
    familyClassSum s (Set.range (fun H : NoncriticalBinaryOddSingleton.Family N ↦ H.1)) ≤ _
  linarith

theorem classBenchmark_even_le_odd (s N : ℕ) :
    classBenchmark s (2 * N) ≤ classBenchmark s (2 * N + 1) := by
  unfold classBenchmark
  have hh1 : halfDegree (2 * N + 1) = N := by unfold halfDegree; omega
  have hp1 : parity (2 * N + 1) = 1 := by unfold parity; omega
  have hh0 : halfDegree (2 * N) = N := by unfold halfDegree; omega
  have hp0 : parity (2 * N) = 0 := by unfold parity; omega
  rw [hh1, hp1, hh0, hp0]
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (weightedGaussianSum_pos s N).le)
  have h0 : classParityCoefficient s 0 N = classCriticalCoefficient s N := by
    unfold classParityCoefficient
    simp
  rw [h0]
  exact_mod_cast critical_le_classParity s 1 N

theorem evenZero_classRatio_le (N s : ℕ) :
    familyClassSum s (Set.range (fun H : OrdinaryZeroFamily N 0 ↦ H.1)) /
        classBenchmark s (2 * N + 0) ≤ binaryErrorClassRatio s N :=
  div_le_div_of_nonneg_right (evenZero_classSum_le N s) (classBenchmark_pos _ _).le

theorem oddZero_classRatio_le (N s : ℕ) :
    familyClassSum s (Set.range (fun H : OddZeroDefectCoverage.ZeroFamily N ↦ H.1)) /
        classBenchmark s (2 * N + 1) ≤
      (1 + ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s) * binaryErrorClassRatio s N := by
  unfold binaryErrorClassRatio
  rw [mul_div_assoc']
  calc
    _ ≤ ((1 + ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s) * binaryErrorClassSum s N) /
        classBenchmark s (2 * N + 1) :=
      div_le_div_of_nonneg_right (oddZero_classSum_le N s) (classBenchmark_pos _ _).le
    _ ≤ _ := div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (binaryErrorClassSum_nonneg s N)) (classBenchmark_pos _ _)
      (classBenchmark_even_le_odd s N)

/-! ### The positive family -/

theorem positive_classSum_le (N ε : ℕ) (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop)
    (s : ℕ) :
    familyClassSum s (Set.range (fun H : RepeatedMarkerIntrinsicPositive.Family N ε P ↦ H.1)) ≤
      familyClassSum s (MarkerClass.positiveClassFamily (BinaryExteriorOrbitMenu.points (2 * N + ε))
        (BinaryExteriorOrbitMenu.action (2 * N + ε)) N ε P) := by
  apply familyClassSum_mono
  rintro _ ⟨H, rfl⟩
  have h := (RepeatedMarkerIntrinsicPositive.toPositive N ε P H).2
  rw [RepeatedMarkerIntrinsicPositive.toPositive_val] at h
  exact h

theorem positive_classRatio_le (N ε : ℕ) (hε : ε ≤ 1)
    (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop) (s : ℕ) :
    familyClassSum s (Set.range (fun H : RepeatedMarkerIntrinsicPositive.Family N ε P ↦ H.1)) /
        classBenchmark s (2 * N + ε) ≤
      ∑ m ∈ Finset.range (2 * N + ε), MarkerClassKernel.kernel s N ε m * classMomentRatio s m :=
  (div_le_div_of_nonneg_right (positive_classSum_le N ε P s) (classBenchmark_pos _ _).le).trans
    (MarkerClassKernel.positiveClassFamily_div_benchmark_le_row
      (BinaryExteriorOrbitMenu.points (2 * N + ε)) (BinaryExteriorOrbitMenu.action (2 * N + ε))
      N ε hε P (BinaryExteriorOrbitMenu.action_isPGroup (2 * N + ε))
      (BinaryExteriorOrbitMenu.action_transitive (2 * N + ε))
      (BinaryExteriorOrbitMenu.action_separated (2 * N + ε))
      (BinaryExteriorOrbitMenu.point_card_ne_two (2 * N + ε)) s)

/-! ### The partition of the remainder -/

/-- The noncritical subgroups outside `Fits`. -/
def outsideClassFamily (N ε : ℕ) : Set (Subgroup (Equiv.Perm (Fin (2 * N + ε)))) :=
  {H | ¬ IsCriticalSubgroup (2 * N + ε) H ∧ ¬ Fits H}

/-- The class form of `outsideFitsOrderRatio`. -/
def outsideClassRatio (s N ε : ℕ) : ℝ :=
  familyClassSum s (outsideClassFamily N ε) / classBenchmark s (2 * N + ε)

theorem remainderClassMoment_le (s N ε : ℕ) :
    remainderClassMoment s (2 * N + ε) ≤
      familyClassSum s (Set.range (fun H : OrdinaryPositiveFamily N ε ↦ H.1)) +
        familyClassSum s (Set.range (fun H : OrdinaryZeroFamily N ε ↦ H.1)) +
        familyClassSum s (outsideClassFamily N ε) := by
  have hrem : remainderClassMoment s (2 * N + ε) =
      familyClassSum s {H | ¬ IsCriticalSubgroup (2 * N + ε) H} := rfl
  rw [hrem]
  have hcover : ∀ H ∈ {H : Subgroup (Equiv.Perm (Fin (2 * N + ε))) |
      ¬ IsCriticalSubgroup (2 * N + ε) H},
      ∃ i : Fin 3, H ∈ ![Set.range (fun H : OrdinaryPositiveFamily N ε ↦ H.1),
        Set.range (fun H : OrdinaryZeroFamily N ε ↦ H.1), outsideClassFamily N ε] i := by
    intro H hH
    by_cases hfit : Fits H
    · by_cases hd : 1 ≤ (orbitCount H 3 + orbitCount H 1 - ε) / 2
      · exact ⟨0, ⟨H, hfit, hd, hH⟩, rfl⟩
      · exact ⟨1, ⟨H, hfit, Nat.eq_zero_of_not_pos hd, hH⟩, rfl⟩
    · exact ⟨2, show H ∈ outsideClassFamily N ε from ⟨hH, hfit⟩⟩
  have h := familyClassSum_union_le s _ _ hcover
  rw [Fin.sum_univ_three] at h
  exact h

/-- The class form of `remainderOrderMomentRatio_le`. -/
theorem remainderClassMomentRatio_le (s N ε : ℕ) (hε : ε ≤ 1) :
    remainderClassMomentRatio s (2 * N + ε) ≤
      outsideClassRatio s N ε +
        (∑ m ∈ Finset.range (2 * N + ε), MarkerClassKernel.kernel s N ε m * classMomentRatio s m) +
        (if ε = 0 then 1 else 1 + ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s) * binaryErrorClassRatio s N := by
  have hpos := positive_classRatio_le N ε hε (fun H ↦ ¬ IsCriticalSubgroup (2 * N + ε) H) s
  have hzero : familyClassSum s (Set.range (fun H : OrdinaryZeroFamily N ε ↦ H.1)) /
      classBenchmark s (2 * N + ε) ≤
      (if ε = 0 then 1 else 1 + ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s) * binaryErrorClassRatio s N := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε with h | h
    · subst h
      simpa only [if_pos, one_mul] using evenZero_classRatio_le N s
    · subst h
      simpa only [one_ne_zero, if_false] using oddZero_classRatio_le N s
  have hB := classBenchmark_pos s (2 * N + ε)
  unfold remainderClassMomentRatio outsideClassRatio
  calc
    _ ≤ (familyClassSum s (Set.range (fun H : OrdinaryPositiveFamily N ε ↦ H.1)) +
        familyClassSum s (Set.range (fun H : OrdinaryZeroFamily N ε ↦ H.1)) +
        familyClassSum s (outsideClassFamily N ε)) / classBenchmark s (2 * N + ε) :=
      div_le_div_of_nonneg_right (remainderClassMoment_le s N ε) hB.le
    _ = _ := by rw [add_div, add_div]
    _ ≤ _ := by
      change familyClassSum s (Set.range (fun H : OrdinaryPositiveFamily N ε ↦ H.1)) /
        classBenchmark s (2 * N + ε) ≤ _ at hpos
      linarith

end RemainderClassFrontier

end SymmetricSubgroupAsymptotics

end
