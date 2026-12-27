module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.WeightedSmallTailClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.S16MixedProfile
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.S16LargeTailNumerics
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMenuRecurrence
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16PositiveResidualEstimate
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16JointOrbitData
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16DirectCertifiedOrbitProfile
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16DirectResidualPartition
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16DirectFixedSupportClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16FinalFibreClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16PositiveResidualOrderEstimate

@[expose] public section

/-!
# Classes of the non-critical residual subgroups, weighted by a power of their order

The residual sector of the order recurrence (`OrderMoments.S16CanonicalCarrierProfile`) asks
that every orbit of size eight or sixteen carries a carrier owner. Its subgroups of `S_{2N}` that
are not even-critical have class sum `Σ |N(H)| |H|^s / (2N)!` at most
`2^{-(rate/2) N} B̃_s(2N)` for large `N` (`eventually_weightedResidual_classSum_le`).

The argument is the one of `S16ResidualClasses` for this sector. Such a subgroup has positive old
support `C` and is full on a mixed profile with tail half-support `C`
(`OrderMixedProfile.exists_mixedProfile`). If `C ≤ √N/4` it has a small tail, and these classes
are bounded in `eventually_weightedSmallTail_classSum_le`. Otherwise its old support exceeds
`√N/4`, and the class sum is at most `((2N)!)^s` times the number of labelled subgroups
(`familyClassSum_le_card_mul`). These are counted by the fixed-support S16 encoding, whose bins
decay fast enough to pay `((2N)!)^s` and the factor between the labelled and the class benchmark
(`eventually_largeResidual_card_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical
open Filter

namespace SymmetricSubgroupAsymptotics

/-! ### Class sums against the number of subgroups -/

/-- The class sum of a family, weighted by `|H|^s`, is at most `|S_X|^s` times its size. -/
theorem familyClassSum_le_card_mul {X : Type} [Finite X] (s : ℕ)
    (F : Set (Subgroup (Equiv.Perm X))) :
    familyClassSum s F ≤ (Nat.card (Equiv.Perm X) : ℝ) ^ s * Nat.card F := by
  haveI := finite_subgroup_perm (X := X)
  letI : Fintype F := Fintype.ofFinite F
  unfold familyClassSum
  rw [finsum_eq_sum_of_fintype]
  have hterm : ∀ H : F, classTerm s H.1 ≤ (Nat.card (Equiv.Perm X) : ℝ) ^ s := by
    intro H
    have hH : (Nat.card H.1 : ℝ) ≤ Nat.card (Equiv.Perm X) := by
      exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
    exact (ClassMenu.classTerm_le_card_pow s H.1).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hH s)
  calc
    ∑ H : F, classTerm s H.1 ≤ ∑ _H : F, (Nat.card (Equiv.Perm X) : ℝ) ^ s :=
      Finset.sum_le_sum fun H _ ↦ hterm H
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      ring

/-- A family covered by two families has class sum at most the sum of theirs. -/
theorem familyClassSum_le_add_of_cover {X : Type} [Finite X] (s : ℕ)
    {F A B : Set (Subgroup (Equiv.Perm X))} (hcover : ∀ H ∈ F, H ∈ A ∨ H ∈ B) :
    familyClassSum s F ≤ familyClassSum s A + familyClassSum s B := by
  let T : Bool → Set (Subgroup (Equiv.Perm X)) := fun b => if b then B else A
  have hc := familyClassSum_union_le s F T (by
    intro H hH
    rcases hcover H hH with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩)
  simpa [T, add_comm] using hc

/-- `B̃_0(2N) ≤ B̃_s(2N)`. -/
theorem classBenchmark_zero_le_even (s N : ℕ) :
    classBenchmark 0 (2 * N) ≤ classBenchmark s (2 * N) := by
  rw [classBenchmark_even 0 N, classBenchmark_even s N]
  have hG : (OrderMoments.weightedGaussianSum 0 N : ℝ) ≤ OrderMoments.weightedGaussianSum s N := by
    rw [OrderMoments.weightedGaussianSum_zero]
    exact_mod_cast OrderMoments.binaryGaussianSum_le_weighted s N
  have hc : (classCriticalCoefficient 0 N : ℝ) ≤ classCriticalCoefficient s N := by
    have h : classCriticalCoefficient 0 N ≤ classCriticalCoefficient s N := by
      unfold classCriticalCoefficient
      have h1 : (1 : ℚ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
      apply OrderMoments.quarticCoefficient_mono (by norm_num) (by norm_num) (by norm_num) le_rfl
      · simp only [pow_zero]
        linarith
      · simp only [pow_zero]
        linarith
    exact_mod_cast h
  have hc0 : (0 : ℝ) ≤ classCriticalCoefficient 0 N := by
    exact_mod_cast classCriticalCoefficient_nonneg 0 N
  have hG0 : (0 : ℝ) ≤ OrderMoments.weightedGaussianSum s N := by
    exact_mod_cast (OrderMoments.weightedGaussianSum_pos s N).le
  exact mul_le_mul hG hc hc0 hG0

/-! ### Mixed profiles of the residual subgroups of the order recurrence -/

namespace OrderMixedProfile

open S16TailMenu S16MixedProfile BinaryS16CanonicalCarrierProfile

/-- The orbit data of a residual subgroup of the order recurrence, labelled by its
certificates. -/
def mixedData {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : OrderMoments.S16CanonicalCarrierProfile.ResidualSector H) :
    OrbitProfileFromOrbits.Data H mixedAction where
  label o := certificateLabel H (OrderMoments.S16DirectCertifiedOrbitProfile.profile H hH o)
  pointEquiv o :=
    (certificateChart H (OrderMoments.S16DirectCertifiedOrbitProfile.profile H hH o)).pointEquiv
  image_eq o :=
    (certificateChart H (OrderMoments.S16DirectCertifiedOrbitProfile.profile H hH o)).image_eq

/-- A sum over the orbits of a function of their labels, grouped by label. -/
theorem sum_label {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : OrderMoments.S16CanonicalCarrierProfile.ResidualSector H) (f : MixedLabel → ℕ) :
    ∑ o : Orbit H, f ((mixedData H hH).label o) =
      ∑ i, (mixedData H hH).multiplicity i * f i := by
  rw [← (mixedData H hH).orbitIndex.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin ((mixedData H hH).multiplicity i)) :
      (mixedData H hH).label ((mixedData H hH).orbitIndex ⟨i, j⟩) = i :=
    ((mixedData H hH).occurrence i j).2
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A residual subgroup of the order recurrence on `2N` points is full on a mixed profile
`(p, m)` whose critical rank and old support add up to `N`, and whose tail half-support is the
old support. -/
theorem exists_mixedProfile {N : ℕ} (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : OrderMoments.S16CanonicalCarrierProfile.ResidualSector H) :
    ∃ p : CriticalProfile, ∃ m : TailAction → ℕ,
      p.rank + OrderMoments.S16JointOrbitData.oldSupport H hH = N ∧
      ∑ i, m i * i.1.degree = 2 * OrderMoments.S16JointOrbitData.oldSupport H hH ∧
      ∃ e : OrbitProfilePoints mixedPoints (BinaryCarrierMixedProfile.multiplicity p m) ≃
          Fin (2 * N),
        OrbitProfileFullOn mixedAction e H := by
  have hsplit : ∑ o : Orbit H, criticalWeight ((mixedData H hH).label o) +
      OrderMoments.S16JointOrbitData.oldSupport H hH = N := by
    refine Eq.trans ?_ (OrderMoments.S16JointOrbitData.parameter_sum H hH)
    rw [OrderMoments.S16JointOrbitData.oldSupport, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ ↦
      (certificateParameter_eq H (OrderMoments.S16DirectCertifiedOrbitProfile.profile H hH o)).symm
  have htail : ∑ o : Orbit H, tailWeight ((mixedData H hH).label o) =
      2 * OrderMoments.S16JointOrbitData.oldSupport H hH := by
    rw [OrderMoments.S16JointOrbitData.oldSupport, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ ↦
      tailWeight_eq H (OrderMoments.S16DirectCertifiedOrbitProfile.profile H hH o)
  rw [sum_label, sum_criticalWeight] at hsplit
  rw [sum_label, sum_tailWeight] at htail
  refine ⟨profileOf (mixedData H hH).multiplicity, tailOf (mixedData H hH).multiplicity,
    hsplit, htail, ?_⟩
  rw [multiplicity_profileOf]
  exact ⟨(mixedData H hH).chart, (mixedData H hH).chart_full⟩

end OrderMixedProfile

/-! ### The non-critical residual subgroups -/

namespace WeightedResidualClasses

attribute [local instance] Fintype.ofFinite

open S16TailMenu S16MixedProfile S16TailFamilies S16SmallTail S16LargeTailNumerics
open BinaryCarrierActualDecoratedTransport BinaryCarrierParameterProfiles
open OrderMoments.S16DirectFixedSupportClosure OrderMoments.S16DirectResidualPartition
open BinaryS16PositiveResidualEstimate (decoratedTerm retainedBin_card_le supportIndex_card_le)

/-- The residual subgroups of `S_{2N}` of the order recurrence that are not even-critical. -/
def NonCriticalResidual (N : ℕ) (H : Subgroup (Equiv.Perm (Fin (2 * N)))) : Prop :=
  OrderMoments.S16CanonicalCarrierProfile.ResidualSector H ∧ ¬ IsEvenCriticalSubgroup N H

/-- A non-critical residual subgroup without a small tail has old support above `√N/4`. -/
theorem sqrt_lt_oldSupport {N : ℕ} {H : Subgroup (Equiv.Perm (Fin (2 * N)))}
    (hH : OrderMoments.S16CanonicalCarrierProfile.ResidualSector H)
    (hc : ¬ IsEvenCriticalSubgroup N H) (hs : ¬ SmallTail N H) :
    Real.sqrt N / 4 < (OrderMoments.S16JointOrbitData.oldSupport H hH : ℝ) := by
  have hpos : 0 < OrderMoments.S16JointOrbitData.oldSupport H hH :=
    (directPositive_or_isEvenCritical H hH).resolve_right hc
  by_contra hle
  replace hle := not_lt.mp hle
  obtain ⟨p, m, hrank, hm, e, he⟩ := OrderMixedProfile.exists_mixedProfile H hH
  exact hs ⟨OrderMoments.S16JointOrbitData.oldSupport H hH, hpos, hle, p,
    (mem_criticalProfiles _ _).mpr (by omega), m, mem_tailProfiles.mpr hm, e, he⟩

/-- The positive residual subgroups with old support above `√N/4`. -/
abbrev LargeResidual (N : ℕ) :=
  {H : DirectPositiveResidualFamily N // Real.sqrt N / 4 < (directOldSupport H : ℝ)}

/-- The support indices above `√N/4`. -/
abbrev LargeIndex (N : ℕ) := {C : SupportIndex N // Real.sqrt N / 4 < (C.1.1 : ℝ)}

theorem fixedSupport_card_le {N : ℕ} (hN : 4 ≤ N) (C : SupportIndex N) :
    (Nat.card (FixedSupportFamily N C) : ℝ) ≤
      exactBenchmark (2 * N) * ∑ b : RetainedBin N C.1.1, decoratedTerm N C.1.1 b := by
  haveI := finite_subgroup_perm (X := Fin (2 * N))
  have h := BinaryDegreeEightSixteenPhysicalEncoding.PhysicalEncoding.card_le_bound_mul_sum_of_keyFibre_subsingleton
    (hN := hN) (OrderMoments.S16DirectPhysicalEncoding.blocks C)
    (OrderMoments.S16DirectPhysicalTarget.target C)
    (fun d t ↦
      OrderMoments.S16DirectPhysicalEncoding.keyFibre_subsingleton_of_targetSubgroup_reflection C
        (OrderMoments.S16FinalFibreClosure.reflectsTargetSubgroup C) d t)
  have hreal : (Nat.card (FixedSupportFamily N C) : ℝ) ≤
      (((2 * N + 2) ^ (10 * (2 * C.1.1)) : ℕ) : ℝ) *
        ∑ b : RetainedBin N C.1.1,
          (Nat.card (PhysicalFamily (N - binSupport b.1) b.1.1.1 b.1.1.2 (Fin (2 * N))) : ℝ) := by
    exact_mod_cast h
  refine hreal.trans_eq ?_
  have he := (exactBenchmark_pos (2 * N)).ne'
  unfold decoratedTerm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  field_simp

theorem largeResidual_card_le {N : ℕ} (hN : 4 ≤ N) :
    (Nat.card (LargeResidual N) : ℝ) ≤
      exactBenchmark (2 * N) *
        ∑ C : LargeIndex N, ∑ b : RetainedBin N C.1.1.1, decoratedTerm N C.1.1.1 b := by
  haveI := finite_subgroup_perm (X := Fin (2 * N))
  let f : LargeResidual N → Σ C : LargeIndex N, FixedSupportFamily N C.1 :=
    fun H ↦ ⟨⟨supportIndex H.1, H.2⟩, ⟨H.1, rfl⟩⟩
  have hf : Function.Injective f := by
    have hcomp : (fun x : Σ C : LargeIndex N, FixedSupportFamily N C.1 ↦ x.2.1) ∘ f =
        fun H ↦ H.1 := rfl
    refine Function.Injective.of_comp (f := fun x : Σ C : LargeIndex N,
      FixedSupportFamily N C.1 ↦ x.2.1) ?_
    rw [hcomp]
    exact Subtype.val_injective
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at hcard
  calc (Nat.card (LargeResidual N) : ℝ)
      ≤ ∑ C : LargeIndex N, (Nat.card (FixedSupportFamily N C.1) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ C : LargeIndex N, exactBenchmark (2 * N) *
          ∑ b : RetainedBin N C.1.1.1, decoratedTerm N C.1.1.1 b :=
        Finset.sum_le_sum fun C _ ↦ fixedSupport_card_le hN C.1
    _ = _ := by rw [Finset.mul_sum]

/-- `((2N)!)^s ≤ 2^{(4s/log 2) N log(N + 2)}`. -/
theorem factorial_pow_le (s N : ℕ) (hN : 1 ≤ N) :
    ((Nat.factorial (2 * N) : ℕ) : ℝ) ^ s ≤
      (2 : ℝ) ^ (4 * (s : ℝ) / Real.log 2 * (N : ℝ) * Real.log ((N : ℝ) + 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : ((Nat.factorial (2 * N) : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (2 * N) := by
    have h := Nat.factorial_le_pow (2 * N)
    have h' : ((Nat.factorial (2 * N) : ℕ) : ℝ) ≤ (((2 * N) ^ (2 * N) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have h2 : ((Nat.factorial (2 * N) : ℕ) : ℝ) ^ s ≤ (2 * (N : ℝ)) ^ (2 * N * s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 s
  rw [BinaryMixtureNumerics.natpow_eq_two_rpow_log (2 * (N : ℝ)) (by linarith) (2 * N * s)] at h2
  refine h2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hL : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    have h := Real.log_le_log (by positivity)
      (show 2 * (N : ℝ) ≤ ((N : ℝ) + 2) ^ 2 by nlinarith only [hN0])
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hkey : ((2 * N * s : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) ≤
      4 * (s : ℝ) * N * Real.log ((N : ℝ) + 2) := by
    push_cast
    have hsN : (0 : ℝ) ≤ 2 * N * s := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hL hsN]
  calc
    ((2 * N * s : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) / Real.log 2 ≤
        4 * (s : ℝ) * N * Real.log ((N : ℝ) + 2) / Real.log 2 :=
      div_le_div_of_nonneg_right hkey hlog2.le
    _ = 4 * (s : ℝ) / Real.log 2 * (N : ℝ) * Real.log ((N : ℝ) + 2) := by ring

/-- The labelled subgroups with a large old support, times `((2N)!)^s`, against the class
benchmark. -/
theorem eventually_largeResidual_card_le (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ((Nat.factorial (2 * N) : ℕ) : ℝ) ^ s * Nat.card (LargeResidual N) ≤
      (2 : ℝ) ^ (-rate * (N : ℝ)) * classBenchmark 0 (2 * N) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set E₁ : ℝ := 4 * (s : ℝ) / Real.log 2 with hE₁
  have hE₁0 : 0 ≤ E₁ := by positivity
  have hE : (0 : ℝ) ≤ 18 / Real.log 2 + E₁ := by positivity
  filter_upwards [eventually_largeBin_le (18 / Real.log 2 + E₁) hE, eventually_ge_atTop 4]
    with N hlarge hN
  let Q18 : ℝ := (2 : ℝ) ^ ((18 / Real.log 2) * (N : ℝ) * Real.log ((N : ℝ) + 2))
  let Qs : ℝ := (2 : ℝ) ^ (E₁ * (N : ℝ) * Real.log ((N : ℝ) + 2))
  let Q : ℝ := (2 : ℝ) ^ ((18 / Real.log 2 + E₁) * (N : ℝ) * Real.log ((N : ℝ) + 2))
  have hQ : 0 < Q := by positivity
  have hQ18 : 0 < Q18 := by positivity
  have hQs : 0 < Qs := by positivity
  have hQQ : Q = Q18 * Qs := by
    simp only [Q, Q18, Qs]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  let q : ℝ := (2 : ℝ) ^ (-rate * (N : ℝ)) / Q
  have hq : 0 ≤ q := by positivity
  have hterm : ∀ C : LargeIndex N, ∀ b : RetainedBin N C.1.1.1,
      decoratedTerm N C.1.1.1 b ≤ q := by
    intro C b
    have hSle : binSupport b.1 ≤ N := binSupport_le b.1
    have hS : binSupport b.1 = 2 * b.1.1.1 + 4 * b.1.1.2 := rfl
    have hret := retained_quarter b
    have hsupp : Real.sqrt N / 16 < ((2 * b.1.1.1 + 4 * b.1.1.2 : ℕ) : ℝ) := by
      rw [← hS]
      have h1 : (C.1.1.1 : ℝ) ≤ 4 * (binSupport b.1 : ℝ) := by exact_mod_cast hret
      have h2 := C.2
      linarith
    have h := hlarge (N - binSupport b.1) b.1.1.1 b.1.1.2 C.1.1.1 (by omega) hsupp
      (by omega)
    rw [le_div_iff₀ hQ, mul_comm]
    unfold decoratedTerm
    rw [show 10 * (2 * C.1.1.1) = 20 * C.1.1.1 by ring]
    exact h
  have hsum : ∑ C : LargeIndex N, ∑ b : RetainedBin N C.1.1.1, decoratedTerm N C.1.1.1 b ≤
      ((N : ℝ) + 1) ^ 3 * q := by
    calc ∑ C : LargeIndex N, ∑ b : RetainedBin N C.1.1.1, decoratedTerm N C.1.1.1 b
        ≤ ∑ C : LargeIndex N, ∑ _b : RetainedBin N C.1.1.1, q :=
          Finset.sum_le_sum fun C _ ↦ Finset.sum_le_sum fun b _ ↦ hterm C b
      _ = ∑ C : LargeIndex N, (Nat.card (RetainedBin N C.1.1.1) : ℝ) * q := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑ _C : LargeIndex N, ((N : ℝ) + 1) ^ 2 * q :=
          Finset.sum_le_sum fun C _ ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast retainedBin_card_le N C.1.1.1) hq
      _ = (Nat.card (LargeIndex N) : ℝ) * (((N : ℝ) + 1) ^ 2 * q) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ((N : ℝ) + 1) * (((N : ℝ) + 1) ^ 2 * q) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h := (Nat.card_le_card_of_injective (Subtype.val : LargeIndex N → SupportIndex N)
            Subtype.val_injective).trans (supportIndex_card_le N)
          exact_mod_cast h
      _ = ((N : ℝ) + 1) ^ 3 * q := by ring
  have hbench := exactBenchmark_mul_le N
  have hfact : ((Nat.factorial (2 * N) : ℕ) : ℝ) ^ s ≤ Qs :=
    factorial_pow_le s N (by omega)
  have hcard := largeResidual_card_le (N := N) hN
  calc ((Nat.factorial (2 * N) : ℕ) : ℝ) ^ s * Nat.card (LargeResidual N)
      ≤ Qs * (exactBenchmark (2 * N) * (((N : ℝ) + 1) ^ 3 * q)) :=
        mul_le_mul hfact
          (hcard.trans (mul_le_mul_of_nonneg_left hsum (exactBenchmark_pos _).le))
          (Nat.cast_nonneg _) hQs.le
    _ = Qs * (exactBenchmark (2 * N) * ((N : ℝ) + 1) ^ 3) * q := by ring
    _ ≤ Qs * (Q18 * classBenchmark 0 (2 * N)) * q := by
        apply mul_le_mul_of_nonneg_right _ hq
        exact mul_le_mul_of_nonneg_left hbench hQs.le
    _ = (2 : ℝ) ^ (-rate * (N : ℝ)) * classBenchmark 0 (2 * N) * ((Q18 * Qs) / Q) := by
        simp only [q]
        ring
    _ = _ := by rw [hQQ, div_self (mul_pos hQ18 hQs).ne', mul_one]

/-- The non-critical residual subgroups of the order recurrence have class sum, weighted by
`|H|^s`, at most `2^{-(rate/2) N} B̃_s(2N)`. -/
theorem eventually_weightedResidual_classSum_le (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, familyClassSum s {H | NonCriticalResidual N H} ≤
      (2 : ℝ) ^ (-(rate / 2) * (N : ℝ)) * classBenchmark s (2 * N) := by
  filter_upwards [eventually_weightedSmallTail_classSum_le s, eventually_largeResidual_card_le s,
    eventually_ge_atTop ⌈2 / rate⌉₊] with N hsmall hlarge hN
  haveI := finite_subgroup_perm (X := Fin (2 * N))
  have hsplit := familyClassSum_le_add_of_cover s
    (F := {H | NonCriticalResidual N H}) (A := {H | SmallTail N H})
    (B := {H | NonCriticalResidual N H ∧ ¬ SmallTail N H}) (by
      intro H hH
      by_cases hs : SmallTail N H
      · exact Or.inl hs
      · exact Or.inr ⟨hH, hs⟩)
  have hcardB : Nat.card {H | NonCriticalResidual N H ∧ ¬ SmallTail N H} ≤
      Nat.card (LargeResidual N) := by
    refine Nat.card_le_card_of_injective
      (fun H : {H | NonCriticalResidual N H ∧ ¬ SmallTail N H} ↦
        have hH : NonCriticalResidual N H.1 ∧ ¬ SmallTail N H.1 := H.2
        (⟨⟨⟨H.1, hH.1.1⟩,
          (directPositive_or_isEvenCritical H.1 hH.1.1).resolve_right hH.1.2⟩,
          sqrt_lt_oldSupport hH.1.1 hH.1.2 hH.2⟩ : LargeResidual N)) ?_
    intro H K h
    have := congrArg (fun x : LargeResidual N ↦ x.1.1.1) h
    exact Subtype.ext this
  have hlargeB : familyClassSum s {H | NonCriticalResidual N H ∧ ¬ SmallTail N H} ≤
      (2 : ℝ) ^ (-rate * (N : ℝ)) * classBenchmark 0 (2 * N) := by
    refine (familyClassSum_le_card_mul s _).trans ?_
    rw [Nat.card_perm, Nat.card_fin]
    refine le_trans ?_ hlarge
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcardB) (by positivity)
  have hB0s := classBenchmark_zero_le_even s N
  have hBs := (classBenchmark_pos s (2 * N)).le
  have hr := rate_pos
  have hrate : rate ≤ 1 / 8 := by norm_num [rate]
  have hN' : 2 / rate ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hNr : 2 ≤ rate * N := by
    rw [div_le_iff₀ hr] at hN'
    linarith
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h8 : (2 : ℝ) ^ (-(N : ℝ) / 8) ≤ (2 : ℝ) ^ (-rate * (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hrate) hn0])
  have h2 : 2 * (2 : ℝ) ^ (-rate * (N : ℝ)) ≤ (2 : ℝ) ^ (-(rate / 2) * (N : ℝ)) := by
    calc 2 * (2 : ℝ) ^ (-rate * (N : ℝ)) = (2 : ℝ) ^ (1 + -rate * (N : ℝ)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-rate * (N : ℝ)) := by positivity
  calc familyClassSum s {H | NonCriticalResidual N H}
      ≤ familyClassSum s {H | SmallTail N H} +
          familyClassSum s {H | NonCriticalResidual N H ∧ ¬ SmallTail N H} := hsplit
    _ ≤ (2 : ℝ) ^ (-(N : ℝ) / 8) * classBenchmark s (2 * N) +
          (2 : ℝ) ^ (-rate * (N : ℝ)) * classBenchmark s (2 * N) :=
        add_le_add hsmall (hlargeB.trans (mul_le_mul_of_nonneg_left hB0s hpos))
    _ ≤ (2 * (2 : ℝ) ^ (-rate * (N : ℝ))) * classBenchmark s (2 * N) := by
        nlinarith only [mul_le_mul_of_nonneg_right h8 hBs]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hBs

end WeightedResidualClasses

end SymmetricSubgroupAsymptotics
