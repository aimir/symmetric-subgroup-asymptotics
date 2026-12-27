module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.S16SmallTailClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.S16LargeTailNumerics
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16PositiveResidualEstimate
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16DirectResidualPartition

@[expose] public section

/-!
# Classes of the non-critical S16 residual subgroups

The residual subgroups of `S_{2N}` that are not even-critical meet at most
`2^{-(rate/2) N} B~_0(2N)` conjugacy classes for large `N`
(`eventually_nonCriticalResidual_classes_le`).

Such a subgroup has positive old support `C`, and it is full on a mixed profile with tail
half-support `C` (`exists_mixedProfile`). If `C ≤ √N/4` it has a small tail, and these classes are
counted in `eventually_smallTail_classes_le`. Otherwise its old support exceeds `√N/4`
(`sqrt_lt_oldSupport`), and the classes are at most the labelled subgroups. These are counted by
the fixed-support S16 encoding. Every retained bin then has support above `√N/16`, so it decays
fast enough to pay the factor `(2N)!` between the labelled and the class benchmark
(`eventually_largeResidual_card_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical
open Filter

attribute [local instance] Fintype.ofFinite

namespace SymmetricSubgroupAsymptotics.S16ResidualClasses

open S16TailMenu S16MixedProfile S16TailFamilies S16SmallTail S16LargeTailNumerics
open BinaryS16CanonicalCarrierProfile BinaryS16ResidualPartition BinaryS16JointOrbitData
open BinaryCarrierActualDecoratedTransport BinaryCarrierParameterProfiles
open BinaryS16DirectFixedSupportClosure BinaryS16DirectResidualPartition
open BinaryS16PositiveResidualEstimate (decoratedTerm retainedBin_card_le supportIndex_card_le)

/-- The residual subgroups of `S_{2N}` that are not even-critical. -/
def NonCriticalResidual (N : ℕ) (H : Subgroup (Equiv.Perm (Fin (2 * N)))) : Prop :=
  ResidualSector H ∧ ¬ IsEvenCriticalSubgroup N H

/-- A non-critical residual subgroup without a small tail has old support above `√N/4`. -/
theorem sqrt_lt_oldSupport {N : ℕ} {H : Subgroup (Equiv.Perm (Fin (2 * N)))}
    (hH : ResidualSector H) (hc : ¬ IsEvenCriticalSubgroup N H) (hs : ¬ SmallTail N H) :
    Real.sqrt N / 4 < (oldSupport H hH : ℝ) := by
  have hpos : 0 < oldSupport H hH := (directPositive_or_isEvenCritical H hH).resolve_right hc
  by_contra hle
  replace hle := not_lt.mp hle
  obtain ⟨p, m, hrank, hm, e, he⟩ := exists_mixedProfile H hH
  exact hs ⟨oldSupport H hH, hpos, hle, p, (mem_criticalProfiles _ _).mpr (by omega), m,
    mem_tailProfiles.mpr hm, e, he⟩

/-! ### Labelled subgroups with a large old support -/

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
    (hN := hN) (BinaryS16DirectPhysicalEncoding.blocks C) (BinaryS16DirectPhysicalTarget.target C)
    (fun d t ↦ BinaryS16DirectPhysicalEncoding.keyFibre_subsingleton_of_targetSubgroup_reflection C
      (BinaryS16FinalFibreClosure.reflectsTargetSubgroup C) d t)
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

/-- The labelled subgroups with a large old support, against the class benchmark. -/
theorem eventually_largeResidual_card_le :
    ∀ᶠ N : ℕ in atTop, (Nat.card (LargeResidual N) : ℝ) ≤
      (2 : ℝ)^(-rate*(N : ℝ)) * classBenchmark 0 (2 * N) := by
  have hE : (0 : ℝ) ≤ 18 / Real.log 2 := by positivity
  filter_upwards [eventually_largeBin_le (18 / Real.log 2) hE, eventually_ge_atTop 4]
    with N hlarge hN
  let Q : ℝ := (2 : ℝ)^((18 / Real.log 2)*(N : ℝ)*Real.log ((N : ℝ)+2))
  have hQ : 0 < Q := by positivity
  let q : ℝ := (2 : ℝ)^(-rate*(N : ℝ)) / Q
  have hq : 0 ≤ q := by positivity
  have hterm : ∀ C : LargeIndex N, ∀ b : RetainedBin N C.1.1.1,
      decoratedTerm N C.1.1.1 b ≤ q := by
    intro C b
    have hSle : binSupport b.1 ≤ N := binSupport_le b.1
    have hS : binSupport b.1 = 2*b.1.1.1+4*b.1.1.2 := rfl
    have hret := retained_quarter b
    have hsupp : Real.sqrt N / 16 < ((2*b.1.1.1+4*b.1.1.2 : ℕ) : ℝ) := by
      rw [← hS]
      have h1 : (C.1.1.1 : ℝ) ≤ 4 * (binSupport b.1 : ℝ) := by exact_mod_cast hret
      have h2 := C.2
      linarith
    have h := hlarge (N - binSupport b.1) b.1.1.1 b.1.1.2 C.1.1.1 (by omega) hsupp
      (by omega)
    rw [le_div_iff₀ hQ, mul_comm]
    unfold decoratedTerm
    rw [show 10*(2*C.1.1.1) = 20*C.1.1.1 by ring]
    exact h
  have hsum : ∑ C : LargeIndex N, ∑ b : RetainedBin N C.1.1.1, decoratedTerm N C.1.1.1 b ≤
      ((N : ℝ)+1)^3 * q := by
    calc ∑ C : LargeIndex N, ∑ b : RetainedBin N C.1.1.1, decoratedTerm N C.1.1.1 b
        ≤ ∑ C : LargeIndex N, ∑ _b : RetainedBin N C.1.1.1, q :=
          Finset.sum_le_sum fun C _ ↦ Finset.sum_le_sum fun b _ ↦ hterm C b
      _ = ∑ C : LargeIndex N, (Nat.card (RetainedBin N C.1.1.1) : ℝ) * q := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑ _C : LargeIndex N, ((N : ℝ)+1)^2 * q :=
          Finset.sum_le_sum fun C _ ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast retainedBin_card_le N C.1.1.1) hq
      _ = (Nat.card (LargeIndex N) : ℝ) * (((N : ℝ)+1)^2 * q) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ((N : ℝ)+1) * (((N : ℝ)+1)^2 * q) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h := (Nat.card_le_card_of_injective (Subtype.val : LargeIndex N → SupportIndex N)
            Subtype.val_injective).trans
            (supportIndex_card_le N)
          exact_mod_cast h
      _ = ((N : ℝ)+1)^3 * q := by ring
  have hbench := exactBenchmark_mul_le N
  calc (Nat.card (LargeResidual N) : ℝ)
      ≤ exactBenchmark (2 * N) *
          ∑ C : LargeIndex N, ∑ b : RetainedBin N C.1.1.1, decoratedTerm N C.1.1.1 b :=
        largeResidual_card_le hN
    _ ≤ exactBenchmark (2 * N) * (((N : ℝ)+1)^3 * q) :=
        mul_le_mul_of_nonneg_left hsum (exactBenchmark_pos _).le
    _ = (exactBenchmark (2 * N) * ((N : ℝ)+1)^3) * q := by ring
    _ ≤ (Q * classBenchmark 0 (2 * N)) * q := mul_le_mul_of_nonneg_right hbench hq
    _ = (2 : ℝ)^(-rate*(N : ℝ)) * classBenchmark 0 (2 * N) := by
        simp only [q]
        field_simp

/-! ### Classes -/

theorem card_classes_le_card {X : Type} [Finite X] (P : Subgroup (Equiv.Perm X) → Prop) :
    Nat.card (familyClasses P) ≤ Nat.card {H // P H} := by
  haveI := finite_subgroup_perm (X := X)
  refine Nat.card_le_card_of_surjective
    (fun H : {H // P H} ↦ (⟨subgroupConjClass H.1, H.1, H.2, rfl⟩ : familyClasses P)) ?_
  rintro ⟨c, H, hH, rfl⟩
  exact ⟨⟨H, hH⟩, rfl⟩

/-- The classes of non-critical residual subgroups without a small tail are at most the
labelled subgroups with a large old support. -/
theorem card_largeClasses_le (N : ℕ) :
    Nat.card (familyClasses fun H ↦ NonCriticalResidual N H ∧ ¬ SmallTail N H) ≤
      Nat.card (LargeResidual N) := by
  haveI := finite_subgroup_perm (X := Fin (2 * N))
  refine (card_classes_le_card _).trans (Nat.card_le_card_of_injective
    (fun H ↦ ⟨⟨⟨H.1, H.2.1.1⟩, (directPositive_or_isEvenCritical H.1 H.2.1.1).resolve_right
      H.2.1.2⟩, sqrt_lt_oldSupport H.2.1.1 H.2.1.2 H.2.2⟩) ?_)
  intro H K h
  have := congrArg (fun x : LargeResidual N ↦ x.1.1.1) h
  exact Subtype.ext this

/-- The non-critical residual subgroups meet at most `2^{-(rate/2) N} B~_0(2N)` classes. -/
theorem eventually_nonCriticalResidual_classes_le :
    ∀ᶠ N : ℕ in atTop, (Nat.card (familyClasses (NonCriticalResidual N)) : ℝ) ≤
      (2 : ℝ)^(-(rate/2)*(N : ℝ)) * classBenchmark 0 (2 * N) := by
  filter_upwards [eventually_smallTail_classes_le, eventually_largeResidual_card_le,
    eventually_ge_atTop ⌈2 / rate⌉₊] with N hsmall hlarge hN
  haveI := finite_subgroup_perm (X := Fin (2 * N))
  have hsub : familyClasses (NonCriticalResidual N) ⊆
      familyClasses (SmallTail N) ∪
        familyClasses (fun H ↦ NonCriticalResidual N H ∧ ¬ SmallTail N H) := by
    rintro c ⟨H, hH, rfl⟩
    by_cases hs : SmallTail N H
    · exact Or.inl ⟨H, hs, rfl⟩
    · exact Or.inr ⟨H, ⟨hH, hs⟩, rfl⟩
  have hunion : Nat.card (familyClasses (NonCriticalResidual N)) ≤
      Nat.card (familyClasses (SmallTail N)) +
        Nat.card (familyClasses (fun H ↦ NonCriticalResidual N H ∧ ¬ SmallTail N H)) := by
    simp only [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hlarge' := (Nat.cast_le (α := ℝ)).mpr (card_largeClasses_le N)
  have hB := (classBenchmark_pos 0 (2 * N)).le
  have hr := rate_pos
  have hrate : rate ≤ 1/4 := by norm_num [rate]
  have hN' : 2 / rate ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hNr : 2 ≤ rate * N := by
    rw [div_le_iff₀ hr] at hN'
    linarith
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h4 : (2 : ℝ)^(-(N : ℝ)/4) ≤ (2 : ℝ)^(-rate*(N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h2 : 2 * (2 : ℝ)^(-rate*(N : ℝ)) ≤ (2 : ℝ)^(-(rate/2)*(N : ℝ)) := by
    calc 2 * (2 : ℝ)^(-rate*(N : ℝ)) = (2 : ℝ)^(1 + -rate*(N : ℝ)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (Nat.card (familyClasses (NonCriticalResidual N)) : ℝ)
      ≤ Nat.card (familyClasses (SmallTail N)) +
          Nat.card (familyClasses (fun H ↦ NonCriticalResidual N H ∧ ¬ SmallTail N H)) := by
        exact_mod_cast hunion
    _ ≤ (2 : ℝ)^(-(N : ℝ)/4) * classBenchmark 0 (2 * N) +
          (2 : ℝ)^(-rate*(N : ℝ)) * classBenchmark 0 (2 * N) :=
        add_le_add hsmall (hlarge'.trans hlarge)
    _ ≤ (2 * (2 : ℝ)^(-rate*(N : ℝ))) * classBenchmark 0 (2 * N) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hB

end SymmetricSubgroupAsymptotics.S16ResidualClasses
