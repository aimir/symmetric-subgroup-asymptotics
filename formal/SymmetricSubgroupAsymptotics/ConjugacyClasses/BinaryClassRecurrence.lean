module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.BinaryDirectClassSums
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.WideClassRow
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.RemainderClassFrontier
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.S16ResidualClasses
public import SymmetricSubgroupAsymptotics.Binary.BinaryNativeOwnerPartition
public import SymmetricSubgroupAsymptotics.Binary.Degree.BinaryDegree16NormalizerSaturatedDirect

@[expose] public section

/-!
# The class recurrence of the binary error family

The binary error family of degree `2N` consists of the fixed-point-free binary subgroups that are
not even-critical. Every member is assigned to the first of four owners: an orbit of size at least
`32` (`BinaryOriginalNoncriticalPhysical.physicalFamily`), the direct degree-eight family, the
direct degree-sixteen family, or the non-critical S16 residual
(`S16ResidualClasses.NonCriticalResidual`). The direct families are those of the subgroup count,
whose residual is the one with a class count (`eventually_nonCriticalResidual_classes_le`).

The first owner splits into the small pair degrees, the finite prefix degrees and the wide degrees,
with class menus (`physical_classRecurrence`). The direct families have class menus at `s = 0`
through the all-order moments of their selections (`DirectEightZero`, `DirectSixteenZero`). So at
`s = 0` the binary error ratio is at most a scalar plus a forward row against the class moment
ratios (`recurrence`). The rows decay exponentially (`kernel_decay`), and so does the scalar given
the coarse subgroup estimate (`scalar_decay`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.BinaryClassRecurrence

open OrderMoments ClassMenu

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

local instance normalOfSubtype {G : Type*} [Group G] (N : {N : Subgroup G // N.Normal}) :
    N.1.Normal := N.2

/-! ### General facts -/

private theorem orderMoment_zero_eq (n : ℕ) : orderMoment 0 n = subgroupCount n := by
  haveI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  unfold orderMoment subgroupCount
  simp only [pow_zero]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

/-- A family covered by two families has class sum at most the sum of theirs. -/
theorem familyClassSum_le_add {X : Type*} [Finite X] (s : ℕ)
    {F A B : Set (Subgroup (Equiv.Perm X))} (hcover : ∀ H ∈ F, H ∈ A ∨ H ∈ B) :
    familyClassSum s F ≤ familyClassSum s A + familyClassSum s B := by
  let T : Bool → Set (Subgroup (Equiv.Perm X)) := fun b => if b then B else A
  have hc := familyClassSum_union_le s F T (by
    intro H hH
    rcases hcover H hH with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩)
  simpa [T, add_comm] using hc

/-- At `s = 0` the class sum of any family is at most the number of classes it meets. -/
theorem familyClassSum_zero_le {X : Type*} [Finite X] (P : Subgroup (Equiv.Perm X) → Prop) :
    familyClassSum 0 {H | P H} ≤ Nat.card (familyClasses P) := by
  let Q : Subgroup (Equiv.Perm X) → Prop := fun H ↦ ∃ σ : Equiv.Perm X, P (relabelSubgroup σ H)
  have hQ : ∀ (σ : Equiv.Perm X) H, Q H → Q (relabelSubgroup σ H) := by
    rintro σ H ⟨τ, hτ⟩
    refine ⟨τ * σ⁻¹, ?_⟩
    rw [relabelSubgroup_mul, inv_mul_cancel_right]
    exact hτ
  have hPQ : {H | P H} ⊆ {H | Q H} := fun H hH ↦ ⟨1, by rw [relabelSubgroup_one]; exact hH⟩
  have hcl : familyClasses Q = familyClasses P := by
    ext c
    constructor
    · rintro ⟨H, ⟨σ, hσ⟩, rfl⟩
      exact ⟨relabelSubgroup σ H, hσ, subgroupConjClass_relabel σ H⟩
    · rintro ⟨H, hH, rfl⟩
      exact ⟨H, ⟨1, by rw [relabelSubgroup_one]; exact hH⟩, rfl⟩
  calc
    familyClassSum 0 {H | P H} ≤ familyClassSum 0 {H | Q H} := familyClassSum_mono 0 hPQ
    _ = Nat.card (familyClasses Q) := familyClassSum_zero_eq Q hQ
    _ = Nat.card (familyClasses P) := by rw [hcl]

/-- A decay in the degree gives a decay in the half-degree. -/
theorem eventually_double {f : ℕ → ℝ} {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (h : ∀ᶠ n : ℕ in atTop, f n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ))) :
    ∀ᶠ N : ℕ in atTop, f (2 * N) ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ)) := by
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop n0] with N hN
  apply (hn0 (2 * N) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith [mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) N)]

theorem exponentialDecay_double {f : ℕ → ℝ}
    (h : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, f n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      f (2 * N) ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ)) := by
  obtain ⟨C, κ, hC, hκ, hf⟩ := h
  exact ⟨C, κ, hC, hκ, eventually_double hC.le hκ hf⟩

/-! ### The direct families of the subgroup count at `s = 0` -/

theorem weightedSelection_zeroMoment_le {h : ℕ} {U : Subgroup (Equiv.Perm (Fin (2 * h)))}
    (C : BinaryOriginalWeightedPartialSelection U) (N : {N : Subgroup U // N.Normal}) (b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ 0 * C.momentWeight N J ^ q) ≤
      orderMoment 0 (b + q * C.prefixDegree N) := by
  simp only [pow_zero, one_mul]
  rw [orderMoment_zero_eq]
  exact C.moment_le N b q

theorem partialSelection_zeroMoment_le {h : ℕ} {U : Subgroup (Equiv.Perm (Fin (2 * h)))}
    (C : BinaryDegree16NormalizerSaturatedDirect.PartialSelection (h := h) (U := U))
    (N : {N : Subgroup U // N.Normal}) (b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ 0 * C.momentWeight N J ^ q) ≤
      orderMoment 0 (b + q * C.prefixDegree N) := by
  cases hC : C N with
  | none =>
    have hw : ∀ J : Subgroup (Equiv.Perm (Fin b)), C.momentWeight N J = 0 := by
      intro J
      simp only [BinaryDegree16NormalizerSaturatedDirect.PartialSelection.momentWeight, hC]
    have hp : C.prefixDegree N = 0 := by
      simp only [BinaryDegree16NormalizerSaturatedDirect.PartialSelection.prefixDegree, hC]
    simp only [hw, hp, mul_zero, add_zero]
    rw [orderMoment_eq_fintype_sum]
    cases q with
    | zero => simp only [pow_zero, mul_one, le_refl]
    | succ q =>
      simp only [zero_pow (Nat.succ_ne_zero q), mul_zero, Finset.sum_const_zero]
      positivity
  | some E =>
    have hw : ∀ J : Subgroup (Equiv.Perm (Fin b)), C.momentWeight N J = E.momentWeight J := by
      intro J
      simp only [BinaryDegree16NormalizerSaturatedDirect.PartialSelection.momentWeight, hC]
    have hp : C.prefixDegree N = E.prefixDegree := by
      simp only [BinaryDegree16NormalizerSaturatedDirect.PartialSelection.prefixDegree, hC]
    simp only [hw, hp, pow_zero, one_mul]
    rw [orderMoment_zero_eq]
    exact E.moment_le b q

namespace DirectEightZero

def scalar (n : ℕ) : ℝ :=
  menuScalar (fun _ : BinaryDegreeEightNormalizerSaturatedDirect.Action ↦ 4)
    BinaryDegreeEightNormalizerSaturatedDirect.action 0
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).prefixDegree A)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).liftConstant A)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).gapParameter A) n

def row (n m : ℕ) : ℝ :=
  menuRow (fun _ : BinaryDegreeEightNormalizerSaturatedDirect.Action ↦ 4)
    BinaryDegreeEightNormalizerSaturatedDirect.action 0
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).liftConstant A)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).gapParameter A) n m

theorem scalar_nonneg (n : ℕ) : 0 ≤ scalar n :=
  menuScalar_nonneg _ _ 0 _ _ _
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).liftConstant_nonneg A) n

theorem row_nonneg (n m : ℕ) : 0 ≤ row n m :=
  menuRow_nonneg _ _ 0 _ _
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).liftConstant_nonneg A) n m

theorem row_forward {n m : ℕ} (hnm : n ≤ m) : row n m = 0 :=
  menuRow_forward _ _ 0 _ _ (fun _ ↦ by norm_num) hnm

theorem classRecurrence (n : ℕ) (hn : 8 ≤ n) :
    familyClassSum 0 (BinaryDegreeEightNormalizerSaturatedDirect.directFamily n) /
        classBenchmark 0 n ≤
      scalar n + ∑ m ∈ Finset.range n, row n m * classMomentRatio 0 m :=
  menu_classRecurrence (fun _ : BinaryDegreeEightNormalizerSaturatedDirect.Action ↦ 4)
    BinaryDegreeEightNormalizerSaturatedDirect.action 0 n (fun _ ↦ hn) (fun _ ↦ by norm_num)
    (BinaryDegreeEightNormalizerSaturatedDirect.directFamily n)
    (fun i ↦ BinaryDegreeEightNormalizerSaturatedDirect.localPredicate i)
    (fun i ↦ BinaryDegreeEightNormalizerSaturatedDirect.localPredicate_natural i)
    (BinaryDegreeEightNormalizerSaturatedDirect.directFamily_cover hn)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).prefixDegree A)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).liftConstant A)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).gapParameter A)
    (fun i A J ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).momentWeight A J)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).liftConstant_nonneg A)
    (fun i A ↦ ((BinaryDegreeEightNormalizerSaturatedDirect.selection i).gapParameter_pos A).le)
    (fun i A J ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).original_envelope A J)
    (fun i A q ↦ weightedSelection_zeroMoment_le
      (BinaryDegreeEightNormalizerSaturatedDirect.selection i) A (n - 2 * 4) q)

theorem row_decay :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, row n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuRow_decay _ _ 0 _ _ (fun _ ↦ by norm_num)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).liftConstant_nonneg A)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).gapParameter_pos A)

theorem scalar_decay (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, scalar n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuScalar_decay _ _ 0 hcoarse _ _ _
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).liftConstant_nonneg A)
    (fun i A ↦ (BinaryDegreeEightNormalizerSaturatedDirect.selection i).gapParameter_pos A)

end DirectEightZero

namespace DirectSixteenZero

def scalar (n : ℕ) : ℝ :=
  menuScalar (fun _ : BinaryDegree16NormalizerSaturatedDirect.Action ↦ 8)
    BinaryDegree16NormalizerSaturatedDirect.action 0
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).prefixDegree A)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).liftConstant A)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).gapParameter A) n

def row (n m : ℕ) : ℝ :=
  menuRow (fun _ : BinaryDegree16NormalizerSaturatedDirect.Action ↦ 8)
    BinaryDegree16NormalizerSaturatedDirect.action 0
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).liftConstant A)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).gapParameter A) n m

theorem scalar_nonneg (n : ℕ) : 0 ≤ scalar n :=
  menuScalar_nonneg _ _ 0 _ _ _
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).liftConstant_nonneg A) n

theorem row_nonneg (n m : ℕ) : 0 ≤ row n m :=
  menuRow_nonneg _ _ 0 _ _
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).liftConstant_nonneg A) n m

theorem row_forward {n m : ℕ} (hnm : n ≤ m) : row n m = 0 :=
  menuRow_forward _ _ 0 _ _ (fun _ ↦ by norm_num) hnm

theorem classRecurrence (n : ℕ) (hn : 16 ≤ n) :
    familyClassSum 0 (BinaryDegree16PhysicalAnalyticClosure.directFamily n) /
        classBenchmark 0 n ≤
      scalar n + ∑ m ∈ Finset.range n, row n m * classMomentRatio 0 m :=
  menu_classRecurrence (fun _ : BinaryDegree16NormalizerSaturatedDirect.Action ↦ 8)
    BinaryDegree16NormalizerSaturatedDirect.action 0 n (fun _ ↦ hn) (fun _ ↦ by norm_num)
    (BinaryDegree16PhysicalAnalyticClosure.directFamily n)
    (fun i ↦ BinaryDegree16NormalizerSaturatedDirect.localPredicate i)
    (fun i ↦ BinaryDegree16NormalizerSaturatedDirect.localPredicate_natural i)
    (BinaryDegree16NormalizerSaturatedDirect.directFamily_cover hn)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).prefixDegree A)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).liftConstant A)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).gapParameter A)
    (fun i A J ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).momentWeight A J)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).liftConstant_nonneg A)
    (fun i A ↦ ((BinaryDegree16NormalizerSaturatedDirect.selection i).gapParameter_pos A).le)
    (fun i A J ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).original_envelope
      (BinaryDegree16NormalizerSaturatedDirect.localPredicate i)
      (BinaryDegree16NormalizerSaturatedDirect.selection_excluded i) A J)
    (fun i A q ↦ partialSelection_zeroMoment_le
      (BinaryDegree16NormalizerSaturatedDirect.selection i) A (n - 2 * 8) q)

theorem row_decay :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, row n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuRow_decay _ _ 0 _ _ (fun _ ↦ by norm_num)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).liftConstant_nonneg A)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).gapParameter_pos A)

theorem scalar_decay (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, scalar n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuScalar_decay _ _ 0 hcoarse _ _ _
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).liftConstant_nonneg A)
    (fun i A ↦ (BinaryDegree16NormalizerSaturatedDirect.selection i).gapParameter_pos A)

end DirectSixteenZero

/-! ### Subgroups with an orbit of size at least `32` -/

/-- The hot parts of the small pair and finite prefix menus. -/
def physicalScalar (s n : ℕ) : ℝ :=
  BinaryDirectClassSums.SmallPair.scalar s n + BinaryDirectClassSums.FinitePrefix.scalar s n

/-- The rows of the small pair, finite prefix and wide degrees. -/
def physicalRow (s n m : ℕ) : ℝ :=
  BinaryDirectClassSums.SmallPair.row s n m + BinaryDirectClassSums.FinitePrefix.row s n m +
    WideClassRow.classBinaryWideRow s n m

theorem physicalScalar_nonneg (s n : ℕ) : 0 ≤ physicalScalar s n :=
  add_nonneg (BinaryDirectClassSums.SmallPair.scalar_nonneg s n)
    (BinaryDirectClassSums.FinitePrefix.scalar_nonneg s n)

theorem physicalRow_nonneg (s n m : ℕ) : 0 ≤ physicalRow s n m :=
  add_nonneg (add_nonneg (BinaryDirectClassSums.SmallPair.row_nonneg s n m)
    (BinaryDirectClassSums.FinitePrefix.row_nonneg s n m))
    (WideClassRow.classBinaryWideRow_nonneg s n m)

theorem physicalRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : physicalRow s n m = 0 := by
  rw [physicalRow, BinaryDirectClassSums.SmallPair.row_forward s hnm,
    BinaryDirectClassSums.FinitePrefix.row_forward s hnm,
    WideClassRow.classBinaryWideRow_forward s hnm, add_zero, add_zero]

/-- The class recurrence of the subgroups with a binary orbit of size at least `32`. -/
theorem physical_classRecurrence (s n : ℕ) (hn : 2048 ≤ n) :
    familyClassSum s (BinaryOriginalNoncriticalPhysical.physicalFamily n) / classBenchmark s n ≤
      physicalScalar s n + ∑ m ∈ Finset.range n, physicalRow s n m * classMomentRatio s m := by
  have hB := classBenchmark_pos s n
  have h1 := familyClassSum_le_add s (F := BinaryOriginalNoncriticalPhysical.physicalFamily n)
    BinaryOriginalNoncriticalPhysical.cover
  have h2 := familyClassSum_le_add s (F := BinaryOriginalLargePhysical.physicalFamily n)
    BinaryOriginalLargePhysical.cover
  have hs := BinaryDirectClassSums.SmallPair.classRecurrence s n (by omega)
  have hp := BinaryDirectClassSums.FinitePrefix.classRecurrence s n hn
  have hw := WideClassRow.wide_classRecurrence s n
  have hsum : familyClassSum s (BinaryOriginalNoncriticalPhysical.physicalFamily n) /
        classBenchmark s n ≤
      familyClassSum s (BinaryOriginalSmallPairPhysical.physicalFamily n) / classBenchmark s n +
        familyClassSum s (BinaryOriginalFinitePrefixPhysical.physicalFamily n) /
          classBenchmark s n +
        familyClassSum s (BinaryOriginalWidePhysical.physicalFamily n) / classBenchmark s n := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hB.le
    linarith
  unfold physicalScalar physicalRow
  simp only [add_mul, Finset.sum_add_distrib]
  linarith

theorem physicalRow_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, physicalRow s n m) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have h := exponentialDecay_add
    (exponentialDecay_add (BinaryDirectClassSums.SmallPair.row_decay s)
      (BinaryDirectClassSums.FinitePrefix.row_decay s))
    (exponentialDecay_of_sixteenth (WideClassRow.classBinaryWideRow_decay s))
  simpa only [physicalRow, Finset.sum_add_distrib] using h

theorem physicalScalar_decay (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      physicalScalar s n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  exponentialDecay_add (BinaryDirectClassSums.SmallPair.scalar_decay s hcoarse)
    (BinaryDirectClassSums.FinitePrefix.scalar_decay s hcoarse)

/-! ### The four owners -/

/-- The non-critical S16 residual subgroups of degree `2N`. -/
abbrev Residual (N : ℕ) : Set (Subgroup (Equiv.Perm (Fin (2 * N)))) :=
  {H | S16ResidualClasses.NonCriticalResidual N H}

abbrev Owner (N : ℕ) :=
  BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N) ⊕
    (BinaryDegreeEightNormalizerSaturatedDirect.directFamily (2 * N) ⊕
      (BinaryDegree16PhysicalAnalyticClosure.directFamily (2 * N) ⊕ Residual N))

def underlying {N : ℕ} : Owner N → Subgroup (Equiv.Perm (Fin (2 * N)))
  | .inl H => H.1
  | .inr (.inl H) => H.1
  | .inr (.inr (.inl H)) => H.1
  | .inr (.inr (.inr H)) => H.1

/-- The first owner of each member of the binary error family. -/
def owner {N : ℕ} (H : OddMarkerClass.noncriticalClassFamily N) : Owner N := by
  by_cases hwide : H.1 ∈ BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N)
  · exact .inl ⟨H.1, hwide⟩
  by_cases h8 : H.1 ∈ BinaryDegreeEightNormalizerSaturatedDirect.directFamily (2 * N)
  · exact .inr (.inl ⟨H.1, h8⟩)
  by_cases h16 : H.1 ∈ BinaryDegree16PhysicalAnalyticClosure.directFamily (2 * N)
  · exact .inr (.inr (.inl ⟨H.1, h16⟩))
  have hres : BinaryS16CanonicalCarrierProfile.ResidualSector H.1 :=
    { binary := H.2.1.1
      noFixedPoints := H.2.1.2
      orbit_le := BinaryNativeOwnerPartition.orbit_le_sixteen_of_not_wide ⟨H.1, H.2⟩ hwide
      noDirect8 := h8
      noDirect16 := h16 }
  have hnc : S16ResidualClasses.NonCriticalResidual N H.1 := And.intro hres H.2.2
  exact .inr (.inr (.inr ⟨H.1, hnc⟩))

@[simp] theorem underlying_owner {N : ℕ} (H : OddMarkerClass.noncriticalClassFamily N) :
    underlying (owner H) = H.1 := by
  unfold owner
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem owner_injective {N : ℕ} : Function.Injective (owner (N := N)) := by
  intro H K h
  apply Subtype.ext
  calc
    H.1 = underlying (owner H) := (underlying_owner H).symm
    _ = underlying (owner K) := congrArg underlying h
    _ = K.1 := underlying_owner K

/-- The class sum of the binary error family splits over the four owners. -/
theorem binaryErrorClassSum_le (s N : ℕ) :
    RemainderClassFrontier.binaryErrorClassSum s N ≤
      familyClassSum s (BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N)) +
        familyClassSum s (BinaryDegreeEightNormalizerSaturatedDirect.directFamily (2 * N)) +
        familyClassSum s (BinaryDegree16PhysicalAnalyticClosure.directFamily (2 * N)) +
        familyClassSum s (Residual N) := by
  have hle := finsum_le_of_injective (f := owner (N := N)) owner_injective
    (v := fun H : OddMarkerClass.noncriticalClassFamily N ↦ classTerm s H.1)
    (w := fun z : Owner N ↦ classTerm s (underlying z))
    (fun _ ↦ classTerm_nonneg _ _) (fun H ↦ le_of_eq (by simp only [underlying_owner]))
  unfold RemainderClassFrontier.binaryErrorClassSum familyClassSum
  refine hle.trans (le_of_eq ?_)
  rw [finsum_sum_eq, finsum_sum_eq, finsum_sum_eq]
  simp only [underlying]
  ring

/-! ### The recurrence at `s = 0` -/

/-- The non-critical S16 residual, normalized by the class benchmark. -/
def residualScalar (s N : ℕ) : ℝ :=
  familyClassSum s (Residual N) / classBenchmark s (2 * N)

def scalar (N : ℕ) : ℝ :=
  residualScalar 0 N + physicalScalar 0 (2 * N) + DirectEightZero.scalar (2 * N) +
    DirectSixteenZero.scalar (2 * N)

def kernel (N m : ℕ) : ℝ :=
  physicalRow 0 (2 * N) m + DirectEightZero.row (2 * N) m + DirectSixteenZero.row (2 * N) m

theorem residualScalar_nonneg (s N : ℕ) : 0 ≤ residualScalar s N :=
  div_nonneg (familyClassSum_nonneg s _) (classBenchmark_pos s (2 * N)).le

theorem scalar_nonneg (N : ℕ) : 0 ≤ scalar N :=
  add_nonneg (add_nonneg (add_nonneg (residualScalar_nonneg 0 N) (physicalScalar_nonneg 0 _))
    (DirectEightZero.scalar_nonneg _)) (DirectSixteenZero.scalar_nonneg _)

theorem kernel_nonneg (N m : ℕ) : 0 ≤ kernel N m :=
  add_nonneg (add_nonneg (physicalRow_nonneg 0 _ m) (DirectEightZero.row_nonneg _ m))
    (DirectSixteenZero.row_nonneg _ m)

theorem kernel_forward {N m : ℕ} (h : 2 * N ≤ m) : kernel N m = 0 := by
  rw [kernel, physicalRow_forward 0 h, DirectEightZero.row_forward h,
    DirectSixteenZero.row_forward h, add_zero, add_zero]

/-- The class recurrence of the binary error family at `s = 0`. -/
theorem recurrence (N : ℕ) (hN : 1024 ≤ N) :
    RemainderClassFrontier.binaryErrorClassRatio 0 N ≤ scalar N +
      ∑ m ∈ Finset.range (2 * N), kernel N m * classMomentRatio 0 m := by
  have hb := div_le_div_of_nonneg_right (binaryErrorClassSum_le 0 N)
    (classBenchmark_pos 0 (2 * N)).le
  have hw := physical_classRecurrence 0 (2 * N) (by omega)
  have h8 := DirectEightZero.classRecurrence (2 * N) (by omega)
  have h16 := DirectSixteenZero.classRecurrence (2 * N) (by omega)
  simp only [add_div] at hb
  unfold RemainderClassFrontier.binaryErrorClassRatio scalar residualScalar
  simp only [kernel, add_mul, Finset.sum_add_distrib]
  linarith

/-- The forward rows have a uniform exponential rate in the half-degree. -/
theorem kernel_decay :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      (∑ m ∈ Finset.range (2 * N), kernel N m) ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ)) := by
  have h := exponentialDecay_double (exponentialDecay_add
    (exponentialDecay_add (physicalRow_decay 0) DirectEightZero.row_decay)
    DirectSixteenZero.row_decay)
  simpa only [kernel, Finset.sum_add_distrib] using h

/-- The non-critical S16 residual at `s = 0` is exponentially small. -/
theorem eventually_residualScalar_le :
    ∀ᶠ N : ℕ in atTop,
      residualScalar 0 N ≤ (2 : ℝ) ^ (-(S16LargeTailNumerics.rate / 2) * (N : ℝ)) := by
  filter_upwards [S16ResidualClasses.eventually_nonCriticalResidual_classes_le] with N hN
  have hB := classBenchmark_pos 0 (2 * N)
  unfold residualScalar
  rw [div_le_iff₀ hB]
  exact (familyClassSum_zero_le (S16ResidualClasses.NonCriticalResidual N)).trans hN

/-- Given the coarse subgroup estimate, the scalar is exponentially small. -/
theorem scalar_decay (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      scalar N ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ)) := by
  have hres : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      residualScalar 0 N ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ)) :=
    ⟨1, S16LargeTailNumerics.rate / 2, one_pos, half_pos S16LargeTailNumerics.rate_pos, by
      filter_upwards [eventually_residualScalar_le] with N hN
      rwa [one_mul]⟩
  have h := exponentialDecay_add (exponentialDecay_add (exponentialDecay_add hres
    (exponentialDecay_double (physicalScalar_decay 0 hcoarse)))
    (exponentialDecay_double (DirectEightZero.scalar_decay hcoarse)))
    (exponentialDecay_double (DirectSixteenZero.scalar_decay hcoarse))
  simpa only [scalar] using h

end SymmetricSubgroupAsymptotics.BinaryClassRecurrence

end
