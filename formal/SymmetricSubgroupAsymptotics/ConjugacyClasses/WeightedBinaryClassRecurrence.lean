module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.WeightedResidualClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassFrontierClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryNativeOrderRecurrence

@[expose] public section

/-!
# The class recurrence of the binary error family for every order weight

The binary error family of degree `2N` consists of the fixed-point-free binary subgroups that are
not even-critical. For the weight `|H|^s`, every member is assigned to the first of four owners of
the order recurrence (`OrderMoments.BinaryNativeOrderRecurrence`): an orbit of size at least `32`,
the order-weighted direct degree-eight family, the order-weighted direct degree-sixteen family, or
the non-critical residual of the carrier sector (`WeightedResidualClasses.NonCriticalResidual`).

The first three owners have class menus for every `s` (`physical_classRecurrence`,
`BinaryDirectClassSums`). The residual is exponentially small against the class benchmark
(`eventually_weightedResidual_classSum_le`). So the binary error ratio is at most a scalar plus a
forward row against the class moment ratios (`recurrence`), both exponentially small given the
coarse subgroup estimate. Through the binary coefficient this is a class forward estimate for the
binary frontier (`binaryFrontierClassEstimate`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.WeightedBinaryClassRecurrence

open OrderMoments ClassMenu RemainderClassFrontier ClassFrontierClosure

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

/-! ### The four owners -/

/-- The non-critical residual subgroups of the carrier sector of degree `2N`. -/
abbrev Residual (N : ℕ) : Set (Subgroup (Equiv.Perm (Fin (2 * N)))) :=
  {H | WeightedResidualClasses.NonCriticalResidual N H}

abbrev Owner (N : ℕ) :=
  BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N) ⊕
    (BinaryDegreeEightOrderDirect.directFamily (2 * N) ⊕
      (BinaryDegree16OrderDirect.directFamily (2 * N) ⊕ Residual N))

def underlying {N : ℕ} : Owner N → Subgroup (Equiv.Perm (Fin (2 * N)))
  | .inl H => H.1
  | .inr (.inl H) => H.1
  | .inr (.inr (.inl H)) => H.1
  | .inr (.inr (.inr H)) => H.1

/-- The first owner of each member of the binary error family. -/
def owner {N : ℕ} (H : OddMarkerClass.noncriticalClassFamily N) : Owner N := by
  by_cases hwide : H.1 ∈ BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N)
  · exact .inl ⟨H.1, hwide⟩
  by_cases h8 : H.1 ∈ BinaryDegreeEightOrderDirect.directFamily (2 * N)
  · exact .inr (.inl ⟨H.1, h8⟩)
  by_cases h16 : H.1 ∈ BinaryDegree16OrderDirect.directFamily (2 * N)
  · exact .inr (.inr (.inl ⟨H.1, h16⟩))
  have hres := BinaryNativeOrderRecurrence.residualSector_of_not_mem ⟨H.1, H.2⟩ hwide h8 h16
  have hnc : WeightedResidualClasses.NonCriticalResidual N H.1 := And.intro hres H.2.2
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
    binaryErrorClassSum s N ≤
      familyClassSum s (BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N)) +
        familyClassSum s (BinaryDegreeEightOrderDirect.directFamily (2 * N)) +
        familyClassSum s (BinaryDegree16OrderDirect.directFamily (2 * N)) +
        familyClassSum s (Residual N) := by
  have hle := finsum_le_of_injective (f := owner (N := N)) owner_injective
    (v := fun H : OddMarkerClass.noncriticalClassFamily N ↦ classTerm s H.1)
    (w := fun z : Owner N ↦ classTerm s (underlying z))
    (fun _ ↦ classTerm_nonneg _ _) (fun H ↦ le_of_eq (by simp only [underlying_owner]))
  unfold binaryErrorClassSum familyClassSum
  refine hle.trans (le_of_eq ?_)
  rw [finsum_sum_eq, finsum_sum_eq, finsum_sum_eq]
  simp only [underlying]
  ring

/-! ### The recurrence -/

/-- The non-critical residual, normalized by the class benchmark. -/
def residualScalar (s N : ℕ) : ℝ :=
  familyClassSum s (Residual N) / classBenchmark s (2 * N)

def scalar (s N : ℕ) : ℝ :=
  residualScalar s N + BinaryClassRecurrence.physicalScalar s (2 * N) +
    BinaryDirectClassSums.DegreeEight.scalar s (2 * N) +
    BinaryDirectClassSums.Degree16.scalar s (2 * N)

def kernel (s N m : ℕ) : ℝ :=
  BinaryClassRecurrence.physicalRow s (2 * N) m + BinaryDirectClassSums.DegreeEight.row s (2 * N) m +
    BinaryDirectClassSums.Degree16.row s (2 * N) m

theorem residualScalar_nonneg (s N : ℕ) : 0 ≤ residualScalar s N :=
  div_nonneg (familyClassSum_nonneg s _) (classBenchmark_pos s (2 * N)).le

theorem kernel_nonneg (s N m : ℕ) : 0 ≤ kernel s N m :=
  add_nonneg (add_nonneg (BinaryClassRecurrence.physicalRow_nonneg s _ m)
    (BinaryDirectClassSums.DegreeEight.row_nonneg s _ m))
    (BinaryDirectClassSums.Degree16.row_nonneg s _ m)

theorem kernel_forward (s : ℕ) {N m : ℕ} (h : 2 * N ≤ m) : kernel s N m = 0 := by
  rw [kernel, BinaryClassRecurrence.physicalRow_forward s h,
    BinaryDirectClassSums.DegreeEight.row_forward s h,
    BinaryDirectClassSums.Degree16.row_forward s h, add_zero, add_zero]

/-- The class recurrence of the binary error family. -/
theorem recurrence (s N : ℕ) (hN : 1024 ≤ N) :
    binaryErrorClassRatio s N ≤ scalar s N +
      ∑ m ∈ Finset.range (2 * N), kernel s N m * classMomentRatio s m := by
  have hb := div_le_div_of_nonneg_right (binaryErrorClassSum_le s N)
    (classBenchmark_pos s (2 * N)).le
  have hw := BinaryClassRecurrence.physical_classRecurrence s (2 * N) (by omega)
  have h8 := BinaryDirectClassSums.DegreeEight.classRecurrence s (2 * N) (by omega)
  have h16 := BinaryDirectClassSums.Degree16.classRecurrence s (2 * N) (by omega)
  simp only [add_div] at hb
  unfold binaryErrorClassRatio scalar residualScalar
  simp only [kernel, add_mul, Finset.sum_add_distrib]
  linarith

/-- The forward rows have a uniform exponential rate in the half-degree. -/
theorem kernel_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      (∑ m ∈ Finset.range (2 * N), kernel s N m) ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ)) := by
  have h := BinaryClassRecurrence.exponentialDecay_double (exponentialDecay_add
    (exponentialDecay_add (BinaryClassRecurrence.physicalRow_decay s)
      (BinaryDirectClassSums.DegreeEight.row_decay s))
    (BinaryDirectClassSums.Degree16.row_decay s))
  simpa only [kernel, Finset.sum_add_distrib] using h

/-- The non-critical residual is exponentially small. -/
theorem eventually_residualScalar_le (s : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      residualScalar s N ≤ (2 : ℝ) ^ (-(S16LargeTailNumerics.rate / 2) * (N : ℝ)) := by
  filter_upwards [WeightedResidualClasses.eventually_weightedResidual_classSum_le s] with N hN
  have hB := classBenchmark_pos s (2 * N)
  unfold residualScalar
  rw [div_le_iff₀ hB]
  exact hN

/-- Given the coarse subgroup estimate, the scalar is exponentially small. -/
theorem scalar_decay (s : ℕ) (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      scalar s N ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ)) := by
  have hres : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      residualScalar s N ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ)) :=
    ⟨1, S16LargeTailNumerics.rate / 2, one_pos, half_pos S16LargeTailNumerics.rate_pos, by
      filter_upwards [eventually_residualScalar_le s] with N hN
      rwa [one_mul]⟩
  have h := exponentialDecay_add (exponentialDecay_add (exponentialDecay_add hres
    (BinaryClassRecurrence.exponentialDecay_double
      (BinaryClassRecurrence.physicalScalar_decay s hcoarse)))
    (BinaryClassRecurrence.exponentialDecay_double
      (BinaryDirectClassSums.DegreeEight.scalar_decay s hcoarse)))
    (BinaryClassRecurrence.exponentialDecay_double
      (BinaryDirectClassSums.Degree16.scalar_decay s hcoarse))
  simpa only [scalar] using h

/-! ### The binary frontier -/

def binaryScalar (s n : ℕ) : ℝ :=
  binaryCoefficient s n * scalar s (halfDegree n)

def binaryKernel (s n m : ℕ) : ℝ :=
  binaryCoefficient s n * kernel s (halfDegree n) m

theorem binaryKernel_nonneg (s n m : ℕ) : 0 ≤ binaryKernel s n m :=
  mul_nonneg (binaryCoefficient_nonneg s n) (kernel_nonneg s _ _)

/-- The binary kernel vanishes from `2N` on, so its sums up to the degree stop at `2N`. -/
theorem sum_range_eq (s n : ℕ) (a : ℕ → ℝ) :
    (∑ m ∈ Finset.range n, kernel s (halfDegree n) m * a m) =
      ∑ m ∈ Finset.range (2 * halfDegree n), kernel s (halfDegree n) m * a m := by
  have hle : 2 * halfDegree n ≤ n := by unfold halfDegree; omega
  symm
  apply Finset.sum_subset (Finset.range_mono hle)
  intro m _ hm
  rw [kernel_forward s (by simpa using hm), zero_mul]

theorem binary_recurrence (s n : ℕ) (hn : 2048 ≤ n) :
    binaryFrontierClassRatio s n ≤
      binaryScalar s n + ∑ m ∈ Finset.range n, binaryKernel s n m * classMomentRatio s m := by
  have hN : 1024 ≤ halfDegree n := by unfold halfDegree; omega
  have h := recurrence s (halfDegree n) hN
  rw [← sum_range_eq] at h
  calc
    binaryFrontierClassRatio s n =
        binaryCoefficient s n * binaryErrorClassRatio s (halfDegree n) := rfl
    _ ≤ binaryCoefficient s n * (scalar s (halfDegree n) +
          ∑ m ∈ Finset.range n, kernel s (halfDegree n) m * classMomentRatio s m) :=
      mul_le_mul_of_nonneg_left h (binaryCoefficient_nonneg s n)
    _ = _ := by
      rw [mul_add, Finset.mul_sum]
      simp only [binaryScalar, binaryKernel, mul_assoc]

theorem binaryKernel_row_eq (s n : ℕ) :
    (∑ m ∈ Finset.range n, binaryKernel s n m) =
      binaryCoefficient s n * ∑ m ∈ Finset.range (2 * halfDegree n),
        kernel s (halfDegree n) m := by
  have hs := sum_range_eq s n (fun _ => 1)
  simp only [mul_one] at hs
  rw [← hs, Finset.mul_sum]
  rfl

/-- The binary frontier has a class forward estimate for every order weight. -/
noncomputable def binaryFrontierClassEstimate (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ClassForwardEstimate s (binaryFrontierClassRatio s) :=
  ClassForwardEstimate.ofDecay (binaryScalar s) (binaryKernel s) 2048 (binaryKernel_nonneg s)
    (binary_recurrence s)
    (halfDegree_decay (x := scalar s) (binaryCoefficient s)
      (A := 1 + 2 * (3 : ℝ) ^ s) (by positivity) (binaryCoefficient_nonneg s)
      (binaryCoefficient_le s) (scalar_decay s hcoarse))
    (by
      obtain ⟨C, κ, hC, hκ, h⟩ := halfDegree_decay
        (x := fun N => ∑ m ∈ Finset.range (2 * N), kernel s N m)
        (binaryCoefficient s) (A := 1 + 2 * (3 : ℝ) ^ s) (by positivity)
        (binaryCoefficient_nonneg s) (binaryCoefficient_le s) (kernel_decay s)
      refine ⟨C, κ, hC, hκ, h.mono fun n hn => ?_⟩
      rw [binaryKernel_row_eq]
      exact hn)

end SymmetricSubgroupAsymptotics.WeightedBinaryClassRecurrence

end
