module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassKernelRankMoments
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddClassOrderTransfer
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassStructureStatistics
public import SymmetricSubgroupAsymptotics.Counting.CriticalModelOrders
public import SymmetricSubgroupAsymptotics.GroupTheory.OrderStatistics

@[expose] public section

/-!
# The class model moments of `log₂` of the order

The canonical model subgroup of a profile `p` over a subspace `U` has order `2^{t + dim U}`, where
`t = d8 + e8` (`criticalCanonicalLift_card`). So, with the profile chosen with probability
proportional to its class weight and `U` uniformly, the class model mean of `log₂` of the order at
degree `2R` is `R/2 + E t`, and its second moment about `a` is
`(R/2 + E t - a)² + Var t + Var dim U` (`evenClassModelMean_logb`, `evenClassModelMean_logb_sq`).
At degree `2R + 1` the class model is the mixture of the rank-`R` profiles and the rank-`R - 1`
profiles with an `S_3` orbit, which multiplies the order by `3`, with weights `c̃_R` and `c̃_{R-1}`
(`oddClassModelMean_logb`, `oddClassModelMean_logb_sq`).

The class variance of a function of the order is its second moment about any `a` minus the
square of the distance from its class mean to `a` (`classInvariantSum_variance`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### The model sum of a function of the order -/

/-- The model sum of a function of the order over the subspaces `U` of `F_2^r`. -/
theorem criticalProfileModelSum_orderInvariant (p : CriticalProfile) {r : ℕ} (hr : p.rank = r)
    (g : ℕ → ℝ) :
    criticalProfileModelSum p (orderInvariant g) =
      ∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r k : ℝ) *
        g (2 ^ (p.kernelRank + k)) := by
  have h : criticalProfileModelSum p (orderInvariant g) =
      ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
        g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U)) := by
    unfold criticalProfileModelSum orderInvariant
    simp only [criticalCanonicalLift_card]
  rw [h, finsum_submodule_finrank p.rank (fun k ↦ g (2 ^ (p.kernelRank + k))), hr]

theorem binarySubspaceCount_eq_gaussianSum_real (r : ℕ) :
    (binarySubspaceCount r : ℝ) = (binaryGaussianSum r : ℝ) := by
  have h := binarySubspaceCount_eq_gaussianSum r
  exact_mod_cast h

/-! ### Class-weighted sums of the kernel rank -/

theorem classProfile_sum_linear (k : ℕ) (x : ℝ) :
    ∑ p ∈ criticalProfiles k, (p.classWeight : ℝ) * (x + p.kernelRank) =
      classCoefficient k * (x + classKernelRankMean k) := by
  have hc := (classCoefficient_pos k).ne'
  have hE : classCoefficient k * classKernelRankMean k =
      ∑ p ∈ criticalProfiles k, (p.classWeight : ℝ) * p.kernelRank := by
    unfold classKernelRankMean classProfileSum
    field_simp
  have hC : ∑ p ∈ criticalProfiles k, (p.classWeight : ℝ) = classCoefficient k := rfl
  have key : ∀ p : CriticalProfile, (p.classWeight : ℝ) * (x + p.kernelRank) =
      x * (p.classWeight : ℝ) + (p.classWeight : ℝ) * p.kernelRank := fun p ↦ by ring
  rw [Finset.sum_congr rfl (fun p _ ↦ key p), Finset.sum_add_distrib, ← Finset.mul_sum, hC, ← hE]
  ring

theorem classProfile_sum_sq (k : ℕ) (x : ℝ) :
    ∑ p ∈ criticalProfiles k, (p.classWeight : ℝ) * (x + p.kernelRank) ^ 2 =
      classCoefficient k * ((x + classKernelRankMean k) ^ 2 + classKernelRankVariance k) := by
  have hc := (classCoefficient_pos k).ne'
  have hV : classCoefficient k * classKernelRankVariance k =
      ∑ p ∈ criticalProfiles k,
        (p.classWeight : ℝ) * ((p.kernelRank : ℝ) - classKernelRankMean k) ^ 2 := by
    unfold classKernelRankVariance classProfileSum
    field_simp
  have hC : ∑ p ∈ criticalProfiles k, (p.classWeight : ℝ) = classCoefficient k := rfl
  have h0 := classProfile_sum_linear k (-classKernelRankMean k)
  rw [neg_add_cancel, mul_zero] at h0
  have key : ∀ p : CriticalProfile, (p.classWeight : ℝ) * (x + p.kernelRank) ^ 2 =
      (x + classKernelRankMean k) ^ 2 * (p.classWeight : ℝ) +
        2 * (x + classKernelRankMean k) *
          ((p.classWeight : ℝ) * (-classKernelRankMean k + p.kernelRank)) +
        (p.classWeight : ℝ) * ((p.kernelRank : ℝ) - classKernelRankMean k) ^ 2 :=
    fun p ↦ by ring
  rw [Finset.sum_congr rfl (fun p _ ↦ key p), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hC, h0, ← hV]
  ring

/-! ### The class model moments at even degree -/

/-- The class model mean of `log₂` of the order at degree `2R`. -/
theorem evenClassModelMean_logb (R : ℕ) :
    evenClassInvariantModelMean R (orderInvariant fun M ↦ Real.logb 2 M) =
      R / 2 + classKernelRankMean R := by
  have hc := (classCoefficient_pos R).ne'
  have hG : (binaryGaussianSum R : ℝ) ≠ 0 := by
    exact_mod_cast (binaryGaussianSum_pos R).ne'
  have hterm : ∀ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
      criticalProfileModelSum p (orderInvariant fun M ↦ Real.logb 2 M) =
      (binaryGaussianSum R : ℝ) * ((p.classWeight : ℝ) * ((R / 2 : ℝ) + p.kernelRank)) := by
    intro p hp
    rw [criticalProfileModelSum_orderInvariant p ((mem_criticalProfiles R p).mp hp)]
    have hk : ∀ k : ℕ, (binaryGaussianCoefficient R k : ℝ) *
        Real.logb 2 ((2 ^ (p.kernelRank + k) : ℕ) : ℝ) =
        (binaryGaussianCoefficient R k : ℝ) * ((p.kernelRank : ℝ) + k) := by
      intro k
      rw [logb_two_pow_cast]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun k _ ↦ hk k), gaussian_sum_linear,
      binarySubspaceCount_eq_gaussianSum_real]
    ring
  unfold evenClassInvariantModelMean
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, classProfile_sum_linear]
  field_simp <;> ring

/-- The class model second moment of `log₂` of the order about `a`, at degree `2R`. -/
theorem evenClassModelMean_logb_sq (R : ℕ) (a : ℝ) :
    evenClassInvariantModelMean R (orderInvariant fun M ↦ (Real.logb 2 M - a) ^ 2) =
      (R / 2 + classKernelRankMean R - a) ^ 2 + classKernelRankVariance R +
        dimensionVariance R := by
  have hc := (classCoefficient_pos R).ne'
  have hG : (binaryGaussianSum R : ℝ) ≠ 0 := by
    exact_mod_cast (binaryGaussianSum_pos R).ne'
  have hterm : ∀ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
      criticalProfileModelSum p (orderInvariant fun M ↦ (Real.logb 2 M - a) ^ 2) =
      (binaryGaussianSum R : ℝ) * ((p.classWeight : ℝ) * ((R / 2 - a : ℝ) + p.kernelRank) ^ 2) +
        (binaryGaussianSum R : ℝ) * dimensionVariance R * (p.classWeight : ℝ) := by
    intro p hp
    rw [criticalProfileModelSum_orderInvariant p ((mem_criticalProfiles R p).mp hp)]
    have hk : ∀ k : ℕ, (binaryGaussianCoefficient R k : ℝ) *
        (Real.logb 2 ((2 ^ (p.kernelRank + k) : ℕ) : ℝ) - a) ^ 2 =
        (binaryGaussianCoefficient R k : ℝ) * ((-a + p.kernelRank) + k) ^ 2 := by
      intro k
      rw [logb_two_pow_cast]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun k _ ↦ hk k), gaussian_sum_sq,
      binarySubspaceCount_eq_gaussianSum_real]
    ring
  have hC : ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) = classCoefficient R := rfl
  unfold evenClassInvariantModelMean
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    classProfile_sum_sq, hC]
  field_simp <;> ring

/-! ### The class model moments at odd degree -/

/-- The class model mean of `log₂` of the order at degree `2R + 1`. -/
theorem oddClassModelMean_logb (R : ℕ) (hR : 0 < R) :
    oddClassOrderModelMean R (fun M ↦ Real.logb 2 M) =
      (classCoefficient R * (R / 2 + classKernelRankMean R) +
        classCoefficient (R - 1) * (Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1))) /
        (classCoefficient R + classCoefficient (R - 1)) := by
  have hc := classCoefficient_pos R
  have hc' := classCoefficient_pos (R - 1)
  have hcc : classCoefficient R + classCoefficient (R - 1) ≠ 0 := by linarith
  have hG : (binaryGaussianSum R : ℝ) ≠ 0 := by
    exact_mod_cast (binaryGaussianSum_pos R).ne'
  have hterm : ∀ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
      criticalProfileModelSum p (orderInvariant fun M ↦ Real.logb 2 M) =
      (binaryGaussianSum R : ℝ) * ((p.classWeight : ℝ) * ((R / 2 : ℝ) + p.kernelRank)) := by
    intro p hp
    rw [criticalProfileModelSum_orderInvariant p ((mem_criticalProfiles R p).mp hp)]
    have hk : ∀ k : ℕ, (binaryGaussianCoefficient R k : ℝ) *
        Real.logb 2 ((2 ^ (p.kernelRank + k) : ℕ) : ℝ) =
        (binaryGaussianCoefficient R k : ℝ) * ((p.kernelRank : ℝ) + k) := by
      intro k
      rw [logb_two_pow_cast]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun k _ ↦ hk k), gaussian_sum_linear,
      binarySubspaceCount_eq_gaussianSum_real]
    ring
  have hterm' : ∀ p ∈ criticalProfiles (R - 1), (p.classWeight : ℝ) *
      criticalProfileModelSum p.addC2 (orderInvariant fun n ↦ Real.logb 2 ((3 * n : ℕ) : ℝ)) =
      (binaryGaussianSum R : ℝ) *
        ((p.classWeight : ℝ) * ((Real.logb 2 3 + R / 2 : ℝ) + p.kernelRank)) := by
    intro p hp
    have hrank : p.addC2.rank = R := by
      rw [CriticalProfile.addC2_rank, (mem_criticalProfiles _ p).mp hp]
      omega
    rw [criticalProfileModelSum_orderInvariant p.addC2 hrank]
    have hkr : p.addC2.kernelRank = p.kernelRank := rfl
    have hk : ∀ k : ℕ, (binaryGaussianCoefficient R k : ℝ) *
        Real.logb 2 ((3 * 2 ^ (p.addC2.kernelRank + k) : ℕ) : ℝ) =
        (binaryGaussianCoefficient R k : ℝ) * ((Real.logb 2 3 + p.kernelRank) + k) := by
      intro k
      rw [logb_three_mul_two_pow_cast, hkr]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun k _ ↦ hk k), gaussian_sum_linear,
      binarySubspaceCount_eq_gaussianSum_real]
    ring
  unfold oddClassOrderModelMean
  rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hterm', ← Finset.mul_sum, ← Finset.mul_sum,
    classProfile_sum_linear, classProfile_sum_linear]
  field_simp <;> ring

/-- The class model second moment of `log₂` of the order about `a`, at degree `2R + 1`. -/
theorem oddClassModelMean_logb_sq (R : ℕ) (hR : 0 < R) (a : ℝ) :
    oddClassOrderModelMean R (fun M ↦ (Real.logb 2 M - a) ^ 2) =
      (classCoefficient R * ((R / 2 + classKernelRankMean R - a) ^ 2 +
          classKernelRankVariance R + dimensionVariance R) +
        classCoefficient (R - 1) * ((Real.logb 2 3 + R / 2 + classKernelRankMean (R - 1) - a) ^ 2 +
          classKernelRankVariance (R - 1) + dimensionVariance R)) /
        (classCoefficient R + classCoefficient (R - 1)) := by
  have hc := classCoefficient_pos R
  have hc' := classCoefficient_pos (R - 1)
  have hcc : classCoefficient R + classCoefficient (R - 1) ≠ 0 := by linarith
  have hG : (binaryGaussianSum R : ℝ) ≠ 0 := by
    exact_mod_cast (binaryGaussianSum_pos R).ne'
  have hterm : ∀ p ∈ criticalProfiles R, (p.classWeight : ℝ) *
      criticalProfileModelSum p (orderInvariant fun M ↦ (Real.logb 2 M - a) ^ 2) =
      (binaryGaussianSum R : ℝ) * ((p.classWeight : ℝ) * ((R / 2 - a : ℝ) + p.kernelRank) ^ 2) +
        (binaryGaussianSum R : ℝ) * dimensionVariance R * (p.classWeight : ℝ) := by
    intro p hp
    rw [criticalProfileModelSum_orderInvariant p ((mem_criticalProfiles R p).mp hp)]
    have hk : ∀ k : ℕ, (binaryGaussianCoefficient R k : ℝ) *
        (Real.logb 2 ((2 ^ (p.kernelRank + k) : ℕ) : ℝ) - a) ^ 2 =
        (binaryGaussianCoefficient R k : ℝ) * ((-a + p.kernelRank) + k) ^ 2 := by
      intro k
      rw [logb_two_pow_cast]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun k _ ↦ hk k), gaussian_sum_sq,
      binarySubspaceCount_eq_gaussianSum_real]
    ring
  have hterm' : ∀ p ∈ criticalProfiles (R - 1), (p.classWeight : ℝ) *
      criticalProfileModelSum p.addC2
        (orderInvariant fun n ↦ (Real.logb 2 ((3 * n : ℕ) : ℝ) - a) ^ 2) =
      (binaryGaussianSum R : ℝ) *
          ((p.classWeight : ℝ) * ((Real.logb 2 3 + R / 2 - a : ℝ) + p.kernelRank) ^ 2) +
        (binaryGaussianSum R : ℝ) * dimensionVariance R * (p.classWeight : ℝ) := by
    intro p hp
    have hrank : p.addC2.rank = R := by
      rw [CriticalProfile.addC2_rank, (mem_criticalProfiles _ p).mp hp]
      omega
    rw [criticalProfileModelSum_orderInvariant p.addC2 hrank]
    have hkr : p.addC2.kernelRank = p.kernelRank := rfl
    have hk : ∀ k : ℕ, (binaryGaussianCoefficient R k : ℝ) *
        (Real.logb 2 ((3 * 2 ^ (p.addC2.kernelRank + k) : ℕ) : ℝ) - a) ^ 2 =
        (binaryGaussianCoefficient R k : ℝ) * ((Real.logb 2 3 - a + p.kernelRank) + k) ^ 2 := by
      intro k
      rw [logb_three_mul_two_pow_cast, hkr]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun k _ ↦ hk k), gaussian_sum_sq,
      binarySubspaceCount_eq_gaussianSum_real]
    ring
  have hC : ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) = classCoefficient R := rfl
  have hC' : ∑ p ∈ criticalProfiles (R - 1), (p.classWeight : ℝ) = classCoefficient (R - 1) :=
    rfl
  unfold oddClassOrderModelMean
  rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hterm', Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, classProfile_sum_sq, classProfile_sum_sq, hC, hC']
  field_simp <;> ring

/-! ### The class variance -/

/-- The class sum of the constant `1` is the number of conjugacy classes of subgroups. -/
theorem classInvariantSum_one (n : ℕ) :
    classInvariantSum n (orderInvariant fun _ ↦ 1) = subgroupClassCount n := by
  rw [classInvariantSum_eq_card_familyClasses n (isGroupInvariant_orderInvariant _)
    (fun _ ↦ True) (fun _ _ _ ↦ trivial) (fun _ _ ↦ rfl) (fun _ h ↦ absurd trivial h)]
  have huniv : familyClasses (fun _ : Subgroup (Equiv.Perm (Fin n)) ↦ True) = Set.univ := by
    ext c
    simp only [Set.mem_univ, iff_true]
    exact ⟨c.out, trivial, Quotient.out_eq c⟩
  rw [huniv, Nat.card_congr (Equiv.Set.univ _)]
  rfl

theorem subgroupClassCount_pos_real (n : ℕ) : (0 : ℝ) < subgroupClassCount n := by
  unfold subgroupClassCount
  haveI : Nonempty (SubgroupConjClasses (Fin n)) := ⟨subgroupConjClass ⊥⟩
  exact_mod_cast Nat.card_pos

/-- The class variance of a function of the order, from its class second moment about `a`. -/
theorem classInvariantSum_variance (n : ℕ) (g : ℕ → ℝ) (a : ℝ) :
    classInvariantSum n (orderInvariant fun M ↦
        (g M - classInvariantSum n (orderInvariant g) / subgroupClassCount n) ^ 2) /
        subgroupClassCount n =
      classInvariantSum n (orderInvariant fun M ↦ (g M - a) ^ 2) / subgroupClassCount n -
        (classInvariantSum n (orderInvariant g) / subgroupClassCount n - a) ^ 2 := by
  classical
  haveI := finite_subgroup_perm (X := Fin n)
  letI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  have hS := (subgroupClassCount_pos_real n).ne'
  have h1 := classInvariantSum_one n
  have key : ∀ m : ℝ, classInvariantSum n (orderInvariant fun M ↦ (g M - m) ^ 2) =
      classInvariantSum n (orderInvariant fun M ↦ (g M - a) ^ 2) +
        (-2 * (m - a)) * classInvariantSum n (orderInvariant g) +
        (m ^ 2 - a ^ 2) * classInvariantSum n (orderInvariant fun _ ↦ 1) := by
    intro m
    unfold classInvariantSum orderInvariant
    simp only [finsum_eq_sum_of_fintype]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun H _ ↦ by ring
  rw [key, h1]
  field_simp <;> ring

end SymmetricSubgroupAsymptotics
