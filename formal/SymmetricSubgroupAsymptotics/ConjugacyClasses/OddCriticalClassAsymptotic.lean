module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddCriticalClasses

@[expose] public section

/-!
# The number of conjugacy classes of odd critical subgroups

The conjugacy classes of subgroups of `S_{2R+1}` with an odd critical profile number
`G_R (c̃_R + c̃_{R-1}) (1 + O(2^{-R/64}))`, where `G_R` is the number of subspaces of `𝔽_2^R` and
`c̃_R` is the sum of the class weights of the profiles of rank `R`
(`oddCriticalClasses_relative_error`). So all conjugacy classes of subgroups of `S_{2R+1}` number
at least `G_R (c̃_R + c̃_{R-1}) (1 - O(2^{-R/64}))` (`subgroupClassCount_odd_lower`).

The classes with a fixed point are the even critical classes of `S_{2R}`. For a profile `p` of
rank `R - 1` with an `S_3` orbit, the classes are the orbits of the symmetries of `q`, the
profile `p` with one more `C_2` block, that keep that block in place. These symmetries have index
`c2(p) + 1` in the symmetries of `q` and contain the symmetries with identity linear map. So the
orbits are the class weight of `q` times `c2(p) + 1`, which is the class weight of `p`, times
`G_R`, up to the errors of `q` (`markerProfileClasses_sub_le`). The profile factor of `q` is at
most that of `p`, and the profile factors cost `2^{-3(R-1)/16}` against the class weights.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace SymmetricSubgroupAsymptotics

local instance oddCriticalClassAsymptoticPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open MulAction Module

/-- A symmetry with identity linear map moves no occurrence, so it keeps the first `C_2` block
in place. -/
theorem mem_markerSymmetries_of_linear_eq (p : CriticalProfile)
    (w : orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity criticalActionSubgroup)
    (hw : profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id) :
    w ∈ markerSymmetries p := by
  set c := (orbitProfileSymmetriesEquiv criticalActionPoints p.addC2.multiplicity
    criticalActionSubgroup).symm w
  have hc : profileLinear criticalBinaryQuotients c = LinearMap.id := hw
  have h := card_profileSupport_le_two_mul_rank criticalBinaryQuotients
    criticalBinaryQuotients_rank_pos c
  have htop : profileFixedSpace criticalBinaryQuotients c = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [mem_profileFixedSpace, hc, LinearMap.id_apply]
  rw [htop, finrank_top, Nat.sub_self, mul_zero, Nat.le_zero, Finset.card_eq_zero] at h
  have hx : (⟨.c2, (0 : Fin (p.c2 + 1))⟩ : ProfileOccurrence p.addC2.multiplicity) ∉
      movedOccurrences c := fun hx ↦ by
    have hs : (⟨.c2, (0 : Fin (p.c2 + 1))⟩ : ProfileOccurrence p.addC2.multiplicity) ∈
        profileSupport criticalBinaryQuotients c := Finset.mem_union_left _ hx
    rw [h] at hs
    exact Finset.notMem_empty _ hs
  rw [mem_movedOccurrences, not_not, occurrencePerm_apply] at hx
  have hx' := eq_of_heq (Sigma.mk.inj hx).2
  exact mem_occurrenceStabilizer.mpr hx'

/-- The symmetries that keep the first `C_2` block in place have index `c2(p) + 1`. -/
theorem markerSymmetries_card_mul (p : CriticalProfile) :
    Nat.card (markerSymmetries p) * (p.c2 + 1) =
      Nat.card (orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
        criticalActionSubgroup) :=
  occurrenceStabilizer_card_mul (Ω := criticalActionPoints) (m := p.addC2.multiplicity)
    (U := criticalActionSubgroup) CriticalActionKind.c2 (0 : Fin (p.c2 + 1))

/-- The class weight of `p` with one more `C_2` block, times `c2(p) + 1`, is the class weight of
`p`. -/
theorem classWeight_addC2_mul (p : CriticalProfile) :
    (p.addC2.classWeight : ℝ) * ((p.c2 : ℝ) + 1) = p.classWeight := by
  have h : p.addC2.classWeight * ((p.c2 : ℚ) + 1) = p.classWeight := by
    simp only [CriticalProfile.classWeight, CriticalProfile.addC2, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  exact_mod_cast h

/-- The orbit counts of a subgroup of index `k` from the orbit counts of the whole group, when
the subgroup contains the elements that fix every canonical subgroup. -/
theorem subgroup_classes_bounds {OBc OAc OBn OAn nB nA k T Can wq wp E K : ℝ}
    (hnB : 0 < nB) (hk0 : 0 ≤ k) (hk : nA = nB * k) (hT : T = wq * nA) (hwp : wq * k = wp)
    (hcmpC : OBc * nB ≤ OAc * nA) (hcmpN : OBn * nB ≤ OAn * nA)
    (hlow : Can * T ≤ OBc * nB) (hcanA : |OAc - wq * Can| ≤ wq * E) (hnonA : OAn ≤ wq * K) :
    |OBc - wp * Can| ≤ wp * E ∧ OBn ≤ wp * K := by
  have h1 : OBc ≤ OAc * k := le_of_mul_le_mul_right
    (hcmpC.trans_eq (show OAc * nA = OAc * k * nB by rw [hk]; ring)) hnB
  have h2 : wp * Can ≤ OBc := le_of_mul_le_mul_right
    ((show wp * Can * nB = Can * T by rw [hT, hk, ← hwp]; ring).trans_le hlow) hnB
  have h3 := mul_le_mul_of_nonneg_right (abs_le.mp hcanA).2 hk0
  have h4 : OAc * k ≤ wp * Can + wp * E := by
    calc
      OAc * k = (OAc - wq * Can) * k + wq * k * Can := by ring
      _ ≤ wq * E * k + wq * k * Can := by linarith
      _ = wp * Can + wp * E := by rw [← hwp]; ring
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  calc
    OBn ≤ OAn * k := le_of_mul_le_mul_right
      (hcmpN.trans_eq (show OAn * nA = OAn * k * nB by rw [hk]; ring)) hnB
    _ ≤ wq * K * k := mul_le_mul_of_nonneg_right hnonA hk0
    _ = wp * K := by rw [← hwp]; ring

/-- The classes of one `S_3`-orbit profile `p` are its class weight times `G_R`, for the rank `R`
of `p` with one more `C_2` block, up to the errors of that profile. -/
theorem markerProfileClasses_sub_le (R : ℕ) (p : CriticalProfile) (hp : p.addC2.rank = R)
    (a C : ℝ)
    (hfull : |(Nat.card (CriticalModelSubgroups p.addC2) : ℝ) / (binaryGaussianSum R : ℝ) - 1| ≤
      C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) +
        (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8))))
    (hR : 2 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32))
    (ha : 72 * ((24 : ℝ) * R) ^ 256 ≤ (2 : ℝ) ^ a) :
    |(markerProfileClasses p : ℝ) - (p.classWeight : ℝ) * binaryGaussianSum R| ≤
      (p.classWeight : ℝ) * binaryGaussianSum R *
        (4 / eulerProduct *
            (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
          C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)) +
          (C + exceptionalGaussianConstant / eulerProduct + criticalNoncanonicalConstant R a) *
            (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8))) := by
  subst hp
  have hR1 : 1 ≤ p.addC2.rank := by omega
  -- The bounds for all symmetries of `p` with one more `C_2` block.
  have hcanA := criticalCanonicalClasses_sub_le p.addC2 (rigidity_le_one hR1 hP)
    (canonical_small_of_le hR1 hP)
  have hnonA := criticalNoncanonicalClasses_le p.addC2 a hR (rigidity_le_one hR1 hP)
    (noncanonical_small_of_le hR1 hP) ha
  -- The subgroup against all symmetries.
  have hcmpC := card_orbits_subgroup_relabel_le (markerSymmetries p)
    (profileCanonicalFull_natural (m := p.addC2.multiplicity) criticalBinaryQuotients)
  have hcmpN := card_orbits_subgroup_relabel_le (markerSymmetries p)
    (profileNoncanonicalFull_natural (m := p.addC2.multiplicity) criticalBinaryQuotients)
  have hlow := profileCanonical_subgroup_orbits_lower criticalBinaryQuotients (markerSymmetries p)
    (mem_markerSymmetries_of_linear_eq p)
  have hT : Nat.card {w : orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
      criticalActionSubgroup // profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} =
      Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.addC2.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} :=
    Nat.card_congr ((orbitProfileSymmetriesEquiv criticalActionPoints p.addC2.multiplicity
      criticalActionSubgroup).symm.subtypeEquiv fun w ↦ Iff.rfl)
  rw [hT, profileCanonicalSubgroups_card_eq] at hlow
  have hnA : (0 : ℝ) < Nat.card (orbitProfileSymmetries criticalActionPoints
      p.addC2.multiplicity criticalActionSubgroup) := by
    exact_mod_cast Nat.card_pos
  have hwq : (p.addC2.classWeight : ℝ) =
      (Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.addC2.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ) /
        Nat.card (orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
          criticalActionSubgroup) := by
    rw [← identityCoordinates_div_card p.addC2, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  obtain ⟨hcan, hnon⟩ := subgroup_classes_bounds
    (OBc := (Nat.card (@orbitRel.Quotient (markerSymmetries p)
      (ProfileCanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients) _
      (subgroupRelabelAction (markerSymmetries p)
        (profileCanonicalFull_natural criticalBinaryQuotients))) : ℝ))
    (OBn := (Nat.card (@orbitRel.Quotient (markerSymmetries p)
      (ProfileNoncanonicalSubgroups (m := p.addC2.multiplicity) criticalBinaryQuotients) _
      (subgroupRelabelAction (markerSymmetries p)
        (profileNoncanonicalFull_natural criticalBinaryQuotients))) : ℝ))
    (nB := (Nat.card (markerSymmetries p) : ℝ)) (k := (p.c2 : ℝ) + 1)
    (nA := (Nat.card (orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
      criticalActionSubgroup) : ℝ))
    (T := (Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.addC2.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ))
    (wp := (p.classWeight : ℝ))
    (K := criticalNoncanonicalConstant p.addC2.rank a * (binaryGaussianSum p.addC2.rank : ℝ) *
      (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8)))
    (by exact_mod_cast Nat.card_pos) (by positivity)
    (by exact_mod_cast (markerSymmetries_card_mul p).symm)
    (by rw [hwq, div_mul_cancel₀ _ hnA.ne'])
    (classWeight_addC2_mul p)
    (by exact_mod_cast hcmpC) (by exact_mod_cast hcmpN) (by exact_mod_cast hlow) hcanA
    (hnonA.trans_eq (by ring))
  unfold markerProfileClasses
  rw [Nat.cast_add]
  exact profileClasses_sub_le_of_bounds p.addC2 a C hfull (classWeight_nonneg p) hcan
    (Nat.cast_nonneg _) (hnon.trans_eq (by ring))

/-- The classes of the `S_3`-orbit profiles of rank `R - 1` number
`G_R c̃_{R-1} (1 + O(2^{-R/64}))`. -/
theorem markerClasses_relative_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      |(∑ p ∈ criticalProfiles (R - 1), (markerProfileClasses p : ℝ)) /
          ((binaryGaussianSum R : ℝ) * classCoefficient (R - 1)) - 1| ≤
        K * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  obtain ⟨C, hC, N₁, -, hfull⟩ := criticalModelSubgroups_relative_error
  obtain ⟨A, hA, hcoef⟩ := perturbedClassCoefficient_le
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_rigidityBase_pow_le.and eventually_parameter_le)
  have hφ := euler_positive
  have hEGC := exceptionalGaussianConstant_pos
  have hH := halfLatticeGaussianSum_pos
  refine ⟨evenCriticalClassConstant (2 * A) C, by unfold evenCriticalClassConstant; positivity,
    max (max N₁ N₂) 25, le_max_of_le_right (by norm_num), fun R hR ↦ ?_⟩
  have hR₁ : N₁ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR₂ : N₂ ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR25 : 25 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨hP, ha⟩ := hN₂ R hR₂
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hKn : 0 ≤ criticalNoncanonicalConstant R (criticalClassParameter R) := by
    unfold criticalNoncanonicalConstant
    have hB : 0 ≤ rigidityBase R := le_trans zero_le_one (one_le_rigidityBase R)
    positivity
  have hV0 : 0 ≤ C + exceptionalGaussianConstant / eulerProduct +
      criticalNoncanonicalConstant R (criticalClassParameter R) := by positivity
  have hsum := sum_profile_error_le (s := criticalProfiles (R - 1))
    (fun p ↦ (markerProfileClasses p : ℝ)) (fun p ↦ (p.classWeight : ℝ))
    (fun p ↦ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) (G := (binaryGaussianSum R : ℝ))
    (Z := 4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)))
    (V := C + exceptionalGaussianConstant / eulerProduct +
      criticalNoncanonicalConstant R (criticalClassParameter R)) fun p hp ↦ by
      have hpR := (mem_criticalProfiles (R - 1) p).mp hp
      have hqR : p.addC2.rank = R := by
        rw [CriticalProfile.addC2_rank, hpR]
        omega
      have h := hfull p.addC2 (by rw [hqR]; exact hR₁)
      rw [hqR] at h
      refine (markerProfileClasses_sub_le R p hqR (criticalClassParameter R) C h (by omega) hP
        ha).trans ?_
      -- The profile factor of `p` with one more `C_2` block is at most that of `p`.
      have hD : (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8)) ≤
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        simp only [CriticalProfile.addC2, Nat.cast_add, Nat.cast_one]
        linarith
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD hV0))
        (mul_nonneg (classWeight_nonneg p) hG.le)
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
      (C + exceptionalGaussianConstant / eulerProduct +
        criticalNoncanonicalConstant R (criticalClassParameter R)) := by
    positivity
  exact abs_div_sub_one_le hG (classCoefficient_pos (R - 1))
    (hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoef' hV)))
    (criticalClassError_le hR25 (by positivity) hC.le hP)

/-- Two relative errors bounded by `e` bound the relative error of the sum. -/
theorem abs_add_div_sub_one_le {x y a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : |x / a - 1| ≤ e) (hy : |y / b - 1| ≤ e) : |(x + y) / (a + b) - 1| ≤ e := by
  have key : ∀ {z c : ℝ}, 0 < c → |z / c - 1| ≤ e → |z - c| ≤ e * c := fun {z c} hc h ↦ by
    have h' : z / c - 1 = (z - c) / c := by rw [sub_div, div_self hc.ne']
    rwa [h', abs_div, abs_of_pos hc, div_le_iff₀ hc] at h
  have hab : 0 < a + b := add_pos ha hb
  have h' : (x + y) / (a + b) - 1 = (x + y - (a + b)) / (a + b) := by
    rw [sub_div, div_self hab.ne']
  rw [h', abs_div, abs_of_pos hab, div_le_iff₀ hab]
  calc
    |x + y - (a + b)| = |(x - a) + (y - b)| := by congr 1; ring
    _ ≤ |x - a| + |y - b| := abs_add_le _ _
    _ ≤ e * a + e * b := add_le_add (key ha hx) (key hb hy)
    _ = e * (a + b) := by ring

/-- The conjugacy classes of subgroups of `S_{2R+1}` with an odd critical profile number
`G_R (c̃_R + c̃_{R-1}) (1 + O(2^{-R/64}))`. -/
theorem oddCriticalClasses_relative_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      |(Nat.card (OddCriticalClasses R) : ℝ) /
          ((binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1))) - 1| ≤
        K * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  obtain ⟨K₁, hK₁, N₁, hN₁, h₁⟩ := evenCriticalClasses_relative_error
  obtain ⟨K₂, -, N₂, -, h₂⟩ := markerClasses_relative_error
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, max N₁ N₂, le_max_of_le_left hN₁, fun R hR ↦ ?_⟩
  have hR₁ : N₁ ≤ R := le_trans (le_max_left _ _) hR
  have hR₂ : N₂ ≤ R := le_trans (le_max_right _ _) hR
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hv : 0 ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) := Real.rpow_nonneg (by norm_num) _
  rw [oddCriticalClasses_card R (by omega), Nat.cast_add, Nat.cast_sum, mul_add]
  exact abs_add_div_sub_one_le (mul_pos hG (classCoefficient_pos R))
    (mul_pos hG (classCoefficient_pos (R - 1)))
    ((h₁ R hR₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv))
    ((h₂ R hR₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv))

theorem oddCriticalClasses_card_le (R : ℕ) :
    Nat.card (OddCriticalClasses R) ≤ subgroupClassCount (2 * R + 1) :=
  Finite.card_subtype_le _

/-- The odd critical classes give the same lower bound for all conjugacy classes of subgroups of
`S_{2R+1}`. -/
theorem subgroupClassCount_odd_lower :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      1 - K * (2 : ℝ) ^ (-(R : ℝ) / 64) ≤
        (subgroupClassCount (2 * R + 1) : ℝ) /
          ((binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1))) := by
  obtain ⟨K, hK, N, hN, h⟩ := oddCriticalClasses_relative_error
  refine ⟨K, hK, N, hN, fun R hR ↦ ?_⟩
  have hl := (abs_le.mp (h R hR)).1
  have hc : (Nat.card (OddCriticalClasses R) : ℝ) ≤ subgroupClassCount (2 * R + 1) := by
    exact_mod_cast oddCriticalClasses_card_le R
  have hpos : 0 < (binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1)) :=
    mul_pos (by exact_mod_cast binaryGaussianSum_pos R)
      (add_pos (classCoefficient_pos R) (classCoefficient_pos (R - 1)))
  have hd := div_le_div_of_nonneg_right hc hpos.le
  linarith

end SymmetricSubgroupAsymptotics
