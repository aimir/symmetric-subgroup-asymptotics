module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalNoncanonicalImages

@[expose] public section

/-!
# Classes of noncanonical critical subgroups of one profile

For a critical profile `p` of rank `R`, the classes of noncanonical full subgroups times the
order of the symmetry group are at most the noncanonical subgroups times the symmetries with
identity linear map, plus, for every other symmetry `c`, the noncanonical subgroups whose binary
image `V` is invariant under the linear map of `c` (`profileNoncanonical_orbits_le`). Each such
count is a sum over the nonzero relation subspaces `B` (`card_noncanonicalWithImage_le`), which we
split by the support `q` of `c`.

* If `256 dim B ≤ q`, we drop the relation condition. With the rigidity bound for the invariant
  subspaces, these terms are `O(B^{33} G_R 2^{-R})` times the symmetries with identity linear map
  (`sum_invariant_large_le`, `sum_pow_support_le_two`). Here `B` is the rigidity base and `G_R`
  the Gaussian sum of rank `R`.
* If `q < 256 dim B`, we drop the invariance of `V`. At most `2 ∏ |K_x| (24 R)^n` symmetries
  have support below `n` (`sum_support_lt_le`), so these terms are bounded by the weighted
  incidences of `ScaledExceptionalIncidence`.

Hence the classes of noncanonical subgroups are at most the class weight times
`E G_R 2^{-(c2/2 + v4 + e8)}`, where `E` depends only on `R` and on a real `a` with
`72 (24 R)^{256} ≤ 2^a` (`criticalNoncanonicalClasses_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

local instance criticalNoncanonicalClassesPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module MulAction

/-- The noncanonical subgroups of the generic theory are the noncanonical critical model
subgroups. -/
theorem profileNoncanonicalSubgroups_card_eq (p : CriticalProfile) :
    Nat.card (ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) =
      Nat.card (CriticalNoncanonicalModelSubgroups p) :=
  Nat.card_congr
    { toFun := fun K ↦ ⟨⟨K.1, K.2.1⟩,
        fun h ↦ K.2.2 ((profileCanonical_iff_critical p ⟨K.1, K.2.1⟩).mpr h)⟩
      invFun := fun H ↦ ⟨H.1.1, H.1.2, fun h ↦ H.2 ((profileCanonical_iff_critical p H.1).mp h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A sum of nonnegative terms over a subtype is at most the sum over the whole type. -/
theorem sum_subtype_le_univ {α : Type*} [Fintype α] (P : α → Prop) {_ : Fintype {x // P x}}
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ x : {x // P x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦ hf x

/-- `2^{R^2/4} ≤ 2 G_R/φ`. -/
theorem two_pow_quadratic_le (r : ℕ) :
    (2 : ℝ) ^ ((r : ℝ) ^ 2 / 4) ≤ 2 * (binaryGaussianSum r : ℝ) / eulerProduct := by
  have hφ := euler_positive
  have hq := quadratic_le_binaryGaussianSum r
  have hgp := gaussianPower_quadratic r
  have hbit : ((r % 2 : ℕ) : ℝ) ≤ 1 := by
    have : r % 2 ≤ 1 := by omega
    exact_mod_cast this
  have hbit0 : (0 : ℝ) ≤ ((r % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hexp : (r : ℝ) ^ 2 / 4 ≤ (gaussianPower r : ℝ) + 1 := by
    rw [hgp]
    linarith
  calc
    (2 : ℝ) ^ ((r : ℝ) ^ 2 / 4) ≤ (2 : ℝ) ^ ((gaussianPower r : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 2 * (2 : ℝ) ^ gaussianPower r := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
      ring
    _ ≤ 2 * ((binaryGaussianSum r : ℝ) / eulerProduct) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [le_div_iff₀ hφ]
      linarith
    _ = _ := by ring

/-- The base `t^{1/4} 2^{R/128}` of the large relation subspaces, where `t = B 2^{-R/16}` and
`B` is the rigidity base. -/
def largeRelationBase (R : ℕ) : ℝ :=
  (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((R : ℝ) / 128)

theorem largeRelationBase_nonneg (R : ℕ) : 0 ≤ largeRelationBase R := by
  have hB : 0 ≤ rigidityBase R := le_trans zero_le_one (one_le_rigidityBase R)
  exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hB (Real.rpow_nonneg (by norm_num) _)) _)
    (Real.rpow_nonneg (by norm_num) _)

/-- `(t^{1/4} 2^{R/128})^{128} = B^{32} 2^{-R}`. -/
theorem largeRelationBase_pow (R : ℕ) :
    largeRelationBase R ^ 128 = rigidityBase R ^ 32 * (2 : ℝ) ^ (-(R : ℝ)) := by
  have hB : 0 ≤ rigidityBase R := le_trans zero_le_one (one_le_rigidityBase R)
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(R : ℝ) / 16) := Real.rpow_nonneg (by norm_num) _
  have ht0 : 0 ≤ rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16) := mul_nonneg hB h2
  unfold largeRelationBase
  rw [mul_pow,
    ← Real.rpow_natCast ((rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 4)),
    ← Real.rpow_mul ht0, ← Real.rpow_natCast ((2 : ℝ) ^ ((R : ℝ) / 128)),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have e1 : (1 : ℝ) / 4 * ((128 : ℕ) : ℝ) = ((32 : ℕ) : ℝ) := by norm_num
  have e2 : (R : ℝ) / 128 * ((128 : ℕ) : ℝ) = R := by push_cast; ring
  rw [e1, e2, Real.mul_rpow hB h2, Real.rpow_natCast (rigidityBase R), ← Real.rpow_mul
    (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  push_cast
  ring

/-- Over all symmetries, `∑ y^{|supp c|} ≤ 2 ∏ |K_x|` once `12 R y ≤ 1/2`. -/
theorem sum_pow_support_le_two (p : CriticalProfile) {y : ℝ} (hy : 0 ≤ y)
    (hsmall : (p.rank : ℝ) * 12 * y ≤ 1 / 2) :
    ∑ c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup,
        y ^ (profileSupport criticalBinaryQuotients c).card ≤
      2 * ∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ) := by
  have hmoment := sum_pow_support_le (m := p.multiplicity) criticalBinaryQuotients 12
    criticalNormalizer_card_le hy
  have hM : (Fintype.card (ProfileOccurrence p.multiplicity) : ℝ) ≤ p.rank := by
    exact_mod_cast criticalOccurrence_card_le_rank p
  have hKL : 0 ≤ ∏ x : ProfileOccurrence p.multiplicity,
      (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hgeom : ∑ k ∈ Finset.range (Fintype.card (ProfileOccurrence p.multiplicity) + 1),
      ((Fintype.card (ProfileOccurrence p.multiplicity) : ℝ) * ((12 : ℕ) : ℝ) * y) ^ k ≤ 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range (Fintype.card (ProfileOccurrence p.multiplicity) + 1),
          (1 / (2 : ℝ)) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        apply pow_le_pow_left₀ (mul_nonneg (by positivity) hy)
        calc
          (Fintype.card (ProfileOccurrence p.multiplicity) : ℝ) * ((12 : ℕ) : ℝ) * y ≤
              p.rank * 12 * y := by
            push_cast
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by norm_num)) hy
          _ ≤ 1 / 2 := hsmall
      _ ≤ 2 := sum_geometric_two_le _
  calc
    _ ≤ _ := hmoment
    _ ≤ (∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left hgeom hKL
    _ = _ := by ring

/-- Fewer than `2 ∏ |K_x| (24 R)^n` symmetries have support below `n`. -/
theorem sum_support_lt_le (p : CriticalProfile) (hR : 1 ≤ p.rank) (n : ℕ) :
    (∑ c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup,
      if (profileSupport criticalBinaryQuotients c).card < n then (1 : ℝ) else 0) ≤
      2 * (∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) * ((24 : ℝ) * p.rank) ^ n := by
  have hR1 : (1 : ℝ) ≤ p.rank := by exact_mod_cast hR
  have hX : 1 ≤ (24 : ℝ) * p.rank := by linarith
  have hX0 : 0 < (24 : ℝ) * p.rank := by linarith
  have hy : 0 ≤ ((24 : ℝ) * p.rank)⁻¹ := inv_nonneg.mpr hX0.le
  have hsmall : (p.rank : ℝ) * 12 * ((24 : ℝ) * p.rank)⁻¹ ≤ 1 / 2 := by
    have hR0 : (p.rank : ℝ) ≠ 0 := by positivity
    have h1 : (p.rank : ℝ) * (p.rank : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hR0
    refine le_of_eq ?_
    calc
      (p.rank : ℝ) * 12 * ((24 : ℝ) * p.rank)⁻¹ = 1 / 2 * ((p.rank : ℝ) * (p.rank : ℝ)⁻¹) := by
        ring
      _ = 1 / 2 := by rw [h1, mul_one]
  have hsum := sum_pow_support_le_two p hy hsmall
  calc
    _ ≤ ∑ c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup,
        ((24 : ℝ) * p.rank) ^ n *
          ((24 : ℝ) * p.rank)⁻¹ ^ (profileSupport criticalBinaryQuotients c).card := by
      apply Finset.sum_le_sum
      intro c _
      by_cases h : (profileSupport criticalBinaryQuotients c).card < n
      · rw [if_pos h, inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos hX0 _)]
        exact pow_le_pow_right₀ hX h.le
      · rw [if_neg h]
        positivity
    _ = ((24 : ℝ) * p.rank) ^ n *
        ∑ c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup,
          ((24 : ℝ) * p.rank)⁻¹ ^ (profileSupport criticalBinaryQuotients c).card := by
      rw [Finset.mul_sum]
    _ ≤ ((24 : ℝ) * p.rank) ^ n * (2 * ∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The relation subspaces of dimension at most `q/256`, over the invariant subspaces of one
symmetry `c` with support `q`, are at most `2 B^{33} 2^{R^2/4} 2^{-R} s^{q/2}/φ`, where
`s = t^{1/4} 2^{R/128}`. -/
theorem sum_invariant_large_le (p : CriticalProfile) (hR : 2 ≤ p.rank)
    (ht : rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16) ≤ 1)
    (hs : largeRelationBase p.rank ≤ 1)
    (c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup)
    (hc : profileLinear criticalBinaryQuotients c ≠ LinearMap.id) :
    ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c),
        criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c).card} V.1 ≤
      2 * eulerProduct⁻¹ * rigidityBase p.rank ^ 33 * (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4) *
        (2 : ℝ) ^ (-(p.rank : ℝ)) *
          Real.sqrt (largeRelationBase p.rank) ^ (profileSupport criticalBinaryQuotients c).card := by
  have hφ := euler_positive
  have hB : 1 ≤ rigidityBase p.rank := one_le_rigidityBase _
  have ht0 : 0 < rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  have hs0 := largeRelationBase_nonneg p.rank
  have hI := invariantSubspaces_card_le_support criticalBinaryQuotients
    criticalBinaryQuotients_rank_pos (by rw [criticalProfileSpace_finrank]; exact ht) c hc
  rw [criticalProfileSpace_finrank] at hI
  set q := (profileSupport criticalBinaryQuotients c).card
  set R := p.rank
  set B := rigidityBase R
  set t : ℝ := B * (2 : ℝ) ^ (-(R : ℝ) / 16)
  set s := largeRelationBase R
  have h128 : s ^ 128 = B ^ 32 * (2 : ℝ) ^ (-(R : ℝ)) := largeRelationBase_pow R
  set Z : ℝ := if 256 ≤ q then ((2 : ℝ) ^ ((R : ℝ) / 128)) ^ q else 0 with hZdef
  have hZ0 : 0 ≤ Z := by
    simp only [hZdef]
    split_ifs
    · positivity
    · exact le_rfl
  have hZ : (t ^ ((1 : ℝ) / 4)) ^ q * Z ≤ s ^ 128 * Real.sqrt s ^ q := by
    by_cases h256 : 256 ≤ q
    · simp only [hZdef, if_pos h256]
      rw [← mul_pow]
      change s ^ q ≤ _
      have hu : Real.sqrt s ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
      have h1 : s ^ q = Real.sqrt s ^ q * Real.sqrt s ^ q := by
        rw [← mul_pow, Real.mul_self_sqrt hs0]
      have h2 : Real.sqrt s ^ 256 = s ^ 128 := by
        rw [show (256 : ℕ) = 2 * 128 by norm_num, pow_mul, Real.sq_sqrt hs0]
      rw [h1, ← h2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (Real.sqrt_nonneg s) hu h256)
        (pow_nonneg (Real.sqrt_nonneg s) _)
    · simp only [hZdef, if_neg h256, mul_zero]
      positivity
  have hτ : t ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht0.le ht (by norm_num)
  have hterm : ∀ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c),
      criticalImageLifts p {b | 256 * b ≤ q} V.1 ≤ 2 * eulerProduct⁻¹ * Z :=
    fun V ↦ criticalImageLifts_large_le p hR q V.1
  have hP : 0 ≤ 2 * eulerProduct⁻¹ * B * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) := by
    have : 0 ≤ B := by linarith
    positivity
  calc
    _ ≤ ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c),
        2 * eulerProduct⁻¹ * Z := Finset.sum_le_sum fun V _ ↦ hterm V
    _ = (Nat.card (InvariantSubspaces (profileLinear criticalBinaryQuotients c)) : ℝ) *
        (2 * eulerProduct⁻¹ * Z) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ (B * t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ q * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4)) *
        (2 * eulerProduct⁻¹ * Z) :=
      mul_le_mul_of_nonneg_right hI (mul_nonneg (by positivity) hZ0)
    _ = (2 * eulerProduct⁻¹ * B * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4)) * t ^ ((1 : ℝ) / 2) *
        ((t ^ ((1 : ℝ) / 4)) ^ q * Z) := by ring
    _ ≤ (2 * eulerProduct⁻¹ * B * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4)) * 1 *
        (s ^ 128 * Real.sqrt s ^ q) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hτ hP) hZ
        (mul_nonneg (pow_nonneg (Real.rpow_nonneg ht0.le _) _) hZ0)
      linarith
    _ = _ := by
      rw [h128]
      ring

/-- The orbit inequality of `profileNoncanonical_orbits_le`, with the symmetries written as
coordinates and the noncanonical subgroups as critical model subgroups. -/
theorem criticalNoncanonical_orbits_le (p : CriticalProfile) :
    letI := profileNoncanonicalAction (m := p.multiplicity) criticalBinaryQuotients
    (Nat.card (orbitRel.Quotient
        (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
        (ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients)) : ℝ) *
        Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) ≤
      (Nat.card (CriticalNoncanonicalModelSubgroups p) : ℝ) *
          Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
            criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} +
        ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
            criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
          ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
            (Nat.card (ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients
              V.1) : ℝ) := by
  letI := profileNoncanonicalAction (m := p.multiplicity) criticalBinaryQuotients
  set e := orbitProfileSymmetriesEquiv criticalActionPoints p.multiplicity criticalActionSubgroup
  have h := profileNoncanonical_orbits_le (m := p.multiplicity) criticalBinaryQuotients
  simp only [finsum_eq_sum_of_fintype] at h
  have hT : Nat.card {w : (orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) // profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} =
      Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} :=
    Nat.card_congr (e.symm.subtypeEquiv fun w ↦ Iff.rfl)
  rw [hT, profileNoncanonicalSubgroups_card_eq] at h
  have hsum : ∑ w : {w : (orbitProfileSymmetries criticalActionPoints p.multiplicity
        criticalActionSubgroup) // profileSymmetryLinear criticalBinaryQuotients w ≠ LinearMap.id},
        ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w.1),
          (Nat.card (ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients
            V.1) : ℝ) =
      ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
          (Nat.card (ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients
            V.1) : ℝ) :=
    Fintype.sum_equiv (e.symm.subtypeEquiv
        (p := fun w ↦ profileSymmetryLinear criticalBinaryQuotients w ≠ LinearMap.id)
        (q := fun c ↦ profileLinear criticalBinaryQuotients c ≠ LinearMap.id) fun w ↦ Iff.rfl)
      _ _ fun w ↦ rfl
  rw [← hsum]
  exact_mod_cast h

/-- Every count splits into the relation subspaces of dimension at most `q/256` over the
invariant subspaces and the others over all subspaces, where `q` is the support. -/
theorem sum_noncanonicalWithImage_split (p : CriticalProfile) :
    ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
        (Nat.card (ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients
          V.1) : ℝ) ≤
      ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
          criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}
            V.1 +
      ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
          criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}ᶜ
            V := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  calc
    _ ≤ ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
        (criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}
            V.1 +
          criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}ᶜ
            V.1) := by
      refine Finset.sum_le_sum fun V _ ↦ ?_
      rw [← criticalImageLifts_univ p
        {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card} V.1]
      exact card_noncanonicalWithImage_le p V.1
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl
        (sum_subtype_le_univ
          (fun W : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients) ↦
            W ≤ W.comap (profileLinear criticalBinaryQuotients c.1))
          (fun V ↦ criticalImageLifts p
            {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}ᶜ V)
          fun V ↦ criticalImageLifts_nonneg p _ V)

/-- The relation subspaces of dimension at most `q/256`, over all symmetries with nonidentity
linear map: at most `8 B^{33} G_R 2^{-(c2/2 + v4 + e8)}/φ^2` times `∏ |K_x|`. -/
theorem sum_noncanonical_large_le (p : CriticalProfile) (hR : 2 ≤ p.rank)
    (ht : rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16) ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * Real.sqrt (largeRelationBase p.rank) ≤ 1 / 2) :
    ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
        criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}
          V.1 ≤
      (∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
        (8 * rigidityBase p.rank ^ 33 / eulerProduct ^ 2 * (binaryGaussianSum p.rank : ℝ) *
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
  have hφ := euler_positive
  have hB1 : 1 ≤ rigidityBase p.rank := one_le_rigidityBase _
  have hRr : (2 : ℝ) ≤ p.rank := by exact_mod_cast hR
  have hs0 := largeRelationBase_nonneg p.rank
  have hu0 : 0 ≤ Real.sqrt (largeRelationBase p.rank) := Real.sqrt_nonneg _
  have hu : Real.sqrt (largeRelationBase p.rank) ≤ 1 := by nlinarith
  have hs1 : largeRelationBase p.rank ≤ 1 := by
    rw [← Real.sq_sqrt hs0]
    exact pow_le_one₀ hu0 hu
  have hKL : 0 ≤ ∏ x : ProfileOccurrence p.multiplicity,
      (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hG0 : 0 < binaryGaussianSum p.rank := binaryGaussianSum_pos _
  have hG0' : (0 : ℝ) < binaryGaussianSum p.rank := by exact_mod_cast hG0
  -- The constant of one symmetry.
  have hΔ : (p.c2 : ℝ) / 2 + p.v4 + p.e8 ≤ p.rank := by
    have hl := criticalProfile_product_loss p
    rw [criticalProfile_product_rank] at hl
    have h0 : (0 : ℝ) ≤ Fintype.card (CriticalProfileNonabelianIndex p) := Nat.cast_nonneg _
    linarith
  have hRD : (2 : ℝ) ^ (-(p.rank : ℝ)) ≤ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hP2 := two_pow_quadratic_le p.rank
  have hA : 2 * eulerProduct⁻¹ * rigidityBase p.rank ^ 33 * (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4) *
      (2 : ℝ) ^ (-(p.rank : ℝ)) ≤
      4 * rigidityBase p.rank ^ 33 / eulerProduct ^ 2 * (binaryGaussianSum p.rank : ℝ) *
        (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by
    calc
      _ = 2 * eulerProduct⁻¹ * rigidityBase p.rank ^ 33 *
          ((2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4) * (2 : ℝ) ^ (-(p.rank : ℝ))) := by ring
      _ ≤ 2 * eulerProduct⁻¹ * rigidityBase p.rank ^ 33 *
          ((2 * (binaryGaussianSum p.rank : ℝ) / eulerProduct) *
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hP2 hRD (Real.rpow_nonneg (by norm_num) _) (by positivity)
      _ = _ := by ring
  have hA0 : 0 ≤ 2 * eulerProduct⁻¹ * rigidityBase p.rank ^ 33 *
      (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4) * (2 : ℝ) ^ (-(p.rank : ℝ)) := by positivity
  calc
    _ ≤ ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        2 * eulerProduct⁻¹ * rigidityBase p.rank ^ 33 * (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4) *
          (2 : ℝ) ^ (-(p.rank : ℝ)) * Real.sqrt (largeRelationBase p.rank) ^
            (profileSupport criticalBinaryQuotients c.1).card :=
      Finset.sum_le_sum fun c _ ↦ sum_invariant_large_le p hR ht hs1 c.1 c.2
    _ = 2 * eulerProduct⁻¹ * rigidityBase p.rank ^ 33 * (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4) *
          (2 : ℝ) ^ (-(p.rank : ℝ)) *
        ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
          Real.sqrt (largeRelationBase p.rank) ^ (profileSupport criticalBinaryQuotients c.1).card :=
      by rw [Finset.mul_sum]
    _ ≤ (4 * rigidityBase p.rank ^ 33 / eulerProduct ^ 2 * (binaryGaussianSum p.rank : ℝ) *
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) *
        (2 * ∏ x : ProfileOccurrence p.multiplicity,
          (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) := by
      refine mul_le_mul hA ?_ (Finset.sum_nonneg fun c _ ↦ pow_nonneg hu0 _) (by positivity)
      calc
        _ ≤ ∑ c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
              criticalActionSubgroup,
            Real.sqrt (largeRelationBase p.rank) ^ (profileSupport criticalBinaryQuotients c).card :=
          sum_subtype_le_univ (fun c ↦ profileLinear criticalBinaryQuotients c ≠ LinearMap.id)
            (fun c ↦ Real.sqrt (largeRelationBase p.rank) ^
              (profileSupport criticalBinaryQuotients c).card) fun c ↦ pow_nonneg hu0 _
        _ ≤ _ := sum_pow_support_le_two p hu0 hsmall
    _ = _ := by ring

/-- The relation subspaces of dimension above `q/256`, over all symmetries with nonidentity linear
map and all subspaces: at most `8 2^{(a+1)^2/3} H G_R 2^{-(c2/2 + v4 + e8)}/φ^4` times
`∏ |K_x|`. -/
theorem sum_noncanonical_small_le (p : CriticalProfile) (a : ℝ) (hR : 1 ≤ p.rank)
    (ha : 72 * ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ a) :
    ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
        criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}ᶜ
          V ≤
      (∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
        (8 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum / eulerProduct ^ 4 *
          (binaryGaussianSum p.rank : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
  have hKL : 0 ≤ ∏ x : ProfileOccurrence p.multiplicity,
      (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ 24 * p.rank := by positivity
  have hK : ∀ n, (∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        if (profileSupport criticalBinaryQuotients c.1).card < n then (1 : ℝ) else 0) ≤
      (2 * ∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) * ((24 : ℝ) * p.rank) ^ n := by
    intro n
    calc
      _ ≤ ∑ c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
            criticalActionSubgroup,
          if (profileSupport criticalBinaryQuotients c).card < n then (1 : ℝ) else 0 :=
        sum_subtype_le_univ (fun c ↦ profileLinear criticalBinaryQuotients c ≠ LinearMap.id)
          (fun c ↦ if (profileSupport criticalBinaryQuotients c).card < n then (1 : ℝ) else 0)
          fun c ↦ by
            by_cases h : (profileSupport criticalBinaryQuotients c).card < n
            · rw [if_pos h]
              norm_num
            · rw [if_neg h]
      _ ≤ _ := sum_support_lt_le p hR n
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
        (2 * ∏ x : ProfileOccurrence p.multiplicity,
          (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
          criticalSmallWeight p ((24 : ℝ) * p.rank) V :=
      Finset.sum_le_sum fun V _ ↦ sum_criticalImageLifts_small_le p V
        (fun c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id} ↦
            (profileSupport criticalBinaryQuotients c.1).card)
        ((24 : ℝ) * p.rank) _ hK
    _ = (2 * ∏ x : ProfileOccurrence p.multiplicity,
          (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
        ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
          criticalSmallWeight p ((24 : ℝ) * p.rank) V := by rw [Finset.mul_sum]
    _ ≤ (2 * ∏ x : ProfileOccurrence p.multiplicity,
          (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
        ((4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum / eulerProduct ^ 4) *
          (binaryGaussianSum p.rank : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) :=
      mul_le_mul_of_nonneg_left (sum_criticalSmallWeight_le p ((24 : ℝ) * p.rank) a hX ha)
        (by positivity)
    _ = _ := by ring

/-- The constant of the noncanonical classes of a critical profile of rank `R`. -/
def criticalNoncanonicalConstant (R : ℕ) (a : ℝ) : ℝ :=
  exceptionalGaussianConstant / eulerProduct + 8 * rigidityBase R ^ 33 / eulerProduct ^ 2 +
    8 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum / eulerProduct ^ 4

/-- The classes of noncanonical subgroups of a critical profile `p` of rank `R` are at most the
class weight times `criticalNoncanonicalConstant R a G_R 2^{-(c2/2 + v4 + e8)}`. -/
theorem criticalNoncanonicalClasses_le (p : CriticalProfile) (a : ℝ) (hR : 2 ≤ p.rank)
    (ht : rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16) ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * Real.sqrt (largeRelationBase p.rank) ≤ 1 / 2)
    (ha : 72 * ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ a) :
    letI := profileNoncanonicalAction (m := p.multiplicity) criticalBinaryQuotients
    (Nat.card (orbitRel.Quotient
        (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
        (ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients)) : ℝ) ≤
      (p.classWeight : ℝ) * criticalNoncanonicalConstant p.rank a *
        (binaryGaussianSum p.rank : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by
  letI := profileNoncanonicalAction (m := p.multiplicity) criticalBinaryQuotients
  have hON := criticalNoncanonical_orbits_le p
  have hsplit := sum_noncanonicalWithImage_split p
  have hlarge := sum_noncanonical_large_le p hR ht hsmall
  have hsm := sum_noncanonical_small_le p a (by omega) ha
  have hC := criticalNoncanonicalModelSubgroups_card_le p
  have hKL : (∏ x : ProfileOccurrence p.multiplicity,
      (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) =
      Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} := by
    rw [card_identityCoordinates]
    push_cast
    exact Finset.prod_congr rfl fun x _ ↦ by rw [criticalLocalKernel_card]
  rw [hKL] at hlarge hsm
  have hT0 : (0 : ℝ) ≤ Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} :=
    Nat.cast_nonneg _
  have hN : (0 : ℝ) < Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) := by
    exact_mod_cast Nat.card_pos
  have hw : (p.classWeight : ℝ) =
      (Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ) /
        Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
          criticalActionSubgroup) := by
    rw [← identityCoordinates_div_card p, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have hbound := hON.trans (add_le_add (mul_le_mul_of_nonneg_right hC hT0)
    (hsplit.trans (add_le_add hlarge hsm)))
  rw [hw, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hN]
  refine hbound.trans (le_of_eq ?_)
  unfold criticalNoncanonicalConstant
  ring

end SymmetricSubgroupAsymptotics
