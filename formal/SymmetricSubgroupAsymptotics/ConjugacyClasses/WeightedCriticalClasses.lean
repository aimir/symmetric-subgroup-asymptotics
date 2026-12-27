module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.WeightedProfileOrbits
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.WeightedRigidity
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ScaledWeightedIncidence
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.SymmetrySubgroupOrbits

@[expose] public section

/-!
# Classes of critical subgroups of one profile, weighted by the order

Let `p` be a critical profile of rank `R` and kernel rank `t`, and weight each full model subgroup
`K` by `|K|^s`. The symmetries `T` with identity linear map fix every canonical subgroup, and
`|T|` is the class weight times the order of the symmetry group. So the weighted sum over the
classes of canonical subgroups is at least the class weight times the weighted sum over the
canonical subgroups (`canonicalOrbits_orderSum_ge`). It is at most that plus the class weight times
`2^{st} 2 B t'^{1/2} 2^{(R+s)^2/4}` (`canonicalOrbits_orderSum_le`), where `B` is the rigidity base
of rank `R + s` and `t' = 2^s B 2^{-(R+s)/16}`, since a symmetry `w ∉ T` fixes at most
`∑ 2^{s(t + dim V)}` over its invariant subspaces `V` (`WeightedRigidity`).

For the noncanonical subgroups, a symmetry `w ∉ T` fixes at most `∑ 2^{s(t + dim V)}` times the
noncanonical subgroups with image `V` (`sum_fixed_noncanonical_orderWeight_le`). We split these by
the support `q` of `w` as in `CriticalNoncanonicalClasses`. The relation subspaces of dimension at
most `q/256` give `O(|T| B y^{128} 2^{(R+s)^2/4})`, where `y = t'^{1/4} 2^{R/128}`
(`sum_weighted_large_le`), and the others give `O(|T| G_R(s) 2^{-(c2/2 + v4 + e8)})`
(`sum_weighted_small_le`).

The same bounds hold for the classes under a subgroup `B` of the symmetries that contains `T`, with
the class weight replaced by `|T| / |B|` (`subgroupCanonicalOrbits_orderSum_ge`,
`subgroupCanonicalOrbits_orderSum_le`, `subgroupNoncanonicalOrbits_orderSum_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

local instance weightedCriticalClassesPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module MulAction OrderMoments

/-- The order to a power is invariant under relabelling. -/
theorem card_relabelSubgroup_pow (s : ℕ) {X Y : Type} (e : X ≃ Y) (K : Subgroup (Equiv.Perm X)) :
    (Nat.card (relabelSubgroup e K) : ℝ) ^ s = (Nat.card K : ℝ) ^ s := by
  have hf : IsGroupInvariant (fun G _ ↦ (Nat.card G : ℝ) ^ s) := by
    intro G H _ _ e
    show (Nat.card G : ℝ) ^ s = (Nat.card H : ℝ) ^ s
    rw [Nat.card_congr e.toEquiv]
  exact hf.relabel e K

/-! ### The symmetries with identity linear map -/

/-- The symmetries of a critical profile with identity linear map. -/
def identitySymmetries (p : CriticalProfile) :
    Finset (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) :=
  Finset.univ.filter fun w ↦ profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id

theorem mem_identitySymmetries (p : CriticalProfile)
    (w : orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) :
    w ∈ identitySymmetries p ↔ profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id := by
  simp [identitySymmetries]

/-- There are `∏ |K_x|` symmetries with identity linear map. -/
theorem identitySymmetries_card (p : CriticalProfile) :
    ((identitySymmetries p).card : ℝ) =
      ∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ) := by
  have h1 : (identitySymmetries p).card =
      Nat.card {w : orbitProfileSymmetries criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ mem_identitySymmetries p w)
  have h2 : Nat.card {w : orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} =
      Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} :=
    Nat.card_congr ((orbitProfileSymmetriesEquiv criticalActionPoints p.multiplicity
      criticalActionSubgroup).symm.subtypeEquiv fun w ↦ Iff.rfl)
  rw [h1, h2, card_identityCoordinates]
  push_cast
  exact Finset.prod_congr rfl fun x _ ↦ by rw [criticalLocalKernel_card]

/-- The proportion of symmetries with identity linear map is the class weight. -/
theorem identitySymmetries_div_card (p : CriticalProfile) :
    ((identitySymmetries p).card : ℝ) /
        Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
          criticalActionSubgroup) = p.classWeight := by
  have h1 : (identitySymmetries p).card =
      Nat.card {w : orbitProfileSymmetries criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ mem_identitySymmetries p w)
  have h2 : Nat.card {w : orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} =
      Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} :=
    Nat.card_congr ((orbitProfileSymmetriesEquiv criticalActionPoints p.multiplicity
      criticalActionSubgroup).symm.subtypeEquiv fun w ↦ Iff.rfl)
  rw [h1, h2, ← identityCoordinates_div_card p, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

theorem mem_compl_identitySymmetries (p : CriticalProfile)
    (w : orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) :
    w ∈ (identitySymmetries p)ᶜ ↔
      profileSymmetryLinear criticalBinaryQuotients w ≠ LinearMap.id := by
  rw [Finset.mem_compl, mem_identitySymmetries]

/-- A sum over the other symmetries, written over the coordinates with nonidentity linear map. -/
theorem sum_compl_identitySymmetries (p : CriticalProfile)
    (G : (ProfileSpace p.multiplicity criticalBinaryQuotients →ₗ[ZMod 2]
      ProfileSpace p.multiplicity criticalBinaryQuotients) → ℝ) :
    ∑ w ∈ (identitySymmetries p)ᶜ, G (profileSymmetryLinear criticalBinaryQuotients w) =
      ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        G (profileLinear criticalBinaryQuotients c.1) := by
  calc
    _ = ∑ w : {w : orbitProfileSymmetries criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileSymmetryLinear criticalBinaryQuotients w ≠ LinearMap.id},
        G (profileSymmetryLinear criticalBinaryQuotients w.1) :=
      Finset.sum_subtype (identitySymmetries p)ᶜ (mem_compl_identitySymmetries p)
        (fun w ↦ G (profileSymmetryLinear criticalBinaryQuotients w))
    _ = _ := Fintype.sum_equiv ((orbitProfileSymmetriesEquiv criticalActionPoints p.multiplicity
        criticalActionSubgroup).symm.subtypeEquiv
        (p := fun w ↦ profileSymmetryLinear criticalBinaryQuotients w ≠ LinearMap.id)
        (q := fun c ↦ profileLinear criticalBinaryQuotients c ≠ LinearMap.id) fun w ↦ Iff.rfl)
      _ _ fun w ↦ rfl

/-! ### Canonical subgroups -/

/-- The weighted class sum of the canonical subgroups is at least the class weight times their
weighted sum. -/
theorem canonicalOrbits_orderSum_ge (p : CriticalProfile) (s : ℕ) :
    (p.classWeight : ℝ) *
        ∑ᶠ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
          (Nat.card K.1 : ℝ) ^ s ≤
      ∑ᶠ q : @orbitRel.Quotient
          (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
          (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
          (profileCanonicalAction criticalBinaryQuotients), (Nat.card q.out.1 : ℝ) ^ s := by
  letI := profileCanonicalAction (m := p.multiplicity) criticalBinaryQuotients
  have hφ : ∀ (w : orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup)
      (K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients),
      (Nat.card (w • K).1 : ℝ) ^ s = (Nat.card K.1 : ℝ) ^ s :=
    fun w K ↦ card_relabelSubgroup_pow s
      (w : Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K.1
  have hT : ∀ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
      (fun _ ↦ True) K → ∀ w ∈ identitySymmetries p, w • K = K := by
    intro K _ w hw
    have hw' := (mem_identitySymmetries p w).mp hw
    apply Subtype.ext
    change relabelSubgroup
      (w : Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K.1 = K.1
    rw [← coordinatePerm_symm w]
    exact relabel_eq_self_of_profileLinear_eq criticalBinaryQuotients _ hw' K.2.1 K.2.2
  have h := card_mul_sum_le_sum_orbits_mul
    (fun K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s) hφ (fun K ↦ pow_nonneg (Nat.cast_nonneg _) s)
    (fun _ ↦ True) (identitySymmetries p) hT
  rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial)] at h
  have hN : (0 : ℝ) < Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) := by exact_mod_cast Nat.card_pos
  rw [← identitySymmetries_div_card p, finsum_eq_sum_of_fintype, div_mul_eq_mul_div,
    div_le_iff₀ hN]
  exact h

/-- The symmetries with nonidentity linear map fix canonical subgroups of total weight at most
`|T| 2^{st} 2 B t'^{1/2} 2^{(R+s)^2/4}`. -/
theorem sum_compl_canonicalFixed_le (p : CriticalProfile) (s : ℕ)
    (ht : weightedRigidityBase s p.rank ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * weightedRigidityBase s p.rank ^ ((1 : ℝ) / 4) ≤ 1 / 2) :
    ∑ w ∈ (identitySymmetries p)ᶜ, (2 : ℝ) ^ (s * p.kernelRank) *
        ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) ≤
      ((identitySymmetries p).card : ℝ) * ((2 : ℝ) ^ (s * p.kernelRank) *
        (2 * rigidityBase (p.rank + s) * weightedRigidityBase s p.rank ^ ((1 : ℝ) / 2) *
          (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4))) := by
  have hsum : ∑ w ∈ (identitySymmetries p)ᶜ, (2 : ℝ) ^ (s * p.kernelRank) *
      ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) =
      (2 : ℝ) ^ (s * p.kernelRank) *
        ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
            criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
          ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
            (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) := by
    rw [← Finset.mul_sum]
    congr 1
    exact sum_compl_identitySymmetries p
      (fun g ↦ ∑ V : InvariantSubspaces g, (2 : ℝ) ^ (s * finrank (ZMod 2) V.1))
  rw [hsum]
  have hR := criticalProfileSpace_finrank p
  have hM : (Fintype.card (ProfileOccurrence p.multiplicity) : ℝ) ≤ p.rank := by
    exact_mod_cast criticalOccurrence_card_le_rank p
  have ht0 := weightedRigidityBase_pos s p.rank
  have hq : 0 ≤ weightedRigidityBase s p.rank ^ ((1 : ℝ) / 4) := Real.rpow_nonneg ht0.le _
  have hrig := sum_weightedInvariantSubspaces_le criticalBinaryQuotients
    criticalBinaryQuotients_rank_pos s 12 criticalNormalizer_card_le (by rw [hR]; exact ht)
    (by
      rw [hR]
      refine le_trans ?_ hsmall
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by norm_num)) hq)
  rw [hR, ← identitySymmetries_card p] at hrig
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (s * p.kernelRank) := by positivity
  calc
    _ ≤ (2 : ℝ) ^ (s * p.kernelRank) * (2 * rigidityBase (p.rank + s) *
        weightedRigidityBase s p.rank ^ ((1 : ℝ) / 2) * ((identitySymmetries p).card : ℝ) *
        (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4)) := mul_le_mul_of_nonneg_left hrig hP
    _ = _ := by ring

/-- The weighted class sum of the canonical subgroups is at most the class weight times their
weighted sum plus `2^{st} 2 B t'^{1/2} 2^{(R+s)^2/4}`. -/
theorem canonicalOrbits_orderSum_le (p : CriticalProfile) (s : ℕ)
    (ht : weightedRigidityBase s p.rank ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * weightedRigidityBase s p.rank ^ ((1 : ℝ) / 4) ≤ 1 / 2) :
    ∑ᶠ q : @orbitRel.Quotient
        (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
        (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
        (profileCanonicalAction criticalBinaryQuotients), (Nat.card q.out.1 : ℝ) ^ s ≤
      (p.classWeight : ℝ) *
        (∑ᶠ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
            (Nat.card K.1 : ℝ) ^ s +
          (2 : ℝ) ^ (s * p.kernelRank) * (2 * rigidityBase (p.rank + s) *
            weightedRigidityBase s p.rank ^ ((1 : ℝ) / 2) *
            (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4))) := by
  letI := profileCanonicalAction (m := p.multiplicity) criticalBinaryQuotients
  have hφ : ∀ (w : orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup)
      (K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients),
      (Nat.card (w • K).1 : ℝ) ^ s = (Nat.card K.1 : ℝ) ^ s :=
    fun w K ↦ card_relabelSubgroup_pow s
      (w : Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K.1
  have hF : ∀ w, w ∉ identitySymmetries p →
      ∑ᶠ K : {K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients //
        w • K = K}, (Nat.card K.1.1 : ℝ) ^ s ≤
      (2 : ℝ) ^ (s * p.kernelRank) *
        ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) := by
    intro w _
    refine (sum_fixed_canonical_orderWeight_le p s w).trans (le_of_eq ?_)
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ ↦ by rw [mul_add, pow_add]
  have h := sum_orbits_mul_card_le_fixed
    (fun K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s) hφ (fun K ↦ pow_nonneg (Nat.cast_nonneg _) s)
    (identitySymmetries p) _ hF
  have hc := sum_compl_canonicalFixed_le p s ht hsmall
  have hN : (0 : ℝ) < Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) := by exact_mod_cast Nat.card_pos
  rw [← identitySymmetries_div_card p, finsum_eq_sum_of_fintype
    (fun K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s), div_mul_eq_mul_div, le_div_iff₀ hN]
  refine h.trans ?_
  calc
    _ ≤ _ := add_le_add le_rfl hc
    _ = _ := by ring

/-! ### Noncanonical subgroups -/

/-- The base `t'^{1/4} 2^{R/128}` of the large relation subspaces, where
`t' = 2^s B 2^{-(R+s)/16}`. -/
def weightedLargeBase (s R : ℕ) : ℝ :=
  weightedRigidityBase s R ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((R : ℝ) / 128)

theorem weightedLargeBase_nonneg (s R : ℕ) : 0 ≤ weightedLargeBase s R :=
  mul_nonneg (Real.rpow_nonneg (weightedRigidityBase_pos s R).le _)
    (Real.rpow_nonneg (by norm_num) _)

/-- The relation subspaces of dimension at most `q/256`, over all symmetries with nonidentity
linear map, weighted by `2^{s dim V}`: at most `4 B y^{128} 2^{(R+s)^2/4}/φ` times `∏ |K_x|`. -/
theorem sum_weighted_large_le (p : CriticalProfile) (s : ℕ) (hR : 2 ≤ p.rank)
    (ht : weightedRigidityBase s p.rank ≤ 1) (hy : weightedLargeBase s p.rank ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * Real.sqrt (weightedLargeBase s p.rank) ≤ 1 / 2) :
    ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) *
          criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}
            V.1 ≤
      (∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
        (4 * eulerProduct⁻¹ * rigidityBase (p.rank + s) * weightedLargeBase s p.rank ^ 128 *
          (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4)) := by
  have hφ := euler_positive
  have hφi : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
  have hy0 := weightedLargeBase_nonneg s p.rank
  have ht0 := weightedRigidityBase_pos s p.rank
  have hB : 1 ≤ rigidityBase (p.rank + s) := one_le_rigidityBase _
  have hu0 : 0 ≤ Real.sqrt (weightedLargeBase s p.rank) := Real.sqrt_nonneg _
  have hu : Real.sqrt (weightedLargeBase s p.rank) ≤ 1 :=
    (Real.sqrt_le_sqrt hy).trans_eq Real.sqrt_one
  have hKL : 0 ≤ ∏ x : ProfileOccurrence p.multiplicity,
      (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  set y := weightedLargeBase s p.rank with hydef
  set t := weightedRigidityBase s p.rank with htdef
  set B := rigidityBase (p.rank + s)
  set E : ℝ := (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4)
  have hE : 0 ≤ E := Real.rpow_nonneg (by norm_num) _
  have hC : 0 ≤ 2 * eulerProduct⁻¹ * B * E :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hφi) (by linarith)) hE
  have hper : ∀ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) *
          criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}
            V.1 ≤
        2 * eulerProduct⁻¹ * B * E *
          (y ^ 128 * Real.sqrt y ^ (profileSupport criticalBinaryQuotients c.1).card) := by
    intro c
    set q := (profileSupport criticalBinaryQuotients c.1).card
    set Z : ℝ := if 256 ≤ q then ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) ^ q else 0 with hZdef
    have hZ0 : 0 ≤ Z := by
      simp only [hZdef]
      split_ifs
      · positivity
      · exact le_rfl
    have hlift : ∀ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
        criticalImageLifts p {b | 256 * b ≤ q} V.1 ≤ 2 * eulerProduct⁻¹ * Z :=
      fun V ↦ criticalImageLifts_large_le p hR q V.1
    have hI := weightedInvariantSubspaces_le_support criticalBinaryQuotients
      criticalBinaryQuotients_rank_pos s (by rw [criticalProfileSpace_finrank]; exact ht) c.1 c.2
    rw [criticalProfileSpace_finrank] at hI
    replace hI : ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) ≤
        B * t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ q * E := by
      refine le_of_eq_of_le ?_ hI
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
    have hZ : (t ^ ((1 : ℝ) / 4)) ^ q * Z ≤ y ^ 128 * Real.sqrt y ^ q := by
      by_cases h256 : 256 ≤ q
      · simp only [hZdef, if_pos h256]
        rw [← mul_pow]
        change y ^ q ≤ _
        have h1 : y ^ q = Real.sqrt y ^ q * Real.sqrt y ^ q := by
          rw [← mul_pow, Real.mul_self_sqrt hy0]
        have h2 : Real.sqrt y ^ 256 = y ^ 128 := by
          rw [show (256 : ℕ) = 2 * 128 by norm_num, pow_mul, Real.sq_sqrt hy0]
        rw [h1, ← h2]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu h256)
          (pow_nonneg hu0 _)
      · simp only [hZdef, if_neg h256, mul_zero]
        exact mul_nonneg (pow_nonneg hy0 _) (pow_nonneg hu0 _)
    have hτ : t ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht0.le ht (by norm_num)
    have hτ0 : 0 ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
    have hq0 : 0 ≤ (t ^ ((1 : ℝ) / 4)) ^ q := pow_nonneg (Real.rpow_nonneg ht0.le _) _
    calc
      _ ≤ ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) * (2 * eulerProduct⁻¹ * Z) :=
        Finset.sum_le_sum fun V _ ↦ mul_le_mul_of_nonneg_left (hlift V) (by positivity)
      _ = (∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1)) * (2 * eulerProduct⁻¹ * Z) := by
        rw [Finset.sum_mul]
      _ ≤ (B * t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ q * E) * (2 * eulerProduct⁻¹ * Z) :=
        mul_le_mul_of_nonneg_right hI (mul_nonneg (mul_nonneg (by norm_num) hφi) hZ0)
      _ = (2 * eulerProduct⁻¹ * B * E) * t ^ ((1 : ℝ) / 2) *
          ((t ^ ((1 : ℝ) / 4)) ^ q * Z) := by ring
      _ ≤ (2 * eulerProduct⁻¹ * B * E) * 1 * (y ^ 128 * Real.sqrt y ^ q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hτ hC) hZ (mul_nonneg hq0 hZ0)
          (mul_nonneg hC zero_le_one)
      _ = _ := by ring
  have hsupp : ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      Real.sqrt y ^ (profileSupport criticalBinaryQuotients c.1).card ≤
      2 * ∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ) :=
    (sum_subtype_le_univ (fun c ↦ profileLinear criticalBinaryQuotients c ≠ LinearMap.id)
      (fun c ↦ Real.sqrt y ^ (profileSupport criticalBinaryQuotients c).card)
      fun c ↦ pow_nonneg hu0 _).trans (sum_pow_support_le_two p hu0 hsmall)
  calc
    _ ≤ ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        2 * eulerProduct⁻¹ * B * E *
          (y ^ 128 * Real.sqrt y ^ (profileSupport criticalBinaryQuotients c.1).card) :=
      Finset.sum_le_sum fun c _ ↦ hper c
    _ = 2 * eulerProduct⁻¹ * B * E * y ^ 128 *
        ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
          Real.sqrt y ^ (profileSupport criticalBinaryQuotients c.1).card := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ ≤ 2 * eulerProduct⁻¹ * B * E * y ^ 128 *
        (2 * ∏ x : ProfileOccurrence p.multiplicity,
          (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsupp (mul_nonneg hC (pow_nonneg hy0 _))
    _ = _ := by ring

/-- The relation subspaces of dimension above `q/256`, over all symmetries with nonidentity linear
map and all subspaces, weighted by `2^{s dim V}`: at most
`2 C_s(a) G_R(s) 2^{-(c2/2 + v4 + e8)}` times `∏ |K_x|`. -/
theorem sum_weighted_small_le (p : CriticalProfile) (s : ℕ) (a : ℝ) (hR : 1 ≤ p.rank)
    (ha : 72 * ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ a) :
    ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) *
          criticalImageLifts p {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}ᶜ
            V.1 ≤
      (∏ x : ProfileOccurrence p.multiplicity,
        (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
        (2 * scaledWeightedConstant s a * (weightedGaussianSum s p.rank : ℝ) *
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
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
  calc
    _ ≤ ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V) *
            criticalImageLifts p
              {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}ᶜ V := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      exact sum_subtype_le_univ
        (fun W : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients) ↦
          W ≤ W.comap (profileLinear criticalBinaryQuotients c.1))
        (fun V ↦ (2 : ℝ) ^ (s * finrank (ZMod 2) V) * criticalImageLifts p
          {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}ᶜ V)
        fun V ↦ mul_nonneg (by positivity) (criticalImageLifts_nonneg p _ V)
    _ = ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V) *
          ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
              criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
            criticalImageLifts p
              {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}ᶜ V := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun V _ ↦ by rw [Finset.mul_sum]
    _ ≤ ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V) *
          ((2 * ∏ x : ProfileOccurrence p.multiplicity,
            (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
            criticalSmallWeight p ((24 : ℝ) * p.rank) V) :=
      Finset.sum_le_sum fun V _ ↦ mul_le_mul_of_nonneg_left
        (sum_criticalImageLifts_small_le p V
          (fun c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
            criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id} ↦
              (profileSupport criticalBinaryQuotients c.1).card)
          ((24 : ℝ) * p.rank) _ hK) (by positivity)
    _ = (2 * ∏ x : ProfileOccurrence p.multiplicity,
          (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
        ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V) * criticalSmallWeight p ((24 : ℝ) * p.rank) V := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun V _ ↦ by ring
    _ ≤ (2 * ∏ x : ProfileOccurrence p.multiplicity,
          (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
        (scaledWeightedConstant s a * (weightedGaussianSum s p.rank : ℝ) *
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) :=
      mul_le_mul_of_nonneg_left
        (sum_weightedCriticalSmallWeight_le p s ((24 : ℝ) * p.rank) a hX ha) (by positivity)
    _ = _ := by ring

/-- The symmetries with nonidentity linear map fix noncanonical subgroups of total weight at most
`|T| 2^{st}` times the large and small parts. -/
theorem sum_compl_noncanonicalFixed_le (p : CriticalProfile) (s : ℕ) (a : ℝ)
    (hR : 2 ≤ p.rank) (ht : weightedRigidityBase s p.rank ≤ 1)
    (hy : weightedLargeBase s p.rank ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * Real.sqrt (weightedLargeBase s p.rank) ≤ 1 / 2)
    (ha : 72 * ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ a) :
    ∑ w ∈ (identitySymmetries p)ᶜ, (2 : ℝ) ^ (s * p.kernelRank) *
        ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) * criticalImageLifts p Set.univ V.1 ≤
      ((identitySymmetries p).card : ℝ) * ((2 : ℝ) ^ (s * p.kernelRank) *
        (4 * eulerProduct⁻¹ * rigidityBase (p.rank + s) * weightedLargeBase s p.rank ^ 128 *
            (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4) +
          2 * scaledWeightedConstant s a * (weightedGaussianSum s p.rank : ℝ) *
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) := by
  have hsum : ∑ w ∈ (identitySymmetries p)ᶜ, (2 : ℝ) ^ (s * p.kernelRank) *
      ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) * criticalImageLifts p Set.univ V.1 =
      (2 : ℝ) ^ (s * p.kernelRank) *
        ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
            criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
          ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
            (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) * criticalImageLifts p Set.univ V.1 := by
    rw [← Finset.mul_sum]
    congr 1
    exact sum_compl_identitySymmetries p
      (fun g ↦ ∑ V : InvariantSubspaces g,
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) * criticalImageLifts p Set.univ V.1)
  have hsplit : ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) * criticalImageLifts p Set.univ V.1 =
      ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) *
            criticalImageLifts p
              {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card} V.1 +
      ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        ∑ V : InvariantSubspaces (profileLinear criticalBinaryQuotients c.1),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) *
            criticalImageLifts p
              {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card}ᶜ V.1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [criticalImageLifts_univ p
      {b | 256 * b ≤ (profileSupport criticalBinaryQuotients c.1).card} V.1, mul_add]
  rw [hsum, hsplit]
  have hl := sum_weighted_large_le p s hR ht hy hsmall
  have hs := sum_weighted_small_le p s a (by omega) ha
  rw [← identitySymmetries_card p] at hl hs
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (s * p.kernelRank) := by positivity
  calc
    _ ≤ (2 : ℝ) ^ (s * p.kernelRank) *
        (((identitySymmetries p).card : ℝ) *
            (4 * eulerProduct⁻¹ * rigidityBase (p.rank + s) * weightedLargeBase s p.rank ^ 128 *
              (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4)) +
          ((identitySymmetries p).card : ℝ) *
            (2 * scaledWeightedConstant s a * (weightedGaussianSum s p.rank : ℝ) *
              (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) :=
      mul_le_mul_of_nonneg_left (add_le_add hl hs) hP
    _ = _ := by ring

/-- The weighted class sum of the noncanonical subgroups is at most the class weight times their
weighted sum plus `2^{st}` times the large and small parts. -/
theorem noncanonicalOrbits_orderSum_le_classWeight (p : CriticalProfile) (s : ℕ) (a : ℝ)
    (hR : 2 ≤ p.rank) (ht : weightedRigidityBase s p.rank ≤ 1)
    (hy : weightedLargeBase s p.rank ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * Real.sqrt (weightedLargeBase s p.rank) ≤ 1 / 2)
    (ha : 72 * ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ a) :
    ∑ᶠ q : @orbitRel.Quotient
        (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
        (ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
        (profileNoncanonicalAction criticalBinaryQuotients), (Nat.card q.out.1 : ℝ) ^ s ≤
      (p.classWeight : ℝ) *
        (∑ᶠ K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
            (Nat.card K.1 : ℝ) ^ s +
          (2 : ℝ) ^ (s * p.kernelRank) *
            (4 * eulerProduct⁻¹ * rigidityBase (p.rank + s) * weightedLargeBase s p.rank ^ 128 *
                (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4) +
              2 * scaledWeightedConstant s a * (weightedGaussianSum s p.rank : ℝ) *
                (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) := by
  letI := profileNoncanonicalAction (m := p.multiplicity) criticalBinaryQuotients
  have hφ : ∀ (w : orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup)
      (K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients),
      (Nat.card (w • K).1 : ℝ) ^ s = (Nat.card K.1 : ℝ) ^ s :=
    fun w K ↦ card_relabelSubgroup_pow s
      (w : Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K.1
  have hF : ∀ w, w ∉ identitySymmetries p →
      ∑ᶠ K : {K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients //
        w • K = K}, (Nat.card K.1.1 : ℝ) ^ s ≤
      (2 : ℝ) ^ (s * p.kernelRank) *
        ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) * criticalImageLifts p Set.univ V.1 := by
    intro w _
    refine (sum_fixed_noncanonical_orderWeight_le p s w).trans (le_of_eq ?_)
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ ↦ by rw [mul_add, pow_add]; ring
  have h := sum_orbits_mul_card_le_fixed
    (fun K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s) hφ (fun K ↦ pow_nonneg (Nat.cast_nonneg _) s)
    (identitySymmetries p) _ hF
  have hc := sum_compl_noncanonicalFixed_le p s a hR ht hy hsmall ha
  have hN : (0 : ℝ) < Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) := by exact_mod_cast Nat.card_pos
  rw [← identitySymmetries_div_card p, finsum_eq_sum_of_fintype
    (fun K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s), div_mul_eq_mul_div, le_div_iff₀ hN]
  refine h.trans ?_
  calc
    _ ≤ _ := add_le_add le_rfl hc
    _ = _ := by ring

/-! ### Subgroups of the symmetries -/

section Subgroup

variable (p : CriticalProfile)
  (B : Subgroup (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup))

/-- The symmetries in a subgroup `B` with identity linear map. -/
def subgroupIdentitySymmetries : Finset B :=
  Finset.univ.filter fun w ↦ profileSymmetryLinear criticalBinaryQuotients w.1 = LinearMap.id

theorem mem_subgroupIdentitySymmetries (w : B) :
    w ∈ subgroupIdentitySymmetries p B ↔
      profileSymmetryLinear criticalBinaryQuotients w.1 = LinearMap.id := by
  simp [subgroupIdentitySymmetries]

/-- If `B` contains all the symmetries with identity linear map, it has as many of them. -/
theorem subgroupIdentitySymmetries_card
    (hB : ∀ w, profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id → w ∈ B) :
    (subgroupIdentitySymmetries p B).card = (identitySymmetries p).card := by
  rw [← Nat.card_eq_finsetCard, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun w ↦ ⟨w.1.1, (mem_identitySymmetries p _).mpr
        ((mem_subgroupIdentitySymmetries p B w.1).mp w.2)⟩
      invFun := fun w ↦ ⟨⟨w.1, hB w.1 ((mem_identitySymmetries p w.1).mp w.2)⟩,
        (mem_subgroupIdentitySymmetries p B _).mpr ((mem_identitySymmetries p w.1).mp w.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A sum of nonnegative terms over the symmetries in `B` with nonidentity linear map is at most
the sum over all the symmetries with nonidentity linear map. -/
theorem sum_compl_subgroupIdentitySymmetries_le [Fintype B] [DecidableEq B]
    (F : orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup → ℝ)
    (hF : ∀ w ∈ (identitySymmetries p)ᶜ, 0 ≤ F w) :
    ∑ w ∈ (subgroupIdentitySymmetries p B)ᶜ, F w.1 ≤ ∑ w ∈ (identitySymmetries p)ᶜ, F w := by
  calc
    _ = ∑ w ∈ (subgroupIdentitySymmetries p B)ᶜ.map
          (⟨Subtype.val, Subtype.val_injective⟩ : B ↪ orbitProfileSymmetries criticalActionPoints
            p.multiplicity criticalActionSubgroup), F w :=
      (Finset.sum_map (subgroupIdentitySymmetries p B)ᶜ
        (⟨Subtype.val, Subtype.val_injective⟩ : B ↪ orbitProfileSymmetries criticalActionPoints
          p.multiplicity criticalActionSubgroup) F).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w hw _ ↦ hF w hw
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      rw [Finset.mem_compl, mem_subgroupIdentitySymmetries] at hv
      exact (mem_compl_identitySymmetries p v.1).mpr hv

/-- The weighted sum over the classes of canonical subgroups under `B` is at least `|T_B| / |B|`
times their weighted sum. -/
theorem subgroupCanonicalOrbits_orderSum_ge (s : ℕ) :
    ((subgroupIdentitySymmetries p B).card : ℝ) / Nat.card B *
        ∑ᶠ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
          (Nat.card K.1 : ℝ) ^ s ≤
      ∑ᶠ q : @orbitRel.Quotient B
          (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
          (subgroupRelabelAction B (profileCanonicalFull_natural criticalBinaryQuotients)),
        (Nat.card q.out.1 : ℝ) ^ s := by
  letI := subgroupRelabelAction B
    (profileCanonicalFull_natural (m := p.multiplicity) criticalBinaryQuotients)
  have hφ : ∀ (w : B)
      (K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients),
      (Nat.card (w • K).1 : ℝ) ^ s = (Nat.card K.1 : ℝ) ^ s :=
    fun w K ↦ card_relabelSubgroup_pow s
      ((w : orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) :
        Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K.1
  have hT : ∀ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
      (fun _ ↦ True) K → ∀ w ∈ subgroupIdentitySymmetries p B, w • K = K := by
    intro K _ w hw
    have hw' := (mem_subgroupIdentitySymmetries p B w).mp hw
    apply Subtype.ext
    change relabelSubgroup ((w : orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) : Equiv.Perm (OrbitProfilePoints criticalActionPoints
        p.multiplicity)) K.1 = K.1
    rw [← coordinatePerm_symm (w : orbitProfileSymmetries criticalActionPoints
      p.multiplicity criticalActionSubgroup)]
    exact relabel_eq_self_of_profileLinear_eq criticalBinaryQuotients _ hw' K.2.1 K.2.2
  have h := card_mul_sum_le_sum_orbits_mul
    (fun K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s) hφ (fun K ↦ pow_nonneg (Nat.cast_nonneg _) s)
    (fun _ ↦ True) (subgroupIdentitySymmetries p B) hT
  rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial)] at h
  have hN : (0 : ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  rw [finsum_eq_sum_of_fintype, div_mul_eq_mul_div, div_le_iff₀ hN]
  exact h

/-- The weighted sum over the classes of canonical subgroups under `B` is at most `|T_B| / |B|`
times their weighted sum plus `2^{st} 2 B t'^{1/2} 2^{(R+s)^2/4}`. -/
theorem subgroupCanonicalOrbits_orderSum_le
    (hB : ∀ w, profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id → w ∈ B) (s : ℕ)
    (ht : weightedRigidityBase s p.rank ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * weightedRigidityBase s p.rank ^ ((1 : ℝ) / 4) ≤ 1 / 2) :
    ∑ᶠ q : @orbitRel.Quotient B
        (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
        (subgroupRelabelAction B (profileCanonicalFull_natural criticalBinaryQuotients)),
      (Nat.card q.out.1 : ℝ) ^ s ≤
      ((subgroupIdentitySymmetries p B).card : ℝ) / Nat.card B *
        (∑ᶠ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
            (Nat.card K.1 : ℝ) ^ s +
          (2 : ℝ) ^ (s * p.kernelRank) * (2 * rigidityBase (p.rank + s) *
            weightedRigidityBase s p.rank ^ ((1 : ℝ) / 2) *
            (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4))) := by
  letI := subgroupRelabelAction B
    (profileCanonicalFull_natural (m := p.multiplicity) criticalBinaryQuotients)
  have hφ : ∀ (w : B)
      (K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients),
      (Nat.card (w • K).1 : ℝ) ^ s = (Nat.card K.1 : ℝ) ^ s :=
    fun w K ↦ card_relabelSubgroup_pow s
      ((w : orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) :
        Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K.1
  have hF : ∀ w, w ∉ subgroupIdentitySymmetries p B →
      ∑ᶠ K : {K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients //
        w • K = K}, (Nat.card K.1.1 : ℝ) ^ s ≤
      (2 : ℝ) ^ (s * p.kernelRank) *
        ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w.1),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) := by
    intro w _
    refine (sum_fixed_canonical_orderWeight_le p s w.1).trans (le_of_eq ?_)
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ ↦ by rw [mul_add, pow_add]
  have h := sum_orbits_mul_card_le_fixed
    (fun K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s) hφ (fun K ↦ pow_nonneg (Nat.cast_nonneg _) s)
    (subgroupIdentitySymmetries p B) _ hF
  have hc := (sum_compl_subgroupIdentitySymmetries_le p B
    (fun w ↦ (2 : ℝ) ^ (s * p.kernelRank) *
      ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1))
    (fun w _ ↦ mul_nonneg (pow_nonneg (by norm_num) _)
      (Finset.sum_nonneg fun V _ ↦ pow_nonneg (by norm_num) _))).trans
    (sum_compl_canonicalFixed_le p s ht hsmall)
  have hTB : ((subgroupIdentitySymmetries p B).card : ℝ) = (identitySymmetries p).card := by
    exact_mod_cast subgroupIdentitySymmetries_card p B hB
  rw [← hTB] at hc
  have hN : (0 : ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  rw [finsum_eq_sum_of_fintype
    (fun K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s), div_mul_eq_mul_div, le_div_iff₀ hN]
  refine h.trans ?_
  calc
    _ ≤ _ := add_le_add le_rfl hc
    _ = _ := by ring

/-- The weighted sum over the classes of noncanonical subgroups under `B` is at most
`|T_B| / |B|` times their weighted sum plus `2^{st}` times the large and small parts. -/
theorem subgroupNoncanonicalOrbits_orderSum_le
    (hB : ∀ w, profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id → w ∈ B) (s : ℕ)
    (a : ℝ) (hR : 2 ≤ p.rank) (ht : weightedRigidityBase s p.rank ≤ 1)
    (hy : weightedLargeBase s p.rank ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * Real.sqrt (weightedLargeBase s p.rank) ≤ 1 / 2)
    (ha : 72 * ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ a) :
    ∑ᶠ q : @orbitRel.Quotient B
        (ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
        (subgroupRelabelAction B (profileNoncanonicalFull_natural criticalBinaryQuotients)),
      (Nat.card q.out.1 : ℝ) ^ s ≤
      ((subgroupIdentitySymmetries p B).card : ℝ) / Nat.card B *
        (∑ᶠ K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
            (Nat.card K.1 : ℝ) ^ s +
          (2 : ℝ) ^ (s * p.kernelRank) *
            (4 * eulerProduct⁻¹ * rigidityBase (p.rank + s) * weightedLargeBase s p.rank ^ 128 *
                (2 : ℝ) ^ (((p.rank + s : ℕ) : ℝ) ^ 2 / 4) +
              2 * scaledWeightedConstant s a * (weightedGaussianSum s p.rank : ℝ) *
                (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) := by
  letI := subgroupRelabelAction B
    (profileNoncanonicalFull_natural (m := p.multiplicity) criticalBinaryQuotients)
  have hφ : ∀ (w : B)
      (K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients),
      (Nat.card (w • K).1 : ℝ) ^ s = (Nat.card K.1 : ℝ) ^ s :=
    fun w K ↦ card_relabelSubgroup_pow s
      ((w : orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) :
        Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K.1
  have hF : ∀ w, w ∉ subgroupIdentitySymmetries p B →
      ∑ᶠ K : {K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients //
        w • K = K}, (Nat.card K.1.1 : ℝ) ^ s ≤
      (2 : ℝ) ^ (s * p.kernelRank) *
        ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w.1),
          (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) * criticalImageLifts p Set.univ V.1 := by
    intro w _
    refine (sum_fixed_noncanonical_orderWeight_le p s w.1).trans (le_of_eq ?_)
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ ↦ by rw [mul_add, pow_add]; ring
  have h := sum_orbits_mul_card_le_fixed
    (fun K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s) hφ (fun K ↦ pow_nonneg (Nat.cast_nonneg _) s)
    (subgroupIdentitySymmetries p B) _ hF
  have hc := (sum_compl_subgroupIdentitySymmetries_le p B
    (fun w ↦ (2 : ℝ) ^ (s * p.kernelRank) *
      ∑ V : InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V.1) * criticalImageLifts p Set.univ V.1)
    (fun w _ ↦ mul_nonneg (pow_nonneg (by norm_num) _)
      (Finset.sum_nonneg fun V _ ↦ mul_nonneg (pow_nonneg (by norm_num) _)
        (criticalImageLifts_nonneg p _ V.1)))).trans
    (sum_compl_noncanonicalFixed_le p s a hR ht hy hsmall ha)
  have hTB : ((subgroupIdentitySymmetries p B).card : ℝ) = (identitySymmetries p).card := by
    exact_mod_cast subgroupIdentitySymmetries_card p B hB
  rw [← hTB] at hc
  have hN : (0 : ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  rw [finsum_eq_sum_of_fintype
    (fun K : ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦
      (Nat.card K.1 : ℝ) ^ s), div_mul_eq_mul_div, le_div_iff₀ hN]
  refine h.trans ?_
  calc
    _ ≤ _ := add_le_add le_rfl hc
    _ = _ := by ring

end Subgroup

end SymmetricSubgroupAsymptotics
