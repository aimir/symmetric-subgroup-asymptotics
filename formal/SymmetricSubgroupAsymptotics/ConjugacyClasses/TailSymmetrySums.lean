module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.TailInvariantImages
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalNoncanonicalClasses

@[expose] public section

/-!
# Critical symmetries over a fixed tail

A symmetry `c` of a critical profile acts on the coordinate group of the profile by conjugation
(`tailSymmetryMap`), and on its binary quotient by the transported linear map of `c`
(`tailSymmetryLinear`, `tailSymmetryMap_quotient`). The product of this map with the identity of
a binary space has as many invariant subspaces as the profile map of `c` times the identity
(`tailSymmetryLinear_invariantSubspaces_card`).

Let `T` be a finite group, `d` the rank of its binary abelianization and `D = R + d`. For a
symmetry `c` with nonidentity linear map and support `q`, the large relations of the invariant
subspaces are at most `C s^q`, where `B` is the rigidity base of `D`, `t = B 2^{-D/16}`,
`C = 2 B t^{1/2} 2^{D^2/4}/φ` and `s = t^{1/4} 2^{D/128}` is the large relation base of `D`
(`tailInvariant_large_le`). Summing over the symmetries, the actual subgroups of the coordinate
group times `T` invariant under a symmetry with nonidentity linear map number at most
`2 ∏ |K_x| (C + Σ)`, where `Σ` is the terminal double sum with `τ + k` in place of `τ` and
`(24 R)^{256} ≤ 2^k` (`sum_tailInvariant_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

open Module

variable (p : CriticalProfile)

/-- The action of a critical symmetry on the coordinate group of the profile. -/
def tailSymmetryMap
    (c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup) :
    CriticalProfileCoordinateGroup p →* CriticalProfileCoordinateGroup p :=
  ((criticalProfileProductEquiv p).toMonoidHom.comp (profileProductConj c)).comp
    (criticalProfileProductEquiv p).symm.toMonoidHom

/-- The linear map of a critical symmetry on the binary quotient of the coordinate group. -/
def tailSymmetryLinear
    (c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup) :
    (Fin (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p)) → ZMod 2) →ₗ[ZMod 2]
      (Fin (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p)) → ZMod 2) :=
  (criticalImageEquiv p).toLinearMap ∘ₗ profileLinear criticalBinaryQuotients c ∘ₗ
    (criticalImageEquiv p).symm.toLinearMap

theorem tailSymmetryMap_quotient
    (c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup)
    (g : CriticalProfileCoordinateGroup p) :
    Multiplicative.toAdd (criticalProductQuotient p.abelianRank (criticalProfileNonabelianChoice p)
        (tailSymmetryMap p c g)) =
      tailSymmetryLinear p c (Multiplicative.toAdd
        (criticalProductQuotient p.abelianRank (criticalProfileNonabelianChoice p) g)) := by
  obtain ⟨y, rfl⟩ := (criticalProfileProductEquiv p).surjective g
  have h1 := criticalImageEquiv_apply p (profileProductConj c y)
  have h2 := criticalImageEquiv_apply p y
  have h3 := profileQuotient_conj criticalBinaryQuotients c y
  show Multiplicative.toAdd (criticalCoordinateQuotient p (profileProductConj c
      ((criticalProfileProductEquiv p).symm (criticalProfileProductEquiv p y)))) =
    (criticalImageEquiv p) (profileLinear criticalBinaryQuotients c
      ((criticalImageEquiv p).symm (Multiplicative.toAdd (criticalCoordinateQuotient p y))))
  rw [MulEquiv.symm_apply_apply, ← h1, ← h2, LinearEquiv.symm_apply_apply, h3]

/-- The transported map times the identity is conjugate to the profile map times the identity. -/
theorem tailSymmetryLinear_invariantSubspaces_card
    (c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup)
    (A : Type*) [AddCommGroup A] [Module (ZMod 2) A] :
    Nat.card (InvariantSubspaces
        ((tailSymmetryLinear p c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A))) =
      Nat.card (InvariantSubspaces
        ((profileLinear criticalBinaryQuotients c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A))) := by
  have h : (tailSymmetryLinear p c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A) =
      ((criticalImageEquiv p).prodCongr (LinearEquiv.refl (ZMod 2) A)).toLinearMap ∘ₗ
        ((profileLinear criticalBinaryQuotients c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A)) ∘ₗ
          ((criticalImageEquiv p).prodCongr (LinearEquiv.refl (ZMod 2) A)).symm.toLinearMap := by
    apply LinearMap.ext
    rintro ⟨v, x⟩
    simp [tailSymmetryLinear, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]
  rw [h, card_invariantSubspaces_conj]

/-- The constant `2 B t^{1/2} 2^{D^2/4}/φ` of the large relations, where `B` is the rigidity base of
`D` and `t = B 2^{-D/16}`. -/
def tailRigidityConstant (D : ℕ) : ℝ :=
  2 * eulerProduct⁻¹ * rigidityBase D *
    (rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16)) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4)

theorem tailRigidityConstant_nonneg (D : ℕ) : 0 ≤ tailRigidityConstant D := by
  have hφ := euler_positive
  have hB : 0 ≤ rigidityBase D := le_trans zero_le_one (one_le_rigidityBase D)
  unfold tailRigidityConstant
  have h1 : 0 ≤ (rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg (mul_nonneg hB (Real.rpow_nonneg (by norm_num) _)) _
  have h2 : 0 ≤ (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4) := Real.rpow_nonneg (by norm_num) _
  have h3 : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
  positivity

/-- For a symmetry with nonidentity linear map and support `q`, the large relations of the
invariant subspaces are at most `C s^q`. -/
theorem tailInvariant_large_le (T : Type) [Group T] [Finite T] (hR : 2 ≤ p.rank)
    (ht : rigidityBase (p.rank + binaryCharacterRank T) *
      (2 : ℝ) ^ (-((p.rank + binaryCharacterRank T : ℕ) : ℝ) / 16) ≤ 1)
    (c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup)
    (hc : profileLinear criticalBinaryQuotients c ≠ LinearMap.id) :
    tailLargeRelations (CriticalProfileNonabelianIndex p)
        (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p) +
          binaryCharacterRank T) (profileSupport criticalBinaryQuotients c).card *
      (Nat.card (InvariantSubspaces ((tailSymmetryLinear p c).prodMap
        (LinearMap.id : BinaryAbelianization T →ₗ[ZMod 2] BinaryAbelianization T))) : ℝ) ≤
      tailRigidityConstant (p.rank + binaryCharacterRank T) *
        largeRelationBase (p.rank + binaryCharacterRank T) ^
          (profileSupport criticalBinaryQuotients c).card := by
  have hφ := euler_positive
  have hrank : criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p) +
      binaryCharacterRank T = p.rank + binaryCharacterRank T := by
    rw [criticalProfile_product_rank]
  have hD : Fintype.card (CriticalProfileNonabelianIndex p) + 1 ≤
      p.rank + binaryCharacterRank T := by
    have h := terminalCritical_two_card_le_rank p.abelianRank (criticalProfileNonabelianChoice p)
    rw [criticalProfile_product_rank] at h
    omega
  have hL := tailLargeRelations_le (CriticalProfileNonabelianIndex p)
    (p.rank + binaryCharacterRank T) (profileSupport criticalBinaryQuotients c).card hD
  have hI := tailInvariantSubspaces_card_le_support (m := p.multiplicity) criticalBinaryQuotients
    criticalBinaryQuotients_rank_pos (BinaryAbelianization T)
    (by rw [criticalProfileSpace_finrank, binaryAbelianization_finrank]; exact ht) c hc
  rw [criticalProfileSpace_finrank, binaryAbelianization_finrank] at hI
  rw [hrank, tailSymmetryLinear_invariantSubspaces_card]
  set q := (profileSupport criticalBinaryQuotients c).card
  set D := p.rank + binaryCharacterRank T
  set B := rigidityBase D
  set t : ℝ := B * (2 : ℝ) ^ (-(D : ℝ) / 16) with htdef
  have hB : 1 ≤ B := one_le_rigidityBase D
  have ht0 : 0 < t := mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  have hs : largeRelationBase D = t ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((D : ℝ) / 128) := rfl
  have hR0 : 0 ≤ 2 * eulerProduct⁻¹ * ((2 : ℝ) ^ ((D : ℝ) / 128)) ^ q := by
    have : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
    positivity
  calc
    _ ≤ (2 * eulerProduct⁻¹ * ((2 : ℝ) ^ ((D : ℝ) / 128)) ^ q) *
        (B * t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ q * (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4)) :=
      mul_le_mul hL hI (Nat.cast_nonneg _) hR0
    _ = (2 * eulerProduct⁻¹ * B * t ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4)) *
        (t ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((D : ℝ) / 128)) ^ q := by
      rw [mul_pow]
      ring
    _ = _ := by
      rw [← hs]
      rfl

/-- The actual subgroups of the coordinate group times `T` invariant under a symmetry with
nonidentity linear map, summed over these symmetries, number at most `2 ∏ |K_x| (C + Σ)`. -/
theorem sum_tailInvariant_le (T : Type) [Group T] [Finite T] (k : ℕ) (hR : 2 ≤ p.rank)
    (ht : rigidityBase (p.rank + binaryCharacterRank T) *
      (2 : ℝ) ^ (-((p.rank + binaryCharacterRank T : ℕ) : ℝ) / 16) ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * largeRelationBase (p.rank + binaryCharacterRank T) ≤ 1 / 2)
    (hk : ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ k) :
    ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup //
        profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      (Nat.card {H : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c.1) H.1} : ℝ) ≤
      2 * (∏ x : ProfileOccurrence p.multiplicity,
          (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
        (tailRigidityConstant (p.rank + binaryCharacterRank T) +
          terminalGaussianDoubleSum p.rank (Fintype.card (CriticalProfileNonabelianIndex p))
            (binaryCharacterRank T)
            (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k)) := by
  set P := ∏ x : ProfileOccurrence p.multiplicity,
    (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  set C := tailRigidityConstant (p.rank + binaryCharacterRank T)
  have hC : 0 ≤ C := tailRigidityConstant_nonneg _
  set y := largeRelationBase (p.rank + binaryCharacterRank T)
  have hy : 0 ≤ y := largeRelationBase_nonneg _
  let q : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup → ℕ :=
    fun c ↦ (profileSupport criticalBinaryQuotients c).card
  let S : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup → ℝ :=
    fun c ↦ tailSmallSum p.abelianRank (criticalProfileNonabelianChoice p) T (q c)
  have hsplit : ∀ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      (Nat.card {H : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c.1) H.1} : ℝ) ≤ C * y ^ q c.1 + S c.1 := by
    intro c
    refine (tailInvariantSubgroups_card_le_split p.abelianRank (criticalProfileNonabelianChoice p)
      T (tailSymmetryMap p c.1) (tailSymmetryLinear p c.1) (tailSymmetryMap_quotient p c.1)
      (q c.1)).trans ?_
    exact add_le_add (tailInvariant_large_le p T hR ht c.1 c.2) le_rfl
  have hpow : ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      y ^ q c.1 ≤ 2 * P :=
    (sum_subtype_le_univ _ (fun c ↦ y ^ q c) fun c ↦ pow_nonneg hy _).trans
      (sum_pow_support_le_two p hy hsmall)
  have hR1 : 1 ≤ p.rank := by omega
  have hX : (0 : ℝ) ≤ 24 * p.rank := by positivity
  have hsmallsum : ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      S c.1 ≤ 2 * P * terminalGaussianDoubleSum p.rank
        (Fintype.card (CriticalProfileNonabelianIndex p)) (binaryCharacterRank T)
        (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) := by
    have hds : terminalGaussianDoubleSum
        (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p))
        (Fintype.card (CriticalProfileNonabelianIndex p)) (binaryCharacterRank T)
        (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) =
        terminalGaussianDoubleSum p.rank (Fintype.card (CriticalProfileNonabelianIndex p))
          (binaryCharacterRank T) (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) := by
      rw [criticalProfile_product_rank]
    rw [← hds]
    refine (sum_subtype_le_univ _ S fun c ↦ tailSmallSum_nonneg _ _ T _).trans ?_
    exact sum_tailSmall_le p.abelianRank (criticalProfileNonabelianChoice p) T k q hX hk
      (sum_support_lt_le p hR1)
  calc
    _ ≤ ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        (C * y ^ q c.1 + S c.1) := Finset.sum_le_sum fun c _ ↦ hsplit c
    _ = C * ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
          y ^ q c.1 +
        ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
          S c.1 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ C * (2 * P) + 2 * P * terminalGaussianDoubleSum p.rank
          (Fintype.card (CriticalProfileNonabelianIndex p)) (binaryCharacterRank T)
          (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) :=
      add_le_add (mul_le_mul_of_nonneg_left hpow hC) hsmallsum
    _ = _ := by ring

end SymmetricSubgroupAsymptotics
