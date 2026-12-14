import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiExceptionalOriginalSerreImage
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiExceptionalCoordinateKillingRoots
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.TauCetiNormTwoChevalleyParentUnits
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoOriginalSourceUnitImages
import TauCeti.Algebra.Lie.Weights.Root.IntegralBasis

/-! Uniform ORIGINAL simply-laced source images on the actual pinned
native Lie algebra. This is the shared E6/E7/E8 hard-proof installer:
all target Chevalley vectors and integer unit parent coefficients are
constructed internally. The structural Cartan hypotheses are proved by
the literal E6/E7/E8 constructors; no source-span or table is an input. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalSourceImages
open TauCeti LieAlgebra LieAlgebra.IsKilling LieModule
open CFSG.Models.Chevalley CFSGNormTwoRootPairing CFSGIntegerMatrixPairing
open CFSGNormTwoOriginalPositiveSources TauCetiExceptionalOriginalSerreImage

private def transport {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (h : A = B) (f : RationalLie A →ₗ⁅ℚ⁆ L) : RationalLie B →ₗ⁅ℚ⁆ L := by
  cases h
  exact f
private theorem transport_generator {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (h : A = B) (f : RationalLie A →ₗ⁅ℚ⁆ L) (g : CartanMatrix.Generators (Fin n)) :
    transport h f (generator B g) = f (generator A g) := by
  cases h
  rfl

variable (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
local notation "A" => t.cartanMatrix
local notation "Native" => t.lieAlgebra ht
local notation "Cartan" => t.cartanSubalgebra ht
local notation "B" => t.lieBasis ht

def representation : RationalLie A →ₗ⁅ℚ⁆ Native := transport hs (toPinned t ht)
local notation "φ" => representation t ht hs

theorem representation_E (i : Fin t.rank) : φ (generator A (.E i)) = (B).e i := by
  rw [representation, transport_generator, toPinned_generator_E]
theorem representation_H (i : Fin t.rank) : φ (generator A (.H i)) = (B).h i := by
  rw [representation, transport_generator, toPinned_generator_H]
theorem representation_F (i : Fin t.rank) : φ (generator A (.F i)) = (B).f i := by
  rw [representation, transport_generator, toPinned_generator_F]

def nativeRootVector : Weight ℚ Cartan Native → Native :=
  Classical.choose (t.exists_isChevalleySystem ht)
theorem nativeSystem : IsChevalleySystem (t.chevalleyInvolution ht) (nativeRootVector t ht) :=
  Classical.choose_spec (t.exists_isChevalleySystem ht)

variable (hd : ∀ i, A i i = 2) (hp : (rationalMatrix A).PosDef)
    (ho : ∀ i j, i ≠ j → A i j ≤ 0)
    [rootFinite : Fintype (Roots A)] [rootDecidable : DecidableEq (Roots A)]
local notation "eRoots" => @TauCetiExceptionalCoordinateKillingRoots.equiv t ht A hd hs hp ho rootFinite rootDecidable rfl

def nativeVector (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    (k : Positive t.cartanMatrix) : t.lieAlgebra ht :=
  nativeRootVector t ht
    (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix
      hd hs hp ho rootFinite rootDecidable rfl).indexEquiv k.val).val)
local notation "V" => @nativeVector t ht hs hd hp ho rootFinite rootDecidable

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalSourceImages

namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalSourceImages
open TauCeti LieAlgebra LieAlgebra.IsKilling LieModule
open CFSG.Models.Chevalley CFSGNormTwoRootPairing CFSGIntegerMatrixPairing
open CFSGNormTwoOriginalPositiveSources TauCetiExceptionalOriginalSerreImage

theorem simple_target_sign (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    (i : Fin t.rank) :
    ∃ epsilon : ℤ, (epsilon = 1 ∨ epsilon = -1) ∧
      (representation t ht hs) (rootVector (t.cartanMatrix) false i) = epsilon • (@nativeVector t ht hs hd hp ho rootFinite rootDecidable) (simpleRoot (t.cartanMatrix) hd i) := by
  let a : ((t.lieBasis ht)).base.support := ((t.lieBasis ht)).baseSupportEquiv i
  have he : (t.chevalleyInvolution ht) (((t.lieBasis ht)).e (((t.lieBasis ht)).baseSupportEquiv.symm a)) =
      -((t.lieBasis ht)).f (((t.lieBasis ht)).baseSupportEquiv.symm a) := by
    simpa only [a, Equiv.symm_apply_apply] using t.chevalleyInvolution_lieBasis_e ht i
  have h := (nativeSystem t ht).simple_eq_or_eq_neg_of_lieBasis (t.lieBasis ht) a he
  change ∃ epsilon : ℤ, (epsilon = 1 ∨ epsilon = -1) ∧
    (representation t ht hs) (generator (t.cartanMatrix) (.E i)) = epsilon •
      nativeRootVector t ht (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv (coordinateRoot (t.cartanMatrix) hd i)).val
  rw [representation_E,
    @TauCetiExceptionalCoordinateKillingRoots.indexEquiv_simple
      t ht (t.cartanMatrix) hd hs hp ho rootFinite rootDecidable rfl i]
  rcases h with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    simpa only [a, Equiv.symm_apply_apply, one_zsmul] using h.1.symm
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simpa only [a, Equiv.symm_apply_apply, neg_one_zsmul, neg_neg] using
      (congrArg Neg.neg h.1).symm

private theorem signed_bracket_units {L : Type*} [LieRing L]
    (x y z w : L)
    (hx : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ x = e • y)
    (hy : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ⁅y, z⁆ = e • w) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ⁅x, z⁆ = e • w := by
  obtain ⟨e, he, hx⟩ := hx
  obtain ⟨f, hf, hy⟩ := hy
  refine ⟨e * f, ?_, ?_⟩
  · rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> norm_num
  · rw [hx, zsmul_lie, hy, smul_smul]

private theorem target_root_sum (t : DynkinType)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (i : Fin t.rank) (p k : Positive (t.cartanMatrix))
  (hk : k.val.val = p.val.val + Pi.single i 1) : (rootPairing (t.cartanMatrix) hs hp).root k.val =
    (rootPairing (t.cartanMatrix) hs hp).root (coordinateRoot (t.cartanMatrix) hd i) +
      (rootPairing (t.cartanMatrix) hs hp).root p.val := by
  ext j
  have hj := congrFun hk j
  change (k.val.val j : ℚ) = ((Pi.single i (1 : ℤ) : Fin t.rank → ℤ) j : ℚ) +
    (p.val.val j : ℚ)
  simpa only [Pi.add_apply, Int.cast_add, add_comm] using
    congrArg (fun z : ℤ => (z : ℚ)) hj

private def UnitBracket {L : Type*} [LieRing L] (x z w : L) : Prop :=
  ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ⁅x, z⁆ = e • w

private theorem target_parent (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    (i : Fin t.rank) (p k : Positive (t.cartanMatrix))
    (hk : k.val.val = p.val.val + Pi.single i 1) :
    @UnitBracket (t.lieAlgebra ht) (inferInstance : LieRing (t.lieAlgebra ht))
      ((representation t ht hs) (rootVector (t.cartanMatrix) false i)) ((@nativeVector t ht hs hd hp ho rootFinite rootDecidable) p) ((@nativeVector t ht hs hd hp ho rootFinite rootDecidable) k) := by
  refine @signed_bracket_units (t.lieAlgebra ht) (inferInstance : LieRing (t.lieAlgebra ht))
    ((representation t ht hs) (rootVector (t.cartanMatrix) false i)) ((@nativeVector t ht hs hd hp ho rootFinite rootDecidable) (simpleRoot (t.cartanMatrix) hd i)) ((@nativeVector t ht hs hd hp ho rootFinite rootDecidable) p) ((@nativeVector t ht hs hd hp ho rootFinite rootDecidable) k) ?_ ?_
  · exact @simple_target_sign t ht hs hd hp ho rootFinite rootDecidable i
  · have hsum := target_root_sum (t := t) (hs := hs) (hd := hd) (hp := hp) i p k hk
    obtain ⟨eta, heta, hstep⟩ := TauCetiNormTwoChevalleyParentUnits.parent_bracket_unit
      (L := (t.lieAlgebra ht)) (H := t.cartanSubalgebra ht)
      (omega := t.chevalleyInvolution ht) (x := nativeRootVector t ht)
      (t.cartanMatrix) hs hp (@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl) (nativeSystem t ht) (coordinateRoot (t.cartanMatrix) hd i) p.val k.val hsum
    refine ⟨eta, heta, ?_⟩
    exact hstep

/-- Actual unit images for the original positive paths, uniformly on
all valid symmetric norm-two Cartan carriers. No unknown source table. -/
theorem source_image_unit (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    (k : Positive (t.cartanMatrix)) :
    ∃ epsilon : ℤ, (epsilon = 1 ∨ epsilon = -1) ∧
      (representation t ht hs) (source (t.cartanMatrix) hd hs hp false k).val = epsilon • (@nativeVector t ht hs hd hp ho rootFinite rootDecidable) k :=
  CFSGNormTwoOriginalSourceUnitImages.image_is_unit_root (t.cartanMatrix) hd hs hp (representation t ht hs) false (@nativeVector t ht hs hd hp ho rootFinite rootDecidable)
    (@simple_target_sign t ht hs hd hp ho rootFinite rootDecidable)
    (@target_parent t ht hs hd hp ho rootFinite rootDecidable) k

/-- The actual intrinsic Chevalley Z-basis gives primitive reconstruction,
with the full Cartan lattice retained in small characteristic. -/
theorem source_image_intrinsic_basis (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    (k : Positive (t.cartanMatrix)) :
    ∃ epsilon : ℤ, (epsilon = 1 ∨ epsilon = -1) ∧
      (representation t ht hs) (source (t.cartanMatrix) hd hs hp false k).val = epsilon •
        ((((nativeSystem t ht).rootSimpleCorootBasis ((t.lieBasis ht)).base)
          (.inl (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv k.val)) :
            (nativeSystem t ht).chevalleyLieLattice) : (t.lieAlgebra ht)) := by
  simpa only [nativeVector, IsChevalleySystem.coe_rootSimpleCorootBasis_inl] using
    @source_image_unit t ht hs hd hp ho rootFinite rootDecidable k

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalSourceImages
