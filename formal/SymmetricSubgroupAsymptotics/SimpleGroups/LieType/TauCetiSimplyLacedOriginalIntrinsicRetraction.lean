import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalIntegralImages
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoSignedRootIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoSignedRootIndexCover
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.FiniteIntegralRationalFamilyScaledRetraction

/-! A uniform d=1 retraction for the ORIGINAL simply-laced source into
the actual intrinsic native Chevalley lattice. The preceding installer
proves whole-source spanning and signed integer-unit images internally.
No source action table, rational span, source injection or characteristic
exception is an input to the final retraction or its base change. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct Classical
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalIntrinsicRetraction
open CFSG.Models.Chevalley CFSGNormTwoOriginalPositiveSources CFSGNormTwoOriginalSourceFamily
open CFSGIntegerMatrixPairing CFSGNormTwoRootPairing

variable (t : TauCeti.DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
local notation "A" => t.cartanMatrix
local notation "Native" => t.lieAlgebra ht
local notation "S" => TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht
local notation "φ" => TauCetiSimplyLacedOriginalSourceImages.representation t ht hs
local notation "b" => TauCetiSimplyLacedOriginalSourceSpan.rationalBasis t ht hs hd hp ho
local notation "bZ" => TauCetiSimplyLacedOriginalSourceSpan.integralBasis t ht hs hd hp ho
local notation "fZ" => TauCetiSimplyLacedOriginalIntegralImages.integralRepresentation t ht hs hd hp ho
local notation "J" => BasisIndex A
local notation "slot" => CFSGNormTwoSignedRootIndex.familyIndex A
local notation "family" => vector A hd hs hp

private def epsilon : J → ℤ
  | .inl _ => 1
  | .inr (neg, k) => Classical.choose
      (TauCetiSimplyLacedOriginalIntegralImages.signed_source_coordinates t ht hs hd hp ho neg k)
local notation "eps" => epsilon t ht hs hd hp ho

private theorem epsilon_unit (j : J) : eps j = 1 ∨ eps j = -1 := by
  cases j with
  | inl _ => exact Or.inl rfl
  | inr p => exact (Classical.choose_spec
      (TauCetiSimplyLacedOriginalIntegralImages.signed_source_coordinates
        t ht hs hd hp ho p.1 p.2)).1

private theorem source_image_coordinates (j : J) :
    (b).repr (φ (family j).val) = eps j • Finsupp.single (slot j) 1 := by
  cases j with
  | inl i =>
    change (b).repr (φ (generator A (.H i))) =
      (1 : ℤ) • Finsupp.single (.inr i) 1
    rw [TauCetiSimplyLacedOriginalSourceImages.representation_H,
      ←@TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_cartan
        t ht hs hd hp ho rootFinite rootDecidable i,
      Module.Basis.repr_self, one_zsmul]
  | inr p =>
    obtain ⟨neg, k⟩ := p
    exact (Classical.choose_spec
      (TauCetiSimplyLacedOriginalIntegralImages.signed_source_coordinates
        t ht hs hd hp ho neg k)).2

private theorem rational_integral_coordinates (z : (S).chevalleyLieLattice)
    (i : TauCetiSimplyLacedOriginalSourceSpan.Index t) :
    (b).repr (z : Native) i = ((bZ).repr z i : ℚ) := by
  change ((bZ).baseChange ℚ).repr ((S).chevalleyLieLatticeRationalization.symm (z : Native)) i = _
  rw [TauCeti.IsChevalleySystem.chevalleyLieLatticeRationalization_symm_coe,
    Module.Basis.baseChange_repr_tmul]
  simpa only [smul_eq_mul, mul_one] using
    (Int.cast_smul_eq_zsmul ℚ ((bZ).repr z i) (1 : ℚ)).symm

def integerCoordinates : (S).chevalleyLieLattice →ₗ[ℤ] (J → ℤ) where
  toFun z j := eps j * (bZ).repr z (slot j)
  map_add' z w := by
    funext j
    change eps j * (bZ).repr (z + w) (slot j) =
      eps j * (bZ).repr z (slot j) + eps j * (bZ).repr w (slot j)
    rw [map_add, Finsupp.add_apply, mul_add]
  map_smul' n z := by
    funext j
    change eps j * (bZ).repr (n • z) (slot j) = n * (eps j * (bZ).repr z (slot j))
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
local notation "coordsZ" => integerCoordinates t ht hs hd hp ho

def nativeCoordinates : Native →ₗ[ℚ] (J → ℚ) where
  toFun z j := (eps j : ℚ) * (b).repr z (slot j)
  map_add' z w := by
    funext j
    change (eps j : ℚ) * (b).repr (z + w) (slot j) =
      (eps j : ℚ) * (b).repr z (slot j) + (eps j : ℚ) * (b).repr w (slot j)
    rw [map_add, Finsupp.add_apply, mul_add]
  map_smul' q z := by
    funext j
    change (eps j : ℚ) * (b).repr (q • z) (slot j) =
      q * ((eps j : ℚ) * (b).repr z (slot j))
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring

def sourceCoordinates : RationalLie A →ₗ[ℚ] (J → ℚ) :=
  (nativeCoordinates t ht hs hd hp ho).comp (φ).toLinearMap
local notation "coordsQ" => sourceCoordinates t ht hs hd hp ho

theorem source_coordinates (j : J) : coordsQ (family j).val = Pi.single j 1 := by
  funext k
  change (eps k : ℚ) * (b).repr (φ (family j).val) (slot k) =
    (Pi.single j (1 : ℚ) : J → ℚ) k
  rw [source_image_coordinates, Finsupp.smul_apply]
  by_cases hkj : k = j
  · subst k
    rw [Finsupp.single_eq_same, Pi.single_eq_same]
    rcases epsilon_unit t ht hs hd hp ho j with hj | hj <;> rw [hj] <;> norm_num
  · have hslot : slot k ≠ slot j := fun h => hkj ((slot).injective h)
    simp only [Finsupp.single_eq_of_ne hslot, smul_zero, mul_zero, Pi.single_eq_of_ne hkj]

theorem coordinates_cast (x : integralLattice A) :
    coordsQ x.val = fun j => (coordsZ (fZ x) j : ℚ) := by
  funext j
  change (eps j : ℚ) * (b).repr (φ x.val) (slot j) =
    ((eps j * (bZ).repr (fZ x) (slot j) : ℤ) : ℚ)
  rw [←TauCetiSimplyLacedOriginalIntegralImages.integralRepresentation_val t ht hs hd hp ho x,
    rational_integral_coordinates, Int.cast_mul]

def integralRetraction : (S).chevalleyLieLattice →ₗ[ℤ] integralLattice A :=
  FiniteIntegralFamilyScaledRetraction.retraction family coordsZ
local notation "retractZ" => integralRetraction t ht hs hd hp ho

theorem integralRetraction_leftInverse : Function.LeftInverse retractZ fZ := by
  have hc : ∀ j, coordsQ (family j).val = (1 : ℚ) • Pi.single j 1 := by
    intro j
    rw [source_coordinates, one_smul]
  have h := FiniteIntegralRationalFamilyScaledRetraction.retraction_comp_of_rational_span
    (integralLattice A) fZ family coordsZ coordsQ 1 hc
    (coordinates_cast t ht hs hd hp ho)
    (TauCetiSimplyLacedOriginalSourceSpan.span_eq_top t ht hs hd hp ho)
  intro x
  have hx := LinearMap.congr_fun h x
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, one_smul,
    integralRetraction] using hx

theorem integralRepresentation_injective : Function.Injective fZ :=
  (integralRetraction_leftInverse t ht hs hd hp ho).injective

/-- All-characteristic injection into the intrinsic lattice, not a claim
of injection into every ambient matrix lattice. -/
theorem baseChange_injective (K : Type*) [CommRing K] :
    Function.Injective ((fZ).baseChange K) :=
  SplitLinearTensorInjectivity.baseChange_injective fZ retractZ
    (integralRetraction_leftInverse t ht hs hd hp ho) K

private theorem source_root_image (neg : Bool) (k : Positive A) :
    ∃ epsilon : ℤ, (epsilon = 1 ∨ epsilon = -1) ∧
      fZ (source A hd hs hp neg k) =
        epsilon • bZ (.inl (CFSGNormTwoSignedRootIndex.signedRoot A (neg, k))) := by
  obtain ⟨epsilon, hepsilon, he⟩ :=
    TauCetiSimplyLacedOriginalIntegralImages.signed_source_coordinates t ht hs hd hp ho neg k
  refine ⟨epsilon, hepsilon, ?_⟩
  apply Subtype.ext
  change φ (source A hd hs hp neg k).val =
    epsilon • ((bZ (.inl (CFSGNormTwoSignedRootIndex.signedRoot A (neg, k))) :
      (S).chevalleyLieLattice) : Native)
  have hr : φ (source A hd hs hp neg k).val =
      epsilon • b (.inl (CFSGNormTwoSignedRootIndex.signedRoot A (neg, k))) := by
    apply (b).repr.injective
    rw [map_zsmul, Module.Basis.repr_self]
    exact he
  rw [hr, TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_root,
    TauCetiSimplyLacedOriginalSourceSpan.integralBasis_root]

private theorem basis_mem_range (j : TauCetiSimplyLacedOriginalSourceSpan.Index t) :
    bZ j ∈ (fZ).range := by
  cases j with
  | inr a =>
    refine ⟨CFSGSerreDiagram.latticeGenerator A (.H a), ?_⟩
    apply Subtype.ext
    rw [TauCetiSimplyLacedOriginalIntegralImages.integralRepresentation_val,
      TauCetiSimplyLacedOriginalSourceSpan.integralBasis_cartan]
    exact TauCetiSimplyLacedOriginalSourceImages.representation_H t ht hs a
  | inl q =>
    obtain ⟨⟨neg, k⟩, hq⟩ :=
      CFSGNormTwoSignedRootIndexCover.signedRoot_surjective A hd hs hp ho q
    obtain ⟨epsilon, hepsilon, he⟩ := source_root_image t ht hs hd hp ho neg k
    refine ⟨epsilon • source A hd hs hp neg k, ?_⟩
    rw [map_zsmul, he, hq]
    rcases hepsilon with rfl | rfl <;> simp

theorem integralRepresentation_surjective : Function.Surjective fZ := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←(bZ).span_eq]
  apply Submodule.span_le.mpr
  rintro x ⟨j, rfl⟩
  exact basis_mem_range t ht hs hd hp ho j

/-- The whole original integral source is the actual intrinsic native
Chevalley lattice. This uses original source paths, not image replacement. -/
def integralEquiv : integralLattice A ≃ₗ[ℤ] (S).chevalleyLieLattice :=
  LinearEquiv.ofBijective fZ
    ⟨integralRepresentation_injective t ht hs hd hp ho,
      integralRepresentation_surjective t ht hs hd hp ho⟩

theorem integralEquiv_val (x : integralLattice A) :
    (integralEquiv t ht hs hd hp ho x).val = φ x.val := rfl

def rationalRetraction : Native →ₗ[ℚ] RationalLie A :=
  (Fintype.linearCombination ℚ (CFSGNormTwoSignedSourceSpan.rationalFamily A hd hs hp)).comp
    (nativeCoordinates t ht hs hd hp ho)

theorem rational_reconstruction (x : RationalLie A) :
    rationalRetraction t ht hs hd hp ho (φ x) = x := by
  have hmem : x ∈ Submodule.span ℚ
      (Set.range (CFSGNormTwoSignedSourceSpan.rationalFamily A hd hs hp)) := by
    rw [TauCetiSimplyLacedOriginalSourceSpan.span_eq_top t ht hs hd hp ho]
    trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  have hcoord (j : J) :
      coordsQ (CFSGNormTwoSignedSourceSpan.rationalFamily A hd hs hp j) =
        Pi.single j 1 := source_coordinates t ht hs hd hp ho j
  have hc : coordsQ x = a := by
    rw [←ha]
    simp only [map_sum, map_smul, hcoord]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change Fintype.linearCombination ℚ
    (CFSGNormTwoSignedSourceSpan.rationalFamily A hd hs hp) (coordsQ x) = x
  rw [hc]
  exact ha

include hd hp ho rootFinite rootDecidable in
/-- Rational source injection precedes coefficient extension and requires
no modular matrix-injectivity or centre-zero assertion. -/
theorem representation_injective : Function.Injective φ :=
  (show Function.LeftInverse (rationalRetraction t ht hs hd hp ho) φ from
    rational_reconstruction t ht hs hd hp ho).injective

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalIntrinsicRetraction
