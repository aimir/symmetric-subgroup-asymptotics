import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalRootCartanBasis
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoCoordinateAdjacency
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoMatrixSupportFromWeights
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreLiteralSupportBaseChange
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.GradedRootCartanCentralKernel
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSerreQuadraticSourceTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreQuadraticLieRealization
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoGeckHomogeneousSpan
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoGeckIntegralStepEntries
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreBaseChangePerfect

/-! Uniform all-field CENTRAL kernel of the SAME ORIGINAL simply-laced
source in its actual Geck matrix realization. Literal INTEGER matrix
degrees separate root directions before reduction; native integral Sl2
detectors then eliminate each root coefficient. The remaining Cartan
kernel is proved central. No modular matrix injection is claimed. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical TensorProduct BigOperators
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalAmbientKernel
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open TauCeti CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGSerreIntegralLieAlgebra CFSGSerreDiagram CFSGSerreQuadraticMatrix
open CFSGGradedMatrixSupport CFSGNormTwoGeckLatticeDegree CFSGNormTwoGeckColumns
open CFSGNormTwoGeckIntegralRealization

private theorem transport_integerGenerator {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℤ} {I : Type*} [Fintype I] [DecidableEq I]
    (h : A = B) (M : Data A I) (g : CartanMatrix.Generators (Fin n)) :
    (transportSource h M).integerGenerator g = M.integerGenerator g := by
  cases h
  rfl

variable (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    [(rootPairing t.cartanMatrix hs hp).IsReduced]
    [(rootPairing t.cartanMatrix hs hp).IsIrreducible]

theorem coordinateCartan_eq : CFSGGeckSerreRepresentation.cartan (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) = (t.cartanMatrix) := by
  ext i j
  exact coordinate_cartan_transpose (t.cartanMatrix) hd hs hp ho i j

def data : Data (t.cartanMatrix) ((coordinateBase (t.cartanMatrix) hd hs hp ho).support ⊕ Roots (t.cartanMatrix)) := transportSource (coordinateCartan_eq t hs hd hp ho)
  (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho))

theorem integer_H (i : Fin t.rank) :
    (data t hs hd hp ho).integerGenerator (.H i) = CFSGGeckIntegralMatrices.H (coordinateBase (t.cartanMatrix) hd hs hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i) := by
  rw [data, transport_integerGenerator]
  rfl

theorem integer_E (i : Fin t.rank) :
    (data t hs hd hp ho).integerGenerator (.E i) = CFSGGeckIntegralMatrices.E (coordinateBase (t.cartanMatrix) hd hs hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i) := by
  rw [data, transport_integerGenerator]
  rfl

private theorem rational_H (i : Fin t.rank) :
    (data t hs hd hp ho).rational (generator (t.cartanMatrix) (.H i)) = RootPairing.GeckConstruction.h ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i) := by
  rw [←(data t hs hd hp ho).generator_cast, integer_H]
  exact CFSGGeckIntegralMatrices.map_H (coordinateBase (t.cartanMatrix) hd hs hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i)

private theorem rational_lattice_H (i : Fin t.rank) :
    (data t hs hd hp ho).rational
      (latticeGenerator t.cartanMatrix (.H i)).val =
      RootPairing.GeckConstruction.h
        ((coordinateIndexEquiv t.cartanMatrix hd hs hp ho) i) := by
  change (data t hs hd hp ho).rational (generator t.cartanMatrix (.H i)) = _
  exact rational_H t hs hd hp ho i

theorem rational_root_support (a : Roots (t.cartanMatrix)) :
    Supported (latticeWeight (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho)) (fun w => w + a.val) ((data t hs hd hp ho).rational ((@TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a)).val) := by
  apply CFSGNormTwoMatrixSupportFromWeights.geck_supported_of_eigen (t.cartanMatrix) hd hs hp ho a.val
  intro i
  have h := congrArg (fun x : integralLattice (t.cartanMatrix) => (data t hs hd hp ho).rational x.val)
    (TauCetiSimplyLacedOriginalRootCartanBasis.source_cartan_root t ht hs hd hp ho i a)
  change (data t hs hd hp ho).rational ⁅((@TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i)).val, ((@TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a)).val⁆ =
    (data t hs hd hp ho).rational (integerPairing (t.cartanMatrix) (Pi.single i 1) a.val • ((@TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a)).val) at h
  rw [LieHom.map_lie, map_zsmul,
    TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis_cartan, rational_lattice_H] at h
  simpa only [Int.cast_smul_eq_zsmul, integer_symmetric (t.cartanMatrix) hs] using h

private theorem rational_cartan_support (i : Fin t.rank) :
    Supported (latticeWeight (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho)) id ((data t hs hd hp ho).rational ((@TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i)).val) := by
  rw [TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis_cartan, rational_lattice_H]
  exact supported_congr
    (CFSGNormTwoGeckHomogeneousSpan.rational_H_homogeneous (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i))
    (fun _ => add_zero _)

variable (K : Type) [Field K]

def fieldBasis : Module.Basis (TauCetiSimplyLacedOriginalSourceSpan.Index t) K (Space (t.cartanMatrix) K) := (@TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis t ht hs hd hp ho rootFinite rootDecidable).baseChange K

private theorem fieldBasis_apply (j : (TauCetiSimplyLacedOriginalSourceSpan.Index t)) : (fieldBasis t ht hs hd hp ho K) j = (1 : K) ⊗ₜ[ℤ] (@TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis t ht hs hd hp ho rootFinite rootDecidable) j := by
  simp only [fieldBasis, Module.Basis.baseChange_apply]

private theorem tensor_integer_smul (n : ℤ) (x : integralLattice (t.cartanMatrix)) :
    (1 : K) ⊗ₜ[ℤ] (n • x) = (n : K) • ((1 : K) ⊗ₜ[ℤ] x) := by
  rw [TensorProduct.tmul_smul]
  simp only [int_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

theorem field_root_support (a : Roots (t.cartanMatrix)) :
    Supported (latticeWeight (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho)) (fun w => w + a.val) ((CFSGSerreQuadraticLieRealization.baseChangeLieHom (data t hs hd hp ho) K) ((fieldBasis t ht hs hd hp ho K) (.inl a))) := by
  rw [fieldBasis_apply]
  exact CFSGSerreLiteralSupportBaseChange.baseChange_tmul_support (data t hs hd hp ho) (latticeWeight (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho)) _ _
    (rational_root_support t ht hs hd hp ho a) K 1

private theorem field_cartan_support (i : Fin t.rank) :
    Supported (latticeWeight (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho)) id ((CFSGSerreQuadraticLieRealization.baseChangeLieHom (data t hs hd hp ho) K) ((fieldBasis t ht hs hd hp ho K) (.inr i))) := by
  rw [fieldBasis_apply]
  exact CFSGSerreLiteralSupportBaseChange.baseChange_tmul_support (data t hs hd hp ho) (latticeWeight (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho)) id _
    (rational_cartan_support t ht hs hd hp ho i) K 1

private theorem field_cartan_root (i : Fin t.rank) (a : Roots (t.cartanMatrix)) :
    ⁅(fieldBasis t ht hs hd hp ho K) (.inr i), (fieldBasis t ht hs hd hp ho K) (.inl a)⁆ = (integerPairing (t.cartanMatrix) (Pi.single i 1) a.val : K) • (fieldBasis t ht hs hd hp ho K) (.inl a) := by
  rw [fieldBasis_apply, fieldBasis_apply, spaceBracket_tmul, one_mul,
    TauCetiSimplyLacedOriginalRootCartanBasis.source_cartan_root, tensor_integer_smul]

private theorem field_cartan_commute (i j : Fin t.rank) : ⁅(fieldBasis t ht hs hd hp ho K) (.inr i), (fieldBasis t ht hs hd hp ho K) (.inr j)⁆ = 0 := by
  rw [fieldBasis_apply, fieldBasis_apply, spaceBracket_tmul,
    TauCetiSimplyLacedOriginalRootCartanBasis.source_cartan_commute, TensorProduct.tmul_zero]

private def simpleSource (i : Fin t.rank) : Space (t.cartanMatrix) K :=
  (1 : K) ⊗ₜ[ℤ] latticeGenerator (t.cartanMatrix) (.E i)

private theorem field_double_bracket (a : Roots (t.cartanMatrix)) (i : Fin t.rank) :
    ⁅⁅(fieldBasis t ht hs hd hp ho K) (.inl a), (1 : K) ⊗ₜ[ℤ]
      TauCetiSimplyLacedOriginalRootCartanBasis.oppositeSource t ht hs hd hp ho a⁆,
        simpleSource t K i⁆ =
      (integerPairing (t.cartanMatrix) a.val (Pi.single i 1) : K) • simpleSource t K i := by
  rw [fieldBasis_apply]
  change ⁅⁅(1 : K) ⊗ₜ[ℤ] (@TauCetiSimplyLacedOriginalRootCartanBasis.sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a), (1 : K) ⊗ₜ[ℤ]
      TauCetiSimplyLacedOriginalRootCartanBasis.oppositeSource t ht hs hd hp ho a⁆,
        (1 : K) ⊗ₜ[ℤ] latticeGenerator (t.cartanMatrix) (.E i)⁆ = _
  rw [spaceBracket_tmul, spaceBracket_tmul, one_mul, one_mul,
    TauCetiSimplyLacedOriginalRootCartanBasis.source_double_bracket, tensor_integer_smul]
  rfl

private def simpleEntry (i : Fin t.rank) : Matrix ((coordinateBase (t.cartanMatrix) hd hs hp ho).support ⊕ Roots (t.cartanMatrix)) ((coordinateBase (t.cartanMatrix) hd hs hp ho).support ⊕ Roots (t.cartanMatrix)) K →ₗ[K] K where
  toFun M := M (.inl ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i)) (.inr (negativeIndex (t.cartanMatrix) hs hp ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem simple_entry_one (i : Fin t.rank) :
    simpleEntry t hs hd hp ho K i ((CFSGSerreQuadraticLieRealization.baseChangeLieHom (data t hs hd hp ho) K) (simpleSource t K i)) = 1 := by
  change baseChange (data t hs hd hp ho) K ((1 : K) ⊗ₜ[ℤ] latticeGenerator (t.cartanMatrix) (.E i))
    (.inl ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i)) (.inr (negativeIndex (t.cartanMatrix) hs hp ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i))) = 1
  rw [baseChange_generator, integer_E]
  change (CFSGGeckIntegralMatrices.E (coordinateBase (t.cartanMatrix) hd hs hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i) (.inl ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i))
    (.inr (negativeIndex (t.cartanMatrix) hs hp ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i))) : K) = 1
  rw [CFSGNormTwoGeckIntegralStepEntries.E_inl_inr (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho), negative_val]
  norm_num

variable [Nontrivial (Fin t.rank)]

theorem root_scalar_detection (a : Roots (t.cartanMatrix)) (c : K)
    (hc : c • (CFSGSerreQuadraticLieRealization.baseChangeLieHom (data t hs hd hp ho) K) ((fieldBasis t ht hs hd hp ho K) (.inl a)) = 0) : c = 0 := by
  have hn : ∀ i : Fin t.rank, ∃ j : Fin t.rank, (t.cartanMatrix) i j = -1 := by
    intro i
    obtain ⟨j, _, hj⟩ := CFSGNormTwoCoordinateAdjacency.exists_adjacent_to (t.cartanMatrix) hd hs hp ho i
    exact ⟨j, hj⟩
  obtain ⟨i, hi⟩ := CFSGNormTwoSimpleUnitPairing.exists_simple_unit_pairing_of_neighbors (t.cartanMatrix) hd hs hp hn a
  have hepsilon : (integerPairing (t.cartanMatrix) a.val (Pi.single i 1) : K) = 1 ∨
      (integerPairing (t.cartanMatrix) a.val (Pi.single i 1) : K) = -1 := by
    rcases hi with hi | hi
    · exact Or.inl (by rw [hi, Int.cast_one])
    · exact Or.inr (by rw [hi, Int.cast_neg, Int.cast_one])
  have h := congrArg (fun w : Space (t.cartanMatrix) K => (CFSGSerreQuadraticLieRealization.baseChangeLieHom (data t hs hd hp ho) K) w)
    (field_double_bracket t ht hs hd hp ho K a i)
  rw [LieHom.map_lie, LieHom.map_lie, map_smul] at h
  exact LiteralGradedMatrixKernelDetection.scalar_eq_zero_of_double_bracket
    ((CFSGSerreQuadraticLieRealization.baseChangeLieHom (data t hs hd hp ho) K) ((fieldBasis t ht hs hd hp ho K) (.inl a)))
    ((CFSGSerreQuadraticLieRealization.baseChangeLieHom (data t hs hd hp ho) K) ((1 : K) ⊗ₜ[ℤ]
      TauCetiSimplyLacedOriginalRootCartanBasis.oppositeSource t ht hs hd hp ho a))
    ((CFSGSerreQuadraticLieRealization.baseChangeLieHom (data t hs hd hp ho) K) (simpleSource t K i)) (simpleEntry t hs hd hp ho K i)
    (simple_entry_one t hs hd hp ho K i) _ hepsilon h c hc

include ht in
theorem ambient_kernel_central (z : Space (t.cartanMatrix) K) (hz : baseChange (data t hs hd hp ho) K z = 0) :
    ∀ y : Space (t.cartanMatrix) K, ⁅z, y⁆ = 0 := by
  have hne (a : Roots (t.cartanMatrix)) : a.val ≠ 0 := by
    intro h
    have ha := a.property
    rw [h, map_zero] at ha
    norm_num at ha
  exact GradedRootCartanCentralKernel.kernel_is_central (fieldBasis t ht hs hd hp ho K) (CFSGSerreQuadraticLieRealization.baseChangeLieHom (data t hs hd hp ho) K) (latticeWeight (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho))
    (fun a : Roots (t.cartanMatrix) => a.val) Subtype.val_injective hne
    (field_root_support t ht hs hd hp ho K) (field_cartan_support t ht hs hd hp ho K)
    (fun i a => (integerPairing (t.cartanMatrix) (Pi.single i 1) a.val : K))
    (field_cartan_root t ht hs hd hp ho K) (field_cartan_commute t ht hs hd hp ho K)
    (root_scalar_detection t ht hs hd hp ho K) z hz

include ht hs hd hp ho in
theorem original_bracketSpan_eq_top : CFSGSerreBaseChangePerfect.bracketSpan (t.cartanMatrix) K = ⊤ := by
  apply CFSGSerreBaseChangePerfect.bracketSpan_eq_top
  intro i
  obtain ⟨j, _, hj⟩ := CFSGNormTwoCoordinateAdjacency.exists_adjacent_to (t.cartanMatrix) hd hs hp ho i
  refine ⟨j, ?_⟩
  exact (congrFun (congrFun hs i) j).trans hj

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalAmbientKernel
