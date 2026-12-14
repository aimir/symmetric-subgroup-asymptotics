import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalIntrinsicRetraction
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoSimpleUnitPairing
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreIntegralLieAlgebra

/-! Uniform genuine ORIGINAL root/Cartan basis and integer bracket
detectors. Source faithfulness comes from the constructed intrinsic
equivalence, not source simplicity. The detector uses literal integer
pairings, so reduction in characteristic two or three does not replace
integer root-degree separation by modular eigenvalue separation. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalRootCartanBasis
open TauCeti LieAlgebra LieAlgebra.IsKilling
open CFSG.Models.Chevalley CFSGNormTwoRootPairing CFSGIntegerMatrixPairing
open CFSGNormTwoOriginalPositiveSources CFSGSerreDiagram CFSGSerreIntegralLieAlgebra

theorem integralRepresentation_map_lie (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (x y : integralLattice (t.cartanMatrix)) : (@TauCetiSimplyLacedOriginalIntegralImages.integralRepresentation t ht hs hd hp ho rootFinite rootDecidable) ⁅x, y⁆ = ⁅(@TauCetiSimplyLacedOriginalIntegralImages.integralRepresentation t ht hs hd hp ho rootFinite rootDecidable) x, (@TauCetiSimplyLacedOriginalIntegralImages.integralRepresentation t ht hs hd hp ho rootFinite rootDecidable) y⁆ := by
  apply Subtype.ext
  change (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) ⁅x.val, y.val⁆ = ⁅(TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) x.val, (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) y.val⁆
  exact (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs).map_lie x.val y.val

def integralLieEquiv (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] : integralLattice (t.cartanMatrix) ≃ₗ⁅ℤ⁆ (TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).chevalleyLieLattice where
  toFun := (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable)
  map_add' := (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable).map_add
  map_smul' := (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable).map_smul
  invFun := (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable).symm
  left_inv := (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable).symm_apply_apply
  right_inv := (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable).apply_symm_apply
  map_lie' {x y} := @integralRepresentation_map_lie t ht hs hd hp ho rootFinite rootDecidable x y

def sourceBasis (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] : Module.Basis (TauCetiSimplyLacedOriginalSourceSpan.Index t) ℤ (integralLattice (t.cartanMatrix)) := (@TauCetiSimplyLacedOriginalSourceSpan.integralBasis t ht hs hd hp ho rootFinite rootDecidable).map (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable).symm

theorem sourceBasis_image (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (j : (TauCetiSimplyLacedOriginalSourceSpan.Index t)) : (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable) ((@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) j) = (@TauCetiSimplyLacedOriginalSourceSpan.integralBasis t ht hs hd hp ho rootFinite rootDecidable) j := by
  rw [sourceBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

theorem sourceBasis_image_val (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (j : (TauCetiSimplyLacedOriginalSourceSpan.Index t)) : (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) ((@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) j).val = (@TauCetiSimplyLacedOriginalSourceSpan.rationalBasis t ht hs hd hp ho rootFinite rootDecidable) j := by
  rw [←TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv_val t ht hs hd hp ho,
    sourceBasis_image]
  cases j with
  | inl a =>
    rw [TauCetiSimplyLacedOriginalSourceSpan.integralBasis_root,
      TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_root]
  | inr i =>
    rw [TauCetiSimplyLacedOriginalSourceSpan.integralBasis_cartan,
      TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_cartan]

theorem sourceBasis_cartan (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (i : Fin t.rank) : (@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i) = latticeGenerator (t.cartanMatrix) (.H i) := by
  apply TauCetiSimplyLacedOriginalIntrinsicRetraction.integralRepresentation_injective t ht hs hd hp ho
  apply Subtype.ext
  rw [TauCetiSimplyLacedOriginalIntegralImages.integralRepresentation_val,
    TauCetiSimplyLacedOriginalIntegralImages.integralRepresentation_val,
    sourceBasis_image_val, TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_cartan]
  exact (TauCetiSimplyLacedOriginalSourceImages.representation_H t ht hs i).symm

theorem source_cartan_root (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (i : Fin t.rank) (a : Roots (t.cartanMatrix)) :
    ⁅(@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i), (@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a)⁆ =
      integerPairing (t.cartanMatrix) (Pi.single i 1) a.val • (@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a) := by
  apply TauCetiSimplyLacedOriginalIntrinsicRetraction.integralRepresentation_injective t ht hs hd hp ho
  rw [map_smul]
  apply Subtype.ext
  change (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) ⁅((@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i)).val, ((@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a)).val⁆ =
    integerPairing (t.cartanMatrix) (Pi.single i 1) a.val • (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) ((@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a)).val
  rw [LieHom.map_lie, sourceBasis_image_val, sourceBasis_image_val,
    TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_cartan,
    ←Int.cast_smul_eq_zsmul ℚ]
  exact TauCetiSimplyLacedOriginalSourceSpan.basis_diagonal t ht hs hd hp ho i (.inl a)

theorem source_cartan_commute (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (i j : Fin t.rank) : ⁅(@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i), (@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr j)⁆ = 0 := by
  apply TauCetiSimplyLacedOriginalIntrinsicRetraction.integralRepresentation_injective t ht hs hd hp ho
  rw [map_zero]
  apply Subtype.ext
  change (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) ⁅((@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i)).val, ((@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr j)).val⁆ = 0
  rw [LieHom.map_lie, sourceBasis_image_val, sourceBasis_image_val,
    TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_cartan,
    TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_cartan, (t.lieBasis ht).lie_h_h]

private abbrev nativeWeight (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (a : Roots (t.cartanMatrix)) := ((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht (t.cartanMatrix) hd hs hp ho rootFinite rootDecidable rfl).indexEquiv a).val

private theorem simple_apply_coroot (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (a : Roots (t.cartanMatrix)) (i : Fin t.rank) :
    @nativeWeight t ht hs hd hp ho rootFinite rootDecidable (coordinateRoot (t.cartanMatrix) hd i)
      (LieAlgebra.IsKilling.coroot (L := t.lieAlgebra ht) (H := t.cartanSubalgebra ht) (@nativeWeight t ht hs hd hp ho rootFinite rootDecidable a)) =
        (integerPairing (t.cartanMatrix) a.val (Pi.single i 1) : ℚ) := by
  have h := (@TauCetiExceptionalCoordinateKillingRoots.equiv t ht (t.cartanMatrix) hd hs hp ho rootFinite rootDecidable rfl).toHom.pairing (i := coordinateRoot (t.cartanMatrix) hd i) (j := a)
  rw [rootSystem_pairing_apply, pairing_cast] at h
  simpa only [nativeWeight, coordinateRoot, integer_symmetric (t.cartanMatrix) hs] using h

private theorem simple_e_unit (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (i : Fin t.rank) :
    ∃ epsilon : ℤ, (epsilon = 1 ∨ epsilon = -1) ∧
      (t.lieBasis ht).e i = epsilon • (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (@nativeWeight t ht hs hd hp ho rootFinite rootDecidable (coordinateRoot (t.cartanMatrix) hd i)) := by
  obtain ⟨epsilon, hu, he⟩ := TauCetiSimplyLacedOriginalSourceImages.source_image_unit
    t ht hs hd hp ho (simpleRoot (t.cartanMatrix) hd i)
  refine ⟨epsilon, hu, ?_⟩
  rw [source_simple] at he
  change (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (generator (t.cartanMatrix) (.E i)) = _ at he
  rw [TauCetiSimplyLacedOriginalSourceImages.representation_E] at he
  exact he

private theorem native_double_bracket (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (a : Roots (t.cartanMatrix)) (i : Fin t.rank) :
    ⁅⁅(TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (@nativeWeight t ht hs hd hp ho rootFinite rootDecidable a), (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (-@nativeWeight t ht hs hd hp ho rootFinite rootDecidable a)⁆, (t.lieBasis ht).e i⁆ =
      (integerPairing (t.cartanMatrix) a.val (Pi.single i 1) : ℚ) • (t.lieBasis ht).e i := by
  rw [(TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).toIsSl2System.lie_neg _ (LieSubalgebra.isNonZero_coe_root ((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht (t.cartanMatrix) hd hs hp ho rootFinite rootDecidable rfl).indexEquiv a))]
  obtain ⟨epsilon, _, he⟩ := @simple_e_unit t ht hs hd hp ho rootFinite rootDecidable i
  rw [he, lie_zsmul, (TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).toIsSl2System.lie_coroot, simple_apply_coroot]
  exact smul_comm epsilon _ _

private def oppositeIntegral (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (a : Roots (t.cartanMatrix)) : (TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).chevalleyLieLattice :=
  ⟨(TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (-@nativeWeight t ht hs hd hp ho rootFinite rootDecidable a),
    (TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).rootVector_mem_chevalleyLieLattice (-@nativeWeight t ht hs hd hp ho rootFinite rootDecidable a)⟩

def oppositeSource (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (a : Roots (t.cartanMatrix)) : integralLattice (t.cartanMatrix) :=
  (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable).symm (@oppositeIntegral t ht hs hd hp ho rootFinite rootDecidable a)

theorem source_double_bracket (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (a : Roots (t.cartanMatrix)) (i : Fin t.rank) :
    ⁅⁅(@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a), @oppositeSource t ht hs hd hp ho rootFinite rootDecidable a⁆, latticeGenerator (t.cartanMatrix) (.E i)⁆ =
      integerPairing (t.cartanMatrix) a.val (Pi.single i 1) • latticeGenerator (t.cartanMatrix) (.E i) := by
  have he : @integralLieEquiv t ht hs hd hp ho rootFinite rootDecidable (latticeGenerator (t.cartanMatrix) (.E i)) =
      ⟨(t.lieBasis ht).e i, by
        rw [←TauCetiSimplyLacedOriginalSourceImages.representation_E t ht hs i]
        exact TauCetiSimplyLacedOriginalIntegralImages.generator_mem t ht hs hd hp ho (.E i)⟩ := by
    apply Subtype.ext
    exact TauCetiSimplyLacedOriginalSourceImages.representation_E t ht hs i
  change (@integralLieEquiv t ht hs hd hp ho rootFinite rootDecidable).toLieHom
    (latticeGenerator t.cartanMatrix (.E i)) = _ at he
  apply (@integralLieEquiv t ht hs hd hp ho rootFinite rootDecidable).injective
  rw [LieHom.map_lie, LieHom.map_lie, map_smul, he]
  have hr : @integralLieEquiv t ht hs hd hp ho rootFinite rootDecidable ((@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a)) = (@TauCetiSimplyLacedOriginalSourceSpan.integralBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a) :=
    @sourceBasis_image t ht hs hd hp ho rootFinite rootDecidable (.inl a)
  have hop : @integralLieEquiv t ht hs hd hp ho rootFinite rootDecidable (@oppositeSource t ht hs hd hp ho rootFinite rootDecidable a) =
      @oppositeIntegral t ht hs hd hp ho rootFinite rootDecidable a := (@TauCetiSimplyLacedOriginalIntrinsicRetraction.integralEquiv t ht hs hd hp ho rootFinite rootDecidable).apply_symm_apply _
  change (@integralLieEquiv t ht hs hd hp ho rootFinite rootDecidable).toLieHom
    ((@sourceBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a)) = _ at hr
  change (@integralLieEquiv t ht hs hd hp ho rootFinite rootDecidable).toLieHom
    (@oppositeSource t ht hs hd hp ho rootFinite rootDecidable a) = _ at hop
  rw [hr, hop]
  apply Subtype.ext
  change ⁅⁅(((@TauCetiSimplyLacedOriginalSourceSpan.integralBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl a) : (TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).chevalleyLieLattice) : (t.lieAlgebra ht)),
    (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (-@nativeWeight t ht hs hd hp ho rootFinite rootDecidable a)⁆, (t.lieBasis ht).e i⁆ =
      integerPairing (t.cartanMatrix) a.val (Pi.single i 1) • (t.lieBasis ht).e i
  rw [@TauCetiSimplyLacedOriginalSourceSpan.integralBasis_root
    t ht hs hd hp ho rootFinite rootDecidable a]
  exact (@native_double_bracket t ht hs hd hp ho rootFinite rootDecidable a i).trans
    (Int.cast_smul_eq_zsmul ℚ
      (integerPairing t.cartanMatrix a.val (Pi.single i 1)) ((t.lieBasis ht).e i))

/-- This purely structural neighbor condition is discharged for each
actual E6/E7/E8 Cartan diagram; it is not a field/order/model premise. -/
theorem exists_unit_detector (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (hn : ∀ i : Fin t.rank, ∃ j : Fin t.rank, (t.cartanMatrix) i j = -1)
    (a : Roots (t.cartanMatrix)) :
    ∃ i : Fin t.rank, integerPairing (t.cartanMatrix) a.val (Pi.single i 1) = 1 ∨
      integerPairing (t.cartanMatrix) a.val (Pi.single i 1) = -1 :=
  CFSGNormTwoSimpleUnitPairing.exists_simple_unit_pairing_of_neighbors (t.cartanMatrix) hd hs hp hn a

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalRootCartanBasis
