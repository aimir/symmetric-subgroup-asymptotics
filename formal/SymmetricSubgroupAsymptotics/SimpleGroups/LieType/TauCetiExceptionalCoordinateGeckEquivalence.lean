import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiExceptionalCoordinateKillingRoots
import TauCeti.LinearAlgebra.RootSystem.GeckConstruction.Symmetry

/-! Literal rational Geck comparison from the old coordinate root system
to the actual pinned native rational root system. The map is a concrete
matrix reindexing induced by proved root-pairing equivalences, with all
numbered H/E/F images retained. No source/group recognition is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiExceptionalCoordinateGeckEquivalence
open TauCeti LieAlgebra
open CFSGNormTwoRootPairing CFSGIntegerMatrixPairing
open CFSGNormTwoGeckGeneratedBasis

variable (t : DynkinType) (ht : t.Valid)
    (A : Matrix (Fin t.rank) (Fin t.rank) ℤ)
    (hd : ∀ i, A i i = 2) (hs : A.transpose = A)
    (hp : (rationalMatrix A).PosDef) (ho : ∀ i j, i ≠ j → A i j ≤ 0)
    [Fintype (Roots A)] [DecidableEq (Roots A)] (hA : A = t.cartanMatrix)


def rootEquiv : (rootPairing A hs hp).Equiv (t.rationalRootSystem ht) :=
  RootPairing.Equiv.comp
    (RootPairing.Equiv.symm _ _ (t.rationalRootSystemEquiv ht))
    (TauCetiExceptionalCoordinateKillingRoots.equiv t ht A hd hs hp ho hA)

def supportEquiv : (coordinateBase A hd hs hp ho).support ≃ (t.rationalBase ht).support :=
  (coordinateIndexEquiv A hd hs hp ho).symm.trans (t.simpleSupportEquiv ht)

theorem rootEquiv_simple (i : Fin t.rank) :
    (rootEquiv t ht A hd hs hp ho hA).indexEquiv (coordinateRoot A hd i) =
      t.simpleIndex ht i := by
  apply (t.rationalRootSystemEquiv ht).indexEquiv.injective
  change (t.rationalRootSystemEquiv ht).indexEquiv
    ((t.rationalRootSystemEquiv ht).indexEquiv.symm
      ((TauCetiExceptionalCoordinateKillingRoots.equiv t ht A hd hs hp ho hA).indexEquiv
        (coordinateRoot A hd i))) = _
  rw [Equiv.apply_symm_apply,
    TauCetiExceptionalCoordinateKillingRoots.indexEquiv_simple t ht A hd hs hp ho hA i]
  exact (DynkinType.rationalRootSystemEquiv_indexEquiv_simpleIndex t ht i).symm

theorem support_compatible (j : (coordinateBase A hd hs hp ho).support) :
    (supportEquiv t ht A hd hs hp ho j : Fin t.numRoots) =
      (rootEquiv t ht A hd hs hp ho hA).indexEquiv j := by
  obtain ⟨i, rfl⟩ := (coordinateIndexEquiv A hd hs hp ho).surjective j
  simp only [supportEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    DynkinType.coe_simpleSupportEquiv]
  exact (rootEquiv_simple t ht A hd hs hp ho hA i).symm

/-- The actual old and pinned Geck Lie carriers are related by a literal
matrix-index permutation. Its underlying map is not chosen by name. -/
def lieEquiv : RootPairing.GeckConstruction.lieAlgebra (coordinateBase A hd hs hp ho) ≃ₗ⁅ℚ⁆ t.lieAlgebra ht :=
  RootPairing.Equiv.geckLieEquivOfEquiv (rootEquiv t ht A hd hs hp ho hA)
    (supportEquiv t ht A hd hs hp ho) (support_compatible t ht A hd hs hp ho hA)

private theorem lieEquiv_val
    (x : RootPairing.GeckConstruction.lieAlgebra (coordinateBase A hd hs hp ho)) :
    ((lieEquiv t ht A hd hs hp ho hA x : t.lieAlgebra ht) :
      Matrix (t.GeckIndex ht) (t.GeckIndex ht) ℚ) =
    Matrix.reindexAlgEquiv ℚ ℚ
      (RootPairing.Equiv.geckIndexEquiv (rootEquiv t ht A hd hs hp ho hA) (supportEquiv t ht A hd hs hp ho))
      x.val := by
  exact RootPairing.Equiv.geckLieEquivOfEquiv_apply (rootEquiv t ht A hd hs hp ho hA)
    (supportEquiv t ht A hd hs hp ho) (support_compatible t ht A hd hs hp ho hA) x

theorem lieEquiv_H (i : Fin t.rank) :
    lieEquiv t ht A hd hs hp ho hA
      ⟨RootPairing.GeckConstruction.h ((coordinateIndexEquiv A hd hs hp ho) i), RootPairing.GeckConstruction.h_mem_lieAlgebra ((coordinateIndexEquiv A hd hs hp ho) i)⟩ =
        (t.lieBasis ht).h i := by
  apply Subtype.ext
  rw [lieEquiv_val,
    RootPairing.Equiv.reindex_geckIndexEquiv_h (rootEquiv t ht A hd hs hp ho hA)
      (supportEquiv t ht A hd hs hp ho) (support_compatible t ht A hd hs hp ho hA),
    DynkinType.coe_lieBasis_h t ht i]
  simp only [supportEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem lieEquiv_E (i : Fin t.rank) :
    lieEquiv t ht A hd hs hp ho hA
      ⟨RootPairing.GeckConstruction.e ((coordinateIndexEquiv A hd hs hp ho) i), RootPairing.GeckConstruction.e_mem_lieAlgebra ((coordinateIndexEquiv A hd hs hp ho) i)⟩ =
        (t.lieBasis ht).e i := by
  apply Subtype.ext
  rw [lieEquiv_val,
    RootPairing.Equiv.reindex_geckIndexEquiv_e (rootEquiv t ht A hd hs hp ho hA)
      (supportEquiv t ht A hd hs hp ho) (support_compatible t ht A hd hs hp ho hA),
    DynkinType.coe_lieBasis_e t ht i]
  simp only [supportEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem lieEquiv_F (i : Fin t.rank) :
    lieEquiv t ht A hd hs hp ho hA
      ⟨RootPairing.GeckConstruction.f ((coordinateIndexEquiv A hd hs hp ho) i), RootPairing.GeckConstruction.f_mem_lieAlgebra ((coordinateIndexEquiv A hd hs hp ho) i)⟩ =
        (t.lieBasis ht).f i := by
  apply Subtype.ext
  rw [lieEquiv_val,
    RootPairing.Equiv.reindex_geckIndexEquiv_f (rootEquiv t ht A hd hs hp ho hA)
      (supportEquiv t ht A hd hs hp ho) (support_compatible t ht A hd hs hp ho hA),
    DynkinType.coe_lieBasis_f t ht i]
  simp only [supportEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

end SymmetricSubgroupAsymptotics.TauCetiExceptionalCoordinateGeckEquivalence
