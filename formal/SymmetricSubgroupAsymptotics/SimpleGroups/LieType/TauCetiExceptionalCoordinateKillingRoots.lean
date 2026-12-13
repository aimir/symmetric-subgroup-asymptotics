import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.RootSystem
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGExceptionalNormTwoBases
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoGeckGeneratedBasis

/-! The literal OLD norm-two lattice roots and the native rational Killing
roots are compared by their actual same-numbered Cartan matrices. This is
only a root-pairing equivalence, NOT faithfulness of the original Serre
source or recognition of a finite group. It permits the native integral
Chevalley-basis/string theorems to be applied to the source parent roots.
No root census or characteristic restriction occurs. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiExceptionalCoordinateKillingRoots
open TauCeti LieAlgebra LieAlgebra.IsKilling
open CFSGIntegerMatrixPairing CFSGNormTwoRootPairing CFSGNormTwoGeckGeneratedBasis
open CFSGExceptionalNormTwoBases CFSGExceptionalCartanPositiveDefinite

variable (t : DynkinType) (ht : t.Valid)
    (A : Matrix (Fin t.rank) (Fin t.rank) ℤ)
    (hd : ∀i,A i i=2) (hs : A.transpose=A)
    (hp : (rationalMatrix A).PosDef) (ho : ∀i j,i≠j→A i j≤0)
    [rootFinite : Fintype (Roots A)] [rootDecidable : DecidableEq (Roots A)]

private def supportEquiv :
    (coordinateBase A hd hs hp ho).support ≃ (t.lieBasis ht).base.support :=
  (coordinateIndexEquiv A hd hs hp ho).symm.trans (t.lieBasis ht).baseSupportEquiv

private theorem coordinateIndexEquiv_val (i : Fin t.rank) :
    ((coordinateIndexEquiv A hd hs hp ho i) : Roots A) = coordinateRoot A hd i := rfl

omit rootFinite rootDecidable in
private theorem native_cartan_entry (a b : Fin t.rank) :
    (t.lieBasis ht).base.cartanMatrix
      ((t.lieBasis ht).baseSupportEquiv a) ((t.lieBasis ht).baseSupportEquiv b) =
        t.cartanMatrix a b := by
  have h := congrArg
    (fun M : Matrix (t.lieBasis ht).base.support (t.lieBasis ht).base.support ℤ =>
      M ((t.lieBasis ht).baseSupportEquiv a) ((t.lieBasis ht).baseSupportEquiv b))
    (t.lieBasis ht).cartanMatrix_base_eq
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    DynkinType.lieBasis_A_eq] using h

private theorem cartan_support (hA : A=t.cartanMatrix)
    (i j : (coordinateBase A hd hs hp ho).support) :
    (t.lieBasis ht).base.cartanMatrix (supportEquiv t ht A hd hs hp ho i)
      (supportEquiv t ht A hd hs hp ho j)=
        (coordinateBase A hd hs hp ho).cartanMatrix i j := by
  let a := (coordinateIndexEquiv A hd hs hp ho).symm i
  let b := (coordinateIndexEquiv A hd hs hp ho).symm j
  have hi : coordinateIndexEquiv A hd hs hp ho a = i :=
    (coordinateIndexEquiv A hd hs hp ho).apply_symm_apply i
  have hj : coordinateIndexEquiv A hd hs hp ho b = j :=
    (coordinateIndexEquiv A hd hs hp ho).apply_symm_apply j
  have hsi : supportEquiv t ht A hd hs hp ho i = (t.lieBasis ht).baseSupportEquiv a := rfl
  have hsj : supportEquiv t ht A hd hs hp ho j = (t.lieBasis ht).baseSupportEquiv b := rfl
  calc
    (t.lieBasis ht).base.cartanMatrix (supportEquiv t ht A hd hs hp ho i)
        (supportEquiv t ht A hd hs hp ho j) =
      (t.lieBasis ht).base.cartanMatrix
        ((t.lieBasis ht).baseSupportEquiv a) ((t.lieBasis ht).baseSupportEquiv b) := by
          exact congrArg₂
            (fun u v : (t.lieBasis ht).base.support => (t.lieBasis ht).base.cartanMatrix u v)
            hsi hsj
    _ = t.cartanMatrix a b := native_cartan_entry t ht a b
    _ = A a b := congrArg (fun M : Matrix (Fin t.rank) (Fin t.rank) ℤ => M a b) hA.symm
    _ = (coordinateBase A hd hs hp ho).cartanMatrix
        (coordinateIndexEquiv A hd hs hp ho a) (coordinateIndexEquiv A hd hs hp ho b) :=
      (coordinate_cartan A hd hs hp ho a b).symm
    _ = (coordinateBase A hd hs hp ho).cartanMatrix i j :=
      congrArg₂
        (fun u v : (coordinateBase A hd hs hp ho).support =>
          (coordinateBase A hd hs hp ho).cartanMatrix u v) hi hj

/-- Actual root coordinates are identified with the native rational
Killing weights through the checked Cartan matrix, not through a name. -/
def equiv (hA : A=t.cartanMatrix) :
    (rootPairing A hs hp).Equiv (rootSystem (t.cartanSubalgebra ht)) := by
  letI : (rootPairing A hs hp).IsRootSystem := coordinate_isRootSystem A hd hs hp
  exact (coordinateBase A hd hs hp ho).equivOfCartanMatrixEq
    (t.lieBasis ht).base (supportEquiv t ht A hd hs hp ho)
    (cartan_support t ht A hd hs hp ho hA)

theorem indexEquiv_simple (hA : A=t.cartanMatrix) (i : Fin t.rank) :
    (equiv t ht A hd hs hp ho hA).indexEquiv (coordinateRoot A hd i)=
      (t.lieBasis ht).baseSupportEquiv i := by
  letI : (rootPairing A hs hp).IsRootSystem := coordinate_isRootSystem A hd hs hp
  simpa only [equiv,supportEquiv,Equiv.trans_apply,Equiv.symm_apply_apply,
    coordinateIndexEquiv_val]
    using TauCeti.equivOfCartanMatrixEq_indexEquiv_apply
      (coordinateBase A hd hs hp ho) (t.lieBasis ht).base
      (supportEquiv t ht A hd hs hp ho) (cartan_support t ht A hd hs hp ho hA)
      (coordinateIndexEquiv A hd hs hp ho i)

local instance : Fintype (Roots CartanMatrix.E₆) :=
  CFSGExceptionalNormTwoBases.rootsE6_fintype
local instance : Fintype (Roots CartanMatrix.E₇) :=
  CFSGExceptionalNormTwoBases.rootsE7_fintype
local instance : Fintype (Roots CartanMatrix.E₈) :=
  CFSGExceptionalNormTwoBases.rootsE8_fintype
local instance : DecidableEq (Roots CartanMatrix.E₆) := Classical.decEq _
local instance : DecidableEq (Roots CartanMatrix.E₇) := Classical.decEq _
local instance : DecidableEq (Roots CartanMatrix.E₈) := Classical.decEq _

def E6 : E6Pairing.Equiv (rootSystem (DynkinType.E6.cartanSubalgebra DynkinType.valid_E6)) :=
  @equiv DynkinType.E6 DynkinType.valid_E6 CartanMatrix.E₆ CartanMatrix.E₆_diag
    CartanMatrix.E₆_transpose E6_positive_definite CartanMatrix.E₆_off_diag_nonpos
    CFSGExceptionalNormTwoBases.rootsE6_fintype (Classical.decEq _)
    (by rw [DynkinType.cartanMatrix_E6])

def E7 : E7Pairing.Equiv (rootSystem (DynkinType.E7.cartanSubalgebra DynkinType.valid_E7)) :=
  @equiv DynkinType.E7 DynkinType.valid_E7 CartanMatrix.E₇ CartanMatrix.E₇_diag
    CartanMatrix.E₇_transpose E7_positive_definite CartanMatrix.E₇_off_diag_nonpos
    CFSGExceptionalNormTwoBases.rootsE7_fintype (Classical.decEq _)
    (by rw [DynkinType.cartanMatrix_E7])

def E8 : E8Pairing.Equiv (rootSystem (DynkinType.E8.cartanSubalgebra DynkinType.valid_E8)) :=
  @equiv DynkinType.E8 DynkinType.valid_E8 CartanMatrix.E₈ CartanMatrix.E₈_diag
    CartanMatrix.E₈_transpose E8_positive_definite CartanMatrix.E₈_off_diag_nonpos
    CFSGExceptionalNormTwoBases.rootsE8_fintype (Classical.decEq _)
    (by rw [DynkinType.cartanMatrix_E8])

theorem E6_simple (i : Fin 6) : E6.indexEquiv (coordinateRoot CartanMatrix.E₆ CartanMatrix.E₆_diag i)=
    (DynkinType.E6.lieBasis DynkinType.valid_E6).baseSupportEquiv i :=
  @indexEquiv_simple DynkinType.E6 DynkinType.valid_E6 CartanMatrix.E₆ CartanMatrix.E₆_diag
    CartanMatrix.E₆_transpose E6_positive_definite CartanMatrix.E₆_off_diag_nonpos
    CFSGExceptionalNormTwoBases.rootsE6_fintype (Classical.decEq _)
    (by rw [DynkinType.cartanMatrix_E6]) i

theorem E7_simple (i : Fin 7) : E7.indexEquiv (coordinateRoot CartanMatrix.E₇ CartanMatrix.E₇_diag i)=
    (DynkinType.E7.lieBasis DynkinType.valid_E7).baseSupportEquiv i :=
  @indexEquiv_simple DynkinType.E7 DynkinType.valid_E7 CartanMatrix.E₇ CartanMatrix.E₇_diag
    CartanMatrix.E₇_transpose E7_positive_definite CartanMatrix.E₇_off_diag_nonpos
    CFSGExceptionalNormTwoBases.rootsE7_fintype (Classical.decEq _)
    (by rw [DynkinType.cartanMatrix_E7]) i

theorem E8_simple (i : Fin 8) : E8.indexEquiv (coordinateRoot CartanMatrix.E₈ CartanMatrix.E₈_diag i)=
    (DynkinType.E8.lieBasis DynkinType.valid_E8).baseSupportEquiv i :=
  @indexEquiv_simple DynkinType.E8 DynkinType.valid_E8 CartanMatrix.E₈ CartanMatrix.E₈_diag
    CartanMatrix.E₈_transpose E8_positive_definite CartanMatrix.E₈_off_diag_nonpos
    CFSGExceptionalNormTwoBases.rootsE8_fintype (Classical.decEq _)
    (by rw [DynkinType.cartanMatrix_E8]) i

end SymmetricSubgroupAsymptotics.TauCetiExceptionalCoordinateKillingRoots
