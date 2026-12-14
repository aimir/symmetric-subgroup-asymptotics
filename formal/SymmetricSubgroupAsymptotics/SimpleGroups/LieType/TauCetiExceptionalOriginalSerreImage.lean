import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SerrePresentation
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreImageIntegralLattice

/-! Actual same-presentation Lie maps and integral images. This is a
surjective source-to-pinned-Lie comparison, not Serre injectivity or an
equivalence of historical/native finite groups. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiExceptionalOriginalSerreImage
open TauCeti CFSG.Models.Chevalley CFSGSerreImageIntegralLattice

def toPinned (t : DynkinType) (ht : t.Valid) :
    RationalLie t.cartanMatrix.transpose →ₗ⁅ℚ⁆ t.lieAlgebra ht :=
  t.serreLift ht

theorem toPinned_surjective (t : DynkinType) (ht : t.Valid) :
    Function.Surjective (toPinned t ht) :=
  t.serreLift_surjective ht

theorem toPinned_generator_H (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    toPinned t ht (generator t.cartanMatrix.transpose (.H i)) = (t.lieBasis ht).h i :=
  t.serreLift_serreH ht i

theorem toPinned_generator_E (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    toPinned t ht (generator t.cartanMatrix.transpose (.E i)) = (t.lieBasis ht).e i :=
  t.serreLift_serreE ht i

theorem toPinned_generator_F (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    toPinned t ht (generator t.cartanMatrix.transpose (.F i)) = (t.lieBasis ht).f i :=
  t.serreLift_serreF ht i

theorem E6_cartan_transpose : DynkinType.E6.cartanMatrix.transpose = CartanMatrix.E₆ := by
  change (CartanMatrix.E 6).transpose = CartanMatrix.E 6
  exact CartanMatrix.E_transpose 6

theorem E7_cartan_transpose : DynkinType.E7.cartanMatrix.transpose = CartanMatrix.E₇ := by
  change (CartanMatrix.E 7).transpose = CartanMatrix.E 7
  exact CartanMatrix.E_transpose 7

theorem E8_cartan_transpose : DynkinType.E8.cartanMatrix.transpose = CartanMatrix.E₈ := by
  change (CartanMatrix.E 8).transpose = CartanMatrix.E 8
  exact CartanMatrix.E_transpose 8

theorem E6_integralImage :
    (integralLattice DynkinType.E6.cartanMatrix.transpose).map
      ((toPinned DynkinType.E6 DynkinType.valid_E6).toLinearMap.restrictScalars ℤ) =
      targetLattice DynkinType.E6.cartanMatrix.transpose
        (toPinned DynkinType.E6 DynkinType.valid_E6) :=
  image_eq_targetLattice _ _

theorem E7_integralImage :
    (integralLattice DynkinType.E7.cartanMatrix.transpose).map
      ((toPinned DynkinType.E7 DynkinType.valid_E7).toLinearMap.restrictScalars ℤ) =
      targetLattice DynkinType.E7.cartanMatrix.transpose
        (toPinned DynkinType.E7 DynkinType.valid_E7) :=
  image_eq_targetLattice _ _

theorem E8_integralImage :
    (integralLattice DynkinType.E8.cartanMatrix.transpose).map
      ((toPinned DynkinType.E8 DynkinType.valid_E8).toLinearMap.restrictScalars ℤ) =
      targetLattice DynkinType.E8.cartanMatrix.transpose
        (toPinned DynkinType.E8 DynkinType.valid_E8) :=
  image_eq_targetLattice _ _

end SymmetricSubgroupAsymptotics.TauCetiExceptionalOriginalSerreImage
