import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoTwoAffineSixteenDiagonalTops
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightAffineSocles
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteNormalRegistrySocleOfQuotientBounds
import SymmetricSubgroupAsymptotics.Binary.BinaryDiagonalSwapAffine
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoTwoAffineSixteenRowSwapTop
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoTwoAffineSixteenRowTwistedTop
import SymmetricSubgroupAsymptotics.Primitive.Affine.AffineWreathNormalGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoTwoAffineSixteenRowWreathTop
import SymmetricSubgroupAsymptotics.GroupTheory.PrimePairWreathNormalGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightRow19NormalChain
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoTwoAffineSixteenRow5DiagonalTop
import SymmetricSubgroupAsymptotics.Primitive.Affine.DiagonalBinaryPermutationProduct
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightRow19LinearWreath
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightRow20AffineSocleClosure
import SymmetricSubgroupAsymptotics.Binary.BinaryDiagonalSwapSubdirectNormalGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoTwoAffineSixteenRow12SubdirectTop
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteNormalChainGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.AffineWreathSimpleComplementNormalGenerators
section

/-! The actual row1 top is the checked local Top18 times the binary block swap. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow1QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row1.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row1.top,
      Subgroup.normalClosure (Set.range x) = N :=
  DiagonalBinaryPermutationProduct.normal_generating_pairs_of_equiv
    PrimitiveAffineDegreeTwoPairedEightAffineTops.Row18.normalChain
    PrimitiveAffineDegreeTwoTwoAffineSixteenDiagonalTops.Row1.modelEquiv N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row1.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row1.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples
    top_normal_generators N.1

/-- Retain the literal interface's original normal-state registry. -/
noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row1.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row1.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow1QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! All actual quotient socles for row2, through its diagonal translation
kernel and the already checked local affine normal chain. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow2QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPairedEightAffineTops

theorem model_normal_generators :
    ∀ N : Subgroup PrimitiveAffineDegreeTwoTwoAffineSixteenRow2SwapTop.Model, N.Normal →
      ∃ x : Fin 2 → PrimitiveAffineDegreeTwoTwoAffineSixteenRow2SwapTop.Model,
        Subgroup.normalClosure (Set.range x) = N :=
  BinaryDiagonalSwap.affine_normal_generating_tuples Row18.linearGroup
    Row18.irreducible (by decide)
    (DiagonalBinaryPermutationProduct.normal_generating_pairs_of_equiv
      Row18.normalChain
      (Row18.modelEquiv.prodCongr (MulEquiv.refl BinaryDiagonalSwap.Binary)))

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row2.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row2.top,
      Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow2SwapTop.modelEquiv.toMonoidHom
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow2SwapTop.modelEquiv.surjective
    model_normal_generators N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row2.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row2.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples
    top_normal_generators N.1

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row2.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row2.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow2QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! Every quotient of the exact original two-affine row3 has socle width2. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow3QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row3.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row3.top,
      Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow3TwistedTop.modelEquiv.toMonoidHom
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow3TwistedTop.modelEquiv.surjective
    PrimitiveAffineDegreeTwoTwistedSingerModels.Row3.normal_generators N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row3.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row3.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples top_normal_generators N.1

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row3.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row3.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow3QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! All original row4 normal quotients inherit the two-generator bound
through the exact local affine wreath projection. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow4QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPairedEightAffineTops
open PrimitiveAffineDegreeTwoTwoAffineSixteenRow4WreathTop

theorem model_normal_generators :
    ∀ N : Subgroup Model, N.Normal →
      ∃ x : Fin 2 → Model, Subgroup.normalClosure (Set.range x) = N := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  letI : IsSimpleGroup R := Row18.linearGroup_isSimpleGroup
  exact AffineModel.wreath_normal_generating_tuples R Row18.irreducible
    firstVector firstVector_ne_zero (by decide)
    (PrimePairWreathNormalGenerators.of_prime_card 7 Row18.linearGroup_card)

theorem top_normal_generators (N : Subgroup Top) (hN : N.Normal) :
    ∃ x : Fin 2 → Top, Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective modelEquiv.toMonoidHom modelEquiv.surjective
    model_normal_generators N hN

theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples top_normal_generators N.1

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row4.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row4.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow4QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! Two ambient normal generators for the literal row5 product and all quotient socles. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow5QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row5.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row5.top,
      Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow5DiagonalTop.modelEquiv.toMonoidHom
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow5DiagonalTop.modelEquiv.surjective
    (normal_generating_pairs_prod_of_normal_total
      PrimitiveAffineDegreeTwoPairedEightRow19NormalChain.top_normal_total
      DiagonalBinaryPermutationProduct.binary_normal_total) N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row5.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row5.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples
    top_normal_generators N.1

/-- Use the original interface's registry, with no replacement of its state type. -/
noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row5.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row5.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow5QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! Original row6 quotient socles from the shared diagonal kernel cover. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow6QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

theorem local_product_normal_generators :
    ∀ N : Subgroup
        (AffineModel.Aff PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.linearGroup ×
          BinaryDiagonalSwap.Binary), N.Normal →
      ∃ x : Fin 2 →
          AffineModel.Aff PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.linearGroup ×
            BinaryDiagonalSwap.Binary,
        Subgroup.normalClosure (Set.range x) = N := by
  let e := PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.modelEquiv.prodCongr
    (MulEquiv.refl BinaryDiagonalSwap.Binary)
  exact normal_generating_tuples_of_surjective e.toMonoidHom e.surjective
    (normal_generating_pairs_prod_of_normal_total
      PrimitiveAffineDegreeTwoPairedEightRow19NormalChain.top_normal_total
      DiagonalBinaryPermutationProduct.binary_normal_total)

theorem model_normal_generators :
    ∀ N : Subgroup PrimitiveAffineDegreeTwoTwoAffineSixteenRow6SwapTop.Model, N.Normal →
      ∃ x : Fin 2 → PrimitiveAffineDegreeTwoTwoAffineSixteenRow6SwapTop.Model,
        Subgroup.normalClosure (Set.range x) = N :=
  BinaryDiagonalSwap.affine_normal_generating_tuples
    PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.linearGroup
    PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.irreducible (by decide)
    local_product_normal_generators

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row6.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row6.top,
      Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow6SwapTop.modelEquiv.toMonoidHom
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow6SwapTop.modelEquiv.surjective
    model_normal_generators N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row6.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row6.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples
    top_normal_generators N.1

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row6.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row6.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow6QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! Every quotient of the exact original two-affine row7 has socle width2. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow7QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row7.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row7.top,
      Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow7TwistedTop.modelEquiv.toMonoidHom
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow7TwistedTop.modelEquiv.surjective
    PrimitiveAffineDegreeTwoTwistedSingerModels.Row7.normal_generators N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row7.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row7.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples top_normal_generators N.1

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row7.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row7.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow7QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! All original row10 normal quotients inherit the two-generator bound
through the exact local affine wreath projection. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow10QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPairedEightAffineTops
open PrimitiveAffineDegreeTwoTwoAffineSixteenRow10WreathTop

theorem model_normal_generators :
    ∀ N : Subgroup Model, N.Normal →
      ∃ x : Fin 2 → Model, Subgroup.normalClosure (Set.range x) = N := by
  exact AffineModel.wreath_normal_generating_tuples R
    PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.irreducible
    firstVector firstVector_ne_zero (by decide)
    PrimitiveAffineDegreeTwoPairedEightRow19LinearWreath.wreath_normal_generating_pairs

theorem top_normal_generators (N : Subgroup Top) (hN : N.Normal) :
    ∃ x : Fin 2 → Top, Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective modelEquiv.toMonoidHom modelEquiv.surjective
    model_normal_generators N hN

theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples top_normal_generators N.1

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row10.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row10.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow10QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! The actual row11 top is the checked local Top20 times the binary block swap. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow11QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row11.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row11.top,
      Subgroup.normalClosure (Set.range x) = N :=
  DiagonalBinaryPermutationProduct.normal_generating_pairs_of_equiv
    PrimitiveAffineDegreeTwoPairedEightAffineTops.Row20.normalChain
    PrimitiveAffineDegreeTwoTwoAffineSixteenDiagonalTops.Row11.modelEquiv N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row11.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row11.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples
    top_normal_generators N.1

/-- Retain the literal interface's original normal-state registry. -/
noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row11.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row11.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow11QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! Original row13 quotient socles from the shared diagonal kernel cover. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow13QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPairedEightAffineTops

theorem model_normal_generators :
    ∀ N : Subgroup PrimitiveAffineDegreeTwoTwoAffineSixteenRow13SwapTop.Model, N.Normal →
      ∃ x : Fin 2 → PrimitiveAffineDegreeTwoTwoAffineSixteenRow13SwapTop.Model,
        Subgroup.normalClosure (Set.range x) = N :=
  BinaryDiagonalSwap.affine_normal_generating_tuples Row20.linearGroup
    Row20.irreducible (by decide)
    (DiagonalBinaryPermutationProduct.normal_generating_pairs_of_equiv
      Row20.normalChain
      (Row20.modelEquiv.prodCongr (MulEquiv.refl BinaryDiagonalSwap.Binary)))

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row13.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row13.top,
      Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow13SwapTop.modelEquiv.toMonoidHom
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow13SwapTop.modelEquiv.surjective
    model_normal_generators N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row13.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row13.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples
    top_normal_generators N.1

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row13.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row13.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow13QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! Uniform normal-generator pairs and every original quotient socle for
the literal row12. Both subdirect alternatives are handled structurally. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow12QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPairedEightAffineTops
open PrimitiveAffineDegreeTwoTwoAffineSixteenRow12SubdirectTop

theorem local_normal_generators :
    ∀ N : Subgroup Local, N.Normal →
      ∃ x : Fin 1 → Local, Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective Row20.modelEquiv.toMonoidHom
    Row20.modelEquiv.surjective
    (normal_generating_singletons_of_finite_normal_total
      (DiagonalBinaryPermutationProduct.normal_total_of_three_chain Row20.normalChain))

theorem model_normal_generators :
    ∀ N : Subgroup Model, N.Normal →
      ∃ x : Fin 2 → Model, Subgroup.normalClosure (Set.range x) = N :=
  BinaryDiagonalSwapSubdirect.normal_generating_tuples φ modelGroup
    (BinaryDiagonalSwap.affine_irreducible R Row20.irreducible)
    first_surjective diagonal_mem pure_swap_mem local_normal_generators
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow13QuotientSocles.model_normal_generators

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row12.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row12.top,
      Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective modelEquiv.toMonoidHom modelEquiv.surjective
    model_normal_generators N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row12.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row12.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples top_normal_generators N.1

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row12.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row12.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow12QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! Every quotient of the exact original two-affine row14 has socle width2. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow14QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

theorem top_normal_generators
    (N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row14.top) (hN : N.Normal) :
    ∃ x : Fin 2 → DegreeTwoTwoAffineSixteenInterfaces.row14.top,
      Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow14TwistedTop.modelEquiv.toMonoidHom
    PrimitiveAffineDegreeTwoTwoAffineSixteenRow14TwistedTop.modelEquiv.surjective
    PrimitiveAffineDegreeTwoTwistedSingerModels.Row14.normal_generators N hN

theorem topSocle
    (N : {N : Subgroup DegreeTwoTwoAffineSixteenInterfaces.row14.top // N.Normal}) :
    SocleNormalGeneratorBound (DegreeTwoTwoAffineSixteenInterfaces.row14.top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples top_normal_generators N.1

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row14.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row14.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow14QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! Every quotient of the original row15 top has cyclic socle as a normal
subgroup. Padding supplies the retained two-position registry interface. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow15QuotientSocles

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPairedEightAffineTops
open PrimitiveAffineDegreeTwoTwoAffineSixteenRow15WreathTop

theorem linear_center_eq_bot : Subgroup.center R = ⊥ := by
  letI : IsSimpleGroup R := Row20.linearGroup_isSimpleGroup
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center R) with h | h
  · exact h
  exfalso
  let s : R := ⟨singer, Row20.singer_mem⟩
  let b : R := ⟨swap, Row20.swap_mem⟩
  have hs : s ∈ Subgroup.center R := by rw [h]; exact Subgroup.mem_top _
  have heq : swap * singer = singer * swap :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hs b)
  have hne : swap * singer ≠ singer * swap := by
    intro he
    have hv := congrArg (fun f : LinearGroup ↦ f firstVector) he
    have hmove : (swap * singer) firstVector ≠ (singer * swap) firstVector := by
      decide +kernel
    exact hmove hv
  exact hne heq

theorem model_normal_generators :
    ∀ N : Subgroup Model, N.Normal →
      ∃ x : Fin 1 → Model, Subgroup.normalClosure (Set.range x) = N := by
  letI : IsSimpleGroup R := Row20.linearGroup_isSimpleGroup
  exact AffineModel.wreath_normal_generating_singletons R Row20.irreducible
    linear_center_eq_bot firstVector firstVector_ne_zero

theorem top_normal_generators (N : Subgroup Top) (hN : N.Normal) :
    ∃ x : Fin 1 → Top, Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective modelEquiv.toMonoidHom modelEquiv.surjective
    model_normal_generators N hN

theorem quotientSocle_one (N : Subgroup Top) [N.Normal] :
    SocleNormalGeneratorBound (Top ⧸ N) 1 :=
  quotientSocleNormalGeneratorBound_of_normal_generating_tuples top_normal_generators N

theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact (quotientSocle_one N.1).mono (by decide)

noncomputable def family :
    DegreeTwoTwoAffineSixteenInterfaces.row15.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  Non2UnipotentPrefixFiniteMenu.FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    DegreeTwoTwoAffineSixteenInterfaces.row15.normalRegistry topSocle

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow15QuotientSocles
end SymmetricSubgroupAsymptotics

end

end
