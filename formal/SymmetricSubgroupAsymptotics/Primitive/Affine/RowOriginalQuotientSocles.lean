import SymmetricSubgroupAsymptotics.Primitive.Affine.RowOriginalKernelProfile
import SymmetricSubgroupAsymptotics.Primitive.Affine.RowOriginalAbelianAxes
import SymmetricSubgroupAsymptotics.GroupTheory.NaturalThreeProperBinaryRelativeHead
import SymmetricSubgroupAsymptotics.Binary.BinaryKernelZeroProperTopRelativeHeads
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.TwelvePointRemainingStructuralOriginalQuotientSocles
import SymmetricSubgroupAsymptotics.Primitive.Affine.Row67OriginalKernelChart
import SymmetricSubgroupAsymptotics.Primitive.Affine.OriginalFixedFreeMonolithSingletonSocles
import SymmetricSubgroupAsymptotics.GroupTheory.SymmetricThreeSubgroupNormalGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.RowOriginalPrimitiveComponent
import SymmetricSubgroupAsymptotics.Primitive.Affine.Row181OriginalGraphBinding
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveSixKernelCyclicExtension
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveFlexibleProfiles
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteNormalRegistrySocleOfQuotientBounds
import SymmetricSubgroupAsymptotics.Primitive.Affine.Row246ActualSignedImage
import SymmetricSubgroupAsymptotics.Primitive.Affine.ActualBinaryFourMonomialQuotientSocles
import SymmetricSubgroupAsymptotics.GroupTheory.CyclicSocleQuotientTools
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row62OriginalQuotientSocles
open Row62OriginalQuartetFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem relative_head (M : Subgroup Row62Top) [M.Normal] :
    Module.finrank (ZMod 2) (primeRelativeCharacters 2 M)≤2 :=
  BinaryKernelZeroProperTopRelativeHeads.relative_head_le_two
    NaturalThreeProperBinaryRelativeHead.relative_head_zero frame.top top_surjective
    Row62OriginalKernelProfile.commutative Row62OriginalKernelProfile.relative_rank
    Row62OriginalAbelianAxes.cover Row62OriginalAbelianAxes.cover_surjective M
 theorem quotientSocle (N : Subgroup Row62Top) [N.Normal] :
    SocleNormalGeneratorBound (Row62Top ⧸ N) 2 :=
  TwelvePointRemainingStructural.quotientSocle_two_of_original_symmetricThree
    (X:=Fin 12) (by simp) frame.top top_surjective
    Row62OriginalKernelProfile.binary_group relative_head N
end SymmetricSubgroupAsymptotics.Row62OriginalQuotientSocles

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row67OriginalQuotientSocles
open Row67OriginalQuartetFrame Row67OriginalKernelChart
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
 theorem quotientSocle (N : Subgroup Row67Top) [N.Normal] :
    SocleNormalGeneratorBound (Row67Top ⧸ N) 1 := by
  let O := alternatingGroup (Fin 3)
  have hc : Nat.card O=3 := by
    change Nat.card (alternatingGroup (Fin 3))=3
    rw [nat_card_alternatingGroup,Nat.card_fin]
    decide
  letI : NeZero (Nat.card O : ZMod 2) := ⟨by rw [hc]; decide⟩
  exact OriginalFixedFreeMonolithSingletonSocles.quotientSocle frame.top top_surjective R chart
    BinarySymmetricThreeAugmentation.uniform_one O
    NaturalThreeNormalClassification.alternating_le_nontrivial_normal
    BinarySymmetricThreeAugmentation.fixed_free
    (normal_generating_singletons_of_finite_normal_total
      NaturalFourNormalChains.symmetric_three_normal_total) N
end SymmetricSubgroupAsymptotics.Row67OriginalQuotientSocles

end

end

section

/-! Actual literal row181 all-original-quotient socle bound2. All quotient denominators are the
original normal subgroups of Row182Top. The only literature arguments are
the existing primitive socle and bounded catalogue published inputs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row181OriginalBlockKernel
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

theorem quotientSocle_two
    (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence)
    (N : Subgroup Original) [N.Normal] : SocleNormalGeneratorBound (Original ⧸ N) 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : IsCyclic (Equiv.Perm (Fin 2)) := isCyclic_of_prime_card (p := 2) (by
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm])
  exact PrimitiveSixKernelCyclicExtension.quotientSocle_two socle catalogue
    blockFrame.top top_surjective (blockFrame.kernelCoordinate 0) coordinate_zero_injective N

def quotientFamily
    (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    row181Interface.normalRegistry.QuotientSocleGeneratorFamily 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    row181Interface.normalRegistry (fun N => by
      letI := N.2
      exact quotientSocle_two socle catalogue N.1)

end SymmetricSubgroupAsymptotics.Row181OriginalBlockKernel

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row246OriginalQuotientSocles
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
open Row246OriginalAffineEmbedding
open KleinParitySignedBinaryTop (E)

 theorem actual_quotient (N : Subgroup image) [N.Normal] :
    SocleNormalGeneratorBound (image ⧸ N) 2 :=
  ActualBinaryFourMonomialQuotientSocles.quotientSocle
    (TernarySignedPermutationSubgroupSocles.blockPermutation E)
    (TernarySignedPermutationSubgroupSocles.coefficient E)
    (TernarySignedPermutationSubgroupSocles.coefficient_one E)
    (TernarySignedPermutationSubgroupSocles.coefficient_mul E)
    image Row246ActualSignedImage.isPGroup
    (fun L => by letI := L.property; exact Row246ActualSignedImage.relative_heads L.val)
    Row246ActualSignedImage.transitive N

 theorem quotientSocle (N : Subgroup row246Interface.top) [N.Normal] :
    SocleNormalGeneratorBound (row246Interface.top ⧸ N) 2 := by
  let f : image →* row246Interface.top ⧸ N :=
    (QuotientGroup.mk' N).comp originalEquiv.symm.toMonoidHom
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective N).comp originalEquiv.symm.surjective
  exact CyclicSocleQuotientTools.socleBound_equiv
    (QuotientGroup.quotientKerEquivOfSurjective f hf) (actual_quotient f.ker)
end SymmetricSubgroupAsymptotics.Row246OriginalQuotientSocles

end

end
