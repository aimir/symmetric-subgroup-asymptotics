import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairZeroCutExtension
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairLargeSectionCharacter
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairResidualTop
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairCoordinateSubgroups
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairPermutationGeneratorExtension
import SymmetricSubgroupAsymptotics.Binary.OriginalKernelNormalSubrepresentation
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoRelativeKernelAnchor
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteNormalRegistryQuotientSocle
import SymmetricSubgroupAsymptotics.GroupTheory.SemisimpleModuleGenerators
import SymmetricSubgroupAsymptotics.Binary.BinaryCoupledHeadCertificate

/-!
# Coupled relative heads for a two-frame pair tower

The paired-eight rows use a single finite table on the literal degree-eight
top.  The table bounds three heads simultaneously: the image in the inner
pair kernel, the pair-sum image of the outer kernel, and the remaining
pair-constant quotient after the product/commutator denominator is removed.

This file attaches that table to the three semantic axes constructed from
an arbitrary original normal subgroup.  Thus a generated coupled registry
is enough to prove the exact inequality used in the paired-eight argument;
no enumeration of normal subgroups of the subsequent degree-thirty-two
pair lift is introduced.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer

/-- A generated coupled-head table attached only to its literal finite top.
It is independent of the original pair action and of a realization of the
two-frame tower, so one finite declaration can serve every realization of a
catalogue row. -/
structure DegreeTwoPairTopCoupledRegistryData
    {t : ℕ} (D : DegreeTwoPairTopFiniteInterface t) (cap : ℕ) : Type 1 where
  Generator : Type
  State : Type
  generators : Generator → D.top
  state : State → Subrepresentation
    (permutationFunctionRepresentation (ZMod 2) D.top (Fin t))
  registry : BinaryInvariantCompleteCoupledHeadRegistry
    (permutationFunctionRepresentation (ZMod 2) D.top (Fin t))
    generators state cap

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
