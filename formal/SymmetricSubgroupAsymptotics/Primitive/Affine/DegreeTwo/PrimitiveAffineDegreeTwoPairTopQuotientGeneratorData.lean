import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairTopTowerCoupledHeads
import SymmetricSubgroupAsymptotics.GroupTheory.DualGeneratorSchurCapacity
import SymmetricSubgroupAsymptotics.Binary.BinaryInvariantCyclicQuotientGenerator
import SymmetricSubgroupAsymptotics.Binary.BinaryNestedQuotientNonfixedCertificate
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2SchurRowDegrees
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationFunctionSelfDual

/-!
# Finite nested-quotient generator declarations for pair tops

The nonfixed part of a two-frame omega filtration uses only one finite fact
about the literal natural module: every nested invariant quotient has a
cyclic dual or binary dimension at most two after removing certified fixed
upper or lower layers. All these alternatives imply the same one-Schur-dimension
bound after inflation along any surjective top map.
-/

-- Lean 4.30's suggestion-index exporter traverses the fully dependent
-- signatures in this namespace for minutes after elaboration. Exclude them
-- from automatic premise suggestions; all declarations are still checked
-- and exported normally, and remain available by name.
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "DegreeTwoPairTopNestedQuotientGeneratorData"

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical MonoidAlgebra

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer

local instance finiteAsModule {G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (rho : Representation (ZMod 2) G V) : Finite rho.asModule :=
  Finite.of_equiv V rho.asModuleEquiv.symm.toEquiv

local instance finiteDimensionalSubmodule {G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod 2) V] [Module (ZMod 2)[G] V]
    [IsScalarTower (ZMod 2) (ZMod 2)[G] V]
    [FiniteDimensional (ZMod 2) V]
    (X : Submodule (ZMod 2)[G] V) : FiniteDimensional (ZMod 2) X :=
  FiniteDimensional.of_injective
    (X.subtype.restrictScalars (ZMod 2)) X.subtype_injective

/-- Realization-free finite generator certificate for every nested quotient
of the literal natural permutation module. -/
structure DegreeTwoPairTopNestedQuotientGeneratorData
    {t : ℕ} (D : DegreeTwoPairTopFiniteInterface t) : Prop where
  certificate : ∀
    (A B : Subrepresentation
      (permutationFunctionRepresentation (ZMod 2) D.top (Fin t)))
    (hAB : A ≤ B),
    BinaryNestedQuotientNonfixedCertificate
      (permutationFunctionRepresentation (ZMod 2) D.top (Fin t)) A B hAB

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
