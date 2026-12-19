module

public import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryMonomialOrbitUniform
public import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.LinearSemidirectSubgroupKernelChart
public import SymmetricSubgroupAsymptotics.GroupTheory.NormalGeneratorQuotientSocles
public import SymmetricSubgroupAsymptotics.Binary.CyclicOrbitBinarySignNormalGenerators
public import SymmetricSubgroupAsymptotics.GroupTheory.AffineSimpleComplementNormalChain
public import SymmetricSubgroupAsymptotics.GroupTheory.NormalChainSocleGenerators
public import SymmetricSubgroupAsymptotics.GroupTheory.CyclicSocleQuotientTools
public import SymmetricSubgroupAsymptotics.GroupTheory.NaturalFourNormalChains
public import SymmetricSubgroupAsymptotics.GroupTheory.CentralBinaryProductNormalAxes
public import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryFourBlockPermutationGenerators
public import SymmetricSubgroupAsymptotics.GroupTheory.MetacyclicNormalGenerators
public import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoCentralProductModels

@[expose] public section

/-! Uniform normal bounds on actual signed ternary affine subgroups over
a cyclic point orbit. The binary sign kernel and ternary translation
kernel each contribute at most one generator. Both projected subgroups
are literal images; block lifts can carry signs and translations. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.TernarySignedPermutationSubgroupSocles

open SemidirectProduct

variable {R X : Type} [Group R] [MulAction R X] [Fintype X] [DecidableEq X]
  (E : Subrepresentation
    (CyclicOrbitBinarySignNormalGenerators.permutationRepresentation (R := R) (X := X)))

abbrev SignModel := CyclicOrbitBinarySignNormalGenerators.Model E

def blockPermutation : SignModel E →* Equiv.Perm X :=
  (MulAction.toPermHom R X).comp (rightHom : SignModel E →* R)

end SymmetricSubgroupAsymptotics.TernarySignedPermutationSubgroupSocles

end
