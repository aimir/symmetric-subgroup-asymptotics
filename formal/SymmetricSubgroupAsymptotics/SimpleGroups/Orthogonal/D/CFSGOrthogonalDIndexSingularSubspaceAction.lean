module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDIndexPolarPointAction
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDIndexQuadraticSubspaceCardinality

@[expose] public section

/-! The ACTUAL original projective D automorphism action on ALL
original Q-singular subspaces in ranks>=5, preserving incidence,
inclusion and dimension. No polar-only replacement in characteristic
two and no semilinear/triality assumption is made. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDIndexPlaneFamilyAction
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDIndexBundledQuadratic
open CFSGIncidenceStarReconstruction CFSGOrthogonalDIndexQuadraticSubspacePoints
variable (K : Type) [Field K] [Finite K]

def originalPointPermutationHom (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ) :
    MulAut (elementaryProjective K (s + 5)) →* Equiv.Perm (SingularPoints K s) :=
  (relationAut (PointOrthogonal K s)).subtype.comp (originalPointAction K p s)

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDIndexPlaneFamilyAction
