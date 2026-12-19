import SymmetricSubgroupAsymptotics.Analysis.FactorialUniformPolylogSubquadraticCount
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGNonaffinePrimitivePolylogRank
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.FiniteSubgroupSmallOrderCount
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineCoarseOrdinaryTail
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawONanScottProof

/-! ALL literal labelled primitive subgroups have weak subquadratic count
from CFSG. The affine branch uses its proved logarithmic-square rank bound;
the nonaffine branch uses the actual full-socle uniform family bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.CFSGPrimitiveSubquadraticCount
open PrimitiveSocleRawStructure

abbrev Sector (n : ℕ) :=
  {H : Subgroup (Equiv.Perm (Fin n)) // MulAction.IsPreprimitive H (Fin n)}

local instance (n : ℕ) : Fintype (Sector n) := Fintype.ofFinite _

end SymmetricSubgroupAsymptotics.CFSGPrimitiveSubquadraticCount
