import SymmetricSubgroupAsymptotics.Binary.ElementarySylowEightBinaryBlockOrdinary
import SymmetricSubgroupAsymptotics.Binary.ElementarySylowEightTwoBlockOrdinary
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSoclePairedDegreeEightOrdinary
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineDegreeEightSubnormalOrdinaryGenerators
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleElevenPointTitsExclusion

/-! An actual transitive eight-point group with elementary Sylow two is
paid by three ordinary generators, except for a literal primitive
sporadic source of rank greater than three. This residual retains the
SAME original source and Sylow subgroup. It is NOT called a failed
half-degree action: rank four at degree eight satisfies the half bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.ElementarySylowEightOrdinaryCFSGReduction
open PrimitiveSocleRawStructure PrimitiveSocleLargeOneFactorOrdinaryCFSGReduction

variable (J : Subgroup (Equiv.Perm (Fin 8)))
    [MulAction.IsPretransitive J (Fin 8)]

structure PrimitiveSporadicObstruction (P : Sylow 2 J) where
  elementary : ∀ g : P, g^2 = 1
  not_sixteen : ¬16 ∣ Nat.card J
  primitive : MulAction.IsPreprimitive J (Fin 8)
  failed_three : 3 < MarkedC4.genRank J
  socle : NonaffineData J (Fin 8)
  sporadic : CFSG.Sporadic
  equiv : socle.Simple ≃* sporadic.Model

end SymmetricSubgroupAsymptotics.ElementarySylowEightOrdinaryCFSGReduction
