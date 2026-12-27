
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoCharacterIntervalRawEnvelope
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7CompleteCharacterIntervalSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource

/-!
# Weighted sources: `PrimitiveAffineDegreeTwoCharacterIntervalRawEnvelope`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeTwoCharacterIntervalRawEnvelope`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeTwoCharacterIntervalRawEnvelope`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeTwoCharacterIntervalRawEnvelope`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace CompleteCharacterIntervalData
open _root_.SymmetricSubgroupAsymptotics.CompleteCharacterIntervalData hiding quotientSummedEnvelope
variable {w : ℕ} {U : Subgroup (Equiv.Perm (Fin w))}
  (D : CompleteCharacterIntervalData U)
/-- Source-summed raw character interval, before any physical pointing. -/
noncomputable def quotientSummedEnvelope
    (lit : PreE7CharacterLiterature) :
    Non2UnipotentPrefixFiniteMenu.PreE7DegreeTwoPairQuotientSummedEnvelope U where
  R := U ⧸ D.E
  mainCoefficient := 1
  coldCoefficient := fun _ => D.tailConstant
  eta := 0
  theta := D.theta
  mainCoefficient_nonneg := zero_le_one
  coldCoefficient_nonneg := fun _ => D.tailConstant_nonneg
  exceptionalRaw := fun _ => 0
  exceptionalRaw_nonneg := fun _ => le_rfl
  summed := fun b => by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun (J : Subgroup (Equiv.Perm (Fin b))) _ =>
        D.completeQuotientWeight_le_rawEnvelope lit J)
    simpa only [zero_mul, Real.rpow_zero, mul_one, one_mul, add_zero] using! h
  weightedSummed := fun b W => by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun (J : Subgroup (Equiv.Perm (Fin b))) _ =>
        mul_le_mul_of_nonneg_left (D.completeQuotientWeight_le_rawEnvelope lit J)
          (W.weight_nonneg J))
    simpa only [zero_mul, Real.rpow_zero, mul_one, one_mul, add_zero, mul_zero] using! h

end CompleteCharacterIntervalData
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
