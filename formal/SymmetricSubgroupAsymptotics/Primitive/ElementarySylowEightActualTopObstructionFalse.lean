import SymmetricSubgroupAsymptotics.Primitive.PrimitiveEightOrdinaryGeneratorsFromCanonicalCoverage
import SymmetricSubgroupAsymptotics.Primitive.OriginalAffineBoundedSharpCoTwoTopRefinement

/-! The literal primitive eight-point action retained by every actual-top
obstruction has rank≤3, contradicting its failed-three field. No CFSG,
model callback, generator hypothesis or original-group IH is required. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ElementarySylowEightActualTopObstructionFalse

 theorem no_primitive_sporadic_obstruction
    (J : Subgroup (Equiv.Perm (Fin 8))) [MulAction.IsPretransitive J (Fin 8)]
    (P : Sylow 2 J) :
    ¬Nonempty (ElementarySylowEightOrdinaryCFSGReduction.PrimitiveSporadicObstruction J P) := by
  rintro ⟨w⟩
  exact (not_lt_of_ge (PrimitiveEightOrdinaryGeneratorsFromCanonicalCoverage.genRank_le_three
    J w.primitive)) w.failed_three

theorem no_actual_sporadic_obstruction {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] :
    ¬Nonempty (ElementarySylowEightFaithfulActionOrdinary.ActualSporadicObstruction
      (G := G) (X := X)) := by
  rintro ⟨w⟩
  exact (not_lt_of_ge (PrimitiveEightOrdinaryGeneratorsFromCanonicalCoverage.genRank_le_three
    _ w.obstruction.primitive)) w.obstruction.failed_three

theorem no_cumulative_actual_top_obstruction {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] :
    ¬Nonempty (OriginalAffineBoundedSharpCoTwoTopRefinement.CumulativeActualTopObstruction
      (G := G) (X := X)) := by
  rintro ⟨w⟩
  exact no_actual_sporadic_obstruction ⟨w.val⟩

end SymmetricSubgroupAsymptotics.ElementarySylowEightActualTopObstructionFalse
