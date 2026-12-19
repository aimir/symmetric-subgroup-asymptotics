import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleTitsBoundedSharp
import SymmetricSubgroupAsymptotics.Primitive.OriginalAffineBoundedSharpCoTwoTopRefinement
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleThirteenPointTitsExclusion
import SymmetricSubgroupAsymptotics.Primitive.Affine.GeneralFourTwoAlternatingEquiv
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineSixteenOrdinaryGenerators

/-! Cumulative bounded transitive sharp reduction on the original action.
Primitive, original-block, and global failed-half witnesses are distinct.
The twelve actual-top and eleven global small-action exclusions are kept.
No new classification callback or bounded permutation estimate is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BoundedSharpTitsCompleteActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open OriginalAffineBoundedSharpCoTwoTopRefinement

theorem small_action_not_global_excluded
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] (D : NonaffineData G X) (s : CFSG.Sporadic)
    (e : D.Simple ≃* (CFSG.Index.sporadic s).Model)
    (hdegree : Nat.card X ≤ 10) : ¬GlobalExcluded s := by
  intro hs
  rcases hs with hprime | hco3 | hm22
  · exact CFSGSmallActionPrimeProductExclusion.not_excluded_of_degree_le_ten
      D s e hdegree hprime
  · subst s
    exact PrimitiveSocleCoThreeSmallActionExclusion.not_co_three D hdegree e
  · subst s
    exact PrimitiveSocleMathieuTwentyTwoSmallActionExclusion.not_mathieu_twenty_two D hdegree e

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

def PrimitiveAffineResidual : Prop :=
  n = 16 ∧ MulAction.IsPreprimitive J (Fin n) ∧
    Nonempty (PrimitiveAffineProfile J (Fin n)) ∧
      Nonempty (CumulativeGlobalCounterexample 8)

def PrimitiveSporadicResidual : Prop :=
  MulAction.IsPreprimitive J (Fin n) ∧
    ∃ D : NonaffineData J (Fin n), ∃ s : CFSG.Sporadic,
      Nonempty (D.Simple ≃* (CFSG.Index.sporadic s).Model) ∧
        (n ≤ 10 → ¬GlobalExcluded s)

/-- The top belongs to this original affine block, not to the independent
global failed-half action. Its cumulative predicate retains twelve tags. -/
def OriginalAffineTopResidual : Prop :=
  n = 16 ∧ ∃ ht : MulAction.IsPretransitive J (Fin n),
    letI := ht
    ∃ x₀ : Fin n, ∃ block : OriginalMinimalBlock (A := J) x₀,
      Nonempty (PrimitiveAffineProfile block.Component block.Fibre) ∧
        Nonempty (CumulativeActualTopObstruction (G := block.Top) (X := block.Points))

def OriginalNonaffineSporadicResidual : Prop :=
  ∃ ht : MulAction.IsPretransitive J (Fin n),
    letI := ht
    ∃ x₀ : Fin n, ∃ block : OriginalMinimalBlock (A := J) x₀,
      Nat.card block.Fibre ≤ 10 ∧
        ∃ D : NonaffineData block.Component block.Fibre, ∃ s : CFSG.Sporadic,
          Nonempty (D.Simple ≃* (CFSG.Index.sporadic s).Model) ∧ ¬GlobalExcluded s

/-- Every disjunct preserves its literal original action or explicitly
retains the independent global failed-half witness. -/
def ActualResidual : Prop :=
  PrimitiveAffineResidual J ∨ PrimitiveSporadicResidual J ∨
    OriginalAffineTopResidual J ∨ Nonempty (CumulativeGlobalCounterexample 10) ∨
      OriginalNonaffineSporadicResidual J

end SymmetricSubgroupAsymptotics.BoundedSharpTitsCompleteActualResidual
