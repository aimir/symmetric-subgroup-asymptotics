import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.HigmanSimsActualNumericalPayload
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGRemainingSolubleSylowNormalizerModels

/-! Remove ONLY HS from numerical21. The normalizer12 callback and all
other inputs are unchanged. The actual numerical payload has no callback. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

attribute [local irreducible] CFSG.Models.Presentations.HS.relators
  HigmanSimsActualNativeEquivalenceLegacy.equiv

/-- The verified HS native specialization on the literal original carrier.
This statement never mentions the payload module's sealed Model alias. -/
theorem higmanSims_modelBounds
    [Finite CFSG.Models.Presentations.HS.Model]
    [IsSimpleGroup CFSG.Models.Presentations.HS.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.HS.Model) :
    ModelBoundsAfterMathieuTwentyFourIndexSquare (.sporadic .hs) := by
  change ∀ ell : ℕ, PrimitiveSocleRawStructure.LeastProperIndex
    CFSG.Models.Presentations.HS.Model ell →
    ell ^ 2 < Nat.card CFSG.Models.Presentations.HS.Model ∧
      PrimitiveSocleRawStructure.SufficientOuterOrderBudget ell
        (Nat.card (PrimitiveSocleRawStructure.Outer CFSG.Models.Presentations.HS.Model))
  intro ell hell
  exact HigmanSimsActualNumericalPayload.polymorphic_bounds
    (G := CFSG.Models.Presentations.HS.Model)
    HigmanSimsActualNativeEquivalenceLegacy.equiv hn ell hell

def RemainingSufficientSimpleIndexAfterHigmanSimsNumerical (i : CFSG.Index) : Prop :=
  RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete i ∧ i ≠ .sporadic .hs

theorem simpleIndex_callback_after_hs_numerical
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterHigmanSimsNumerical i →
        ModelBoundsAfterMathieuTwentyFourIndexSquare i)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete i) :
    ModelBoundsAfterMathieuTwentyFourIndexSquare i := by
  by_cases hm : i = .sporadic .hs
  · subst i
    letI : Finite CFSG.Models.Presentations.HS.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .hs).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.HS.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .hs).Model))
    exact higmanSims_modelBounds hn
  · exact remaining i hn ⟨hi,hm⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
