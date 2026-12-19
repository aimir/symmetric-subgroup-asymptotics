import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleCoThreePrimeTwentyThreeExclusion
import SymmetricSubgroupAsymptotics.GroupTheory.BoundedSharpSuzPrimeThirteenExcludedActualResidual

/-! Refine the SAME original primitive/block witnesses after Suz, retaining
every prior guard and removing actual Co3 using its selected prime23 period. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedSharpCoThreePrimeTwentyThreeExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail OriginalAffineBoundedSharpCoTwoTopRefinement
open BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

def PrimitiveSporadicResidual : Prop :=
  MulAction.IsPreprimitive J (Fin n) ∧
    ∃ D : NonaffineData J (Fin n), ∃ s : CFSG.Sporadic,
      Nonempty (D.Simple ≃* (CFSG.Index.sporadic s).Model) ∧
        (n ≤ 10 → ¬GlobalExcluded s) ∧ ¬IsYSectionModel s ∧
          ¬NewlyExcluded s ∧ ¬ExpandedLargePrimePairTag s ∧ s ≠ .monster ∧ s ≠ .co3

def OriginalNonaffineSporadicResidual : Prop :=
  ∃ ht : MulAction.IsPretransitive J (Fin n),
    letI := ht
    ∃ x₀ : Fin n, ∃ block : OriginalMinimalBlock (A := J) x₀,
      Nat.card block.Fibre ≤ 10 ∧
        ∃ D : NonaffineData block.Component block.Fibre, ∃ s : CFSG.Sporadic,
          Nonempty (D.Simple ≃* (CFSG.Index.sporadic s).Model) ∧
            ¬GlobalExcluded s ∧ ¬IsYSectionModel s ∧ ¬NewlyExcluded s ∧
              ¬ExpandedLargePrimePairTag s ∧ s ≠ .monster ∧ s ≠ .co3

def ActualResidual : Prop := PrimitiveSporadicResidual J ∨ OriginalNonaffineSporadicResidual J

theorem refine_primitive (hhi : n ≤ 21)
    (h : BoundedSharpSuzPrimeThirteenExcludedActualResidual.PrimitiveSporadicResidual J) :
    PrimitiveSporadicResidual J := by
  obtain ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster⟩ := h
  refine ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,?_⟩
  intro hs
  subst s
  exact PrimitiveSocleCoThreePrimeTwentyThreeExclusion.not_co_three_of_degree_le_twentyOne
    D (by simpa only [Nat.card_fin] using! hhi) e

theorem refine_original_nonaffine
    (h : BoundedSharpSuzPrimeThirteenExcludedActualResidual.OriginalNonaffineSporadicResidual J) :
    OriginalNonaffineSporadicResidual J := by
  obtain ⟨ht,hr⟩ := h
  letI := ht
  obtain ⟨x₀,block,hdegree,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster⟩ := hr
  refine ⟨ht,x₀,block,hdegree,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,?_⟩
  intro hs
  subst s
  exact PrimitiveSocleCoThreePrimeTwentyThreeExclusion.not_co_three_of_degree_le_twentyOne
    D (by omega) e

end SymmetricSubgroupAsymptotics.BoundedSharpCoThreePrimeTwentyThreeExcludedActualResidual
