import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleLargePrimePairBoundedSharp

/-! Actual J3/He/HS/McL large-prime pairs pay their bounded primitive
branches. Original components were already excluded by the SAME global
prime guards. Preserve every earlier Y, Mathieu and J4 refinement and
all original D/block data; no outer/model-order callback is added. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedSharpLargePrimePairsExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail OriginalAffineBoundedSharpCoTwoTopRefinement
open BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open PrimitiveSocleLargePrimePairBoundedSharp (LargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem largePrimePair_global (s : CFSG.Sporadic) (hs : LargePrimePairTag s) : GlobalExcluded s := by
  cases s <;> simp_all [LargePrimePairTag,GlobalExcluded,CFSGSmallActionPrimeProductExclusion.Excluded]

def PrimitiveSporadicResidual : Prop :=
  MulAction.IsPreprimitive J (Fin n) ∧
    ∃ D : NonaffineData J (Fin n), ∃ s : CFSG.Sporadic,
      Nonempty (D.Simple ≃* (CFSG.Index.sporadic s).Model) ∧
        (n ≤ 10 → ¬GlobalExcluded s) ∧ ¬IsYSectionModel s ∧
          ¬NewlyExcluded s ∧ ¬LargePrimePairTag s

def OriginalNonaffineSporadicResidual : Prop :=
  ∃ ht : MulAction.IsPretransitive J (Fin n),
    letI := ht
    ∃ x₀ : Fin n, ∃ block : OriginalMinimalBlock (A := J) x₀,
      Nat.card block.Fibre ≤ 10 ∧
        ∃ D : NonaffineData block.Component block.Fibre, ∃ s : CFSG.Sporadic,
          Nonempty (D.Simple ≃* (CFSG.Index.sporadic s).Model) ∧
            ¬GlobalExcluded s ∧ ¬IsYSectionModel s ∧ ¬NewlyExcluded s ∧ ¬LargePrimePairTag s

def ActualResidual : Prop := PrimitiveSporadicResidual J ∨ OriginalNonaffineSporadicResidual J

theorem refine_original_nonaffine
    (h : BoundedSharpMathieuAndJFourExcludedActualResidual.OriginalNonaffineSporadicResidual J) :
    OriginalNonaffineSporadicResidual J := by
  obtain ⟨ht,hr⟩ := h
  letI := ht
  obtain ⟨x₀,block,hdegree,D,s,⟨e⟩,hglobal,hY,hnew⟩ := hr
  exact ⟨ht,x₀,block,hdegree,D,s,⟨e⟩,hglobal,hY,hnew,
    fun hs => hglobal (largePrimePair_global s hs)⟩

end SymmetricSubgroupAsymptotics.BoundedSharpLargePrimePairsExcludedActualResidual
