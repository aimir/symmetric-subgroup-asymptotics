import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleCoOnePrimeElevenBoundedSharp
import SymmetricSubgroupAsymptotics.GroupTheory.BoundedSharpLyONExcludedActualResidual

/-! Retain the same original-D and original minimal-block witnesses and all
previous guards; pay/exclude actual Co1 by its original positive-word prime11
certificate. The remaining literal tags are J2 and Co2. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedSharpCoOnePrimeElevenExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail OriginalAffineBoundedSharpCoTwoTopRefinement
open BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

def RemainingTwo : CFSG.Sporadic → Prop
  | .j2 | .co2 => True
  | _ => False

theorem tag_of_guards (s : CFSG.Sporadic)
    (hY : ¬IsYSectionModel s) (hnew : ¬NewlyExcluded s)
    (hlarge : ¬ExpandedLargePrimePairTag s) (hm : s ≠ .monster)
    (hc : s ≠ .co3) (hj : s ≠ .j1) (hh : s ≠ .hn) (ht : s ≠ .th)
    (hl : s ≠ .ly) (ho : s ≠ .onan) (hco : s ≠ .co1) : RemainingTwo s := by
  have h3 := BoundedSharpLyONExcludedActualResidual.tag_of_guards
    s hY hnew hlarge hm hc hj hh ht hl ho
  cases s <;> simp_all [RemainingTwo,BoundedSharpLyONExcludedActualResidual.RemainingThree]

def PrimitiveSporadicResidual : Prop :=
  MulAction.IsPreprimitive J (Fin n) ∧
    ∃ D : NonaffineData J (Fin n), ∃ s : CFSG.Sporadic,
      Nonempty (D.Simple ≃* (CFSG.Index.sporadic s).Model) ∧
        (n ≤ 10 → ¬GlobalExcluded s) ∧ ¬IsYSectionModel s ∧
          ¬NewlyExcluded s ∧ ¬ExpandedLargePrimePairTag s ∧
            s ≠ .monster ∧ s ≠ .co3 ∧ s ≠ .j1 ∧ s ≠ .hn ∧ s ≠ .th ∧ s ≠ .ly ∧ s ≠ .onan ∧ s ≠ .co1

def OriginalNonaffineSporadicResidual : Prop :=
  ∃ ht : MulAction.IsPretransitive J (Fin n),
    letI := ht
    ∃ x₀ : Fin n, ∃ block : OriginalMinimalBlock (A := J) x₀,
      Nat.card block.Fibre ≤ 10 ∧
        ∃ D : NonaffineData block.Component block.Fibre, ∃ s : CFSG.Sporadic,
          Nonempty (D.Simple ≃* (CFSG.Index.sporadic s).Model) ∧
            ¬GlobalExcluded s ∧ ¬IsYSectionModel s ∧ ¬NewlyExcluded s ∧
              ¬ExpandedLargePrimePairTag s ∧ s ≠ .monster ∧ s ≠ .co3 ∧ s ≠ .j1 ∧ s ≠ .hn ∧ s ≠ .th ∧ s ≠ .ly ∧ s ≠ .onan ∧ s ≠ .co1

def ActualResidual : Prop := PrimitiveSporadicResidual J ∨ OriginalNonaffineSporadicResidual J

theorem refine_original_nonaffine
    (h : BoundedSharpLyONExcludedActualResidual.OriginalNonaffineSporadicResidual J) :
    OriginalNonaffineSporadicResidual J := by
  obtain ⟨ht,hr⟩ := h
  letI := ht
  obtain ⟨x₀,block,hdegree,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1,hhn,hth,hly,hon⟩ := hr
  refine ⟨ht,x₀,block,hdegree,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1,hhn,hth,hly,hon,?_⟩
  intro hs
  subst s
  exact PrimitiveSocleCoOnePrimeElevenBoundedSharp.not_coOne_of_degree_le_ten D hdegree e

end SymmetricSubgroupAsymptotics.BoundedSharpCoOnePrimeElevenExcludedActualResidual
