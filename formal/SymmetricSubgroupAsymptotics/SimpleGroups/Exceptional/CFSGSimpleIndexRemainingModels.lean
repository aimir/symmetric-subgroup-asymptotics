module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
public import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.CFSGAlternatingOuterBound

@[expose] public section

/-! The alternating family is discharged from the concrete simple-index
reduction. The remaining hypothesis below refers only to other literal
models; it is an explicit open reduction, not a CFSG-only endpoint. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics.CFSGReduction
open PrimitiveSocleRawStructure

def ModelSimpleIndexBounds (i : CFSG.Index) : Prop :=
  ∀ ell : ℕ, LeastProperIndex i.Model ell →
    ell ^ 2 < Nat.card i.Model ∧
      (Nat.card (Outer i.Model) : ℝ) ≤ 3 * Real.logb 2 ell

def RemainingSimpleIndexModel : CFSG.Index → Prop
  | .cyclic _ _ => False
  | .alternating _ _ => False
  | _ => True

theorem simpleIndex_model_or_remaining (i : CFSG.Index) :
    ¬ IsMulCommutative i.Model →
      ModelSimpleIndexBounds i ∨ RemainingSimpleIndexModel i := by
  cases i <;> try exact fun _ => Or.inr trivial
  case cyclic p hp =>
    intro hn
    exfalso
    apply hn
    change IsMulCommutative (Multiplicative (ZMod p))
    infer_instance
  case alternating n hn =>
    intro _
    exact Or.inl (CFSGAlternatingOuterBound.simpleIndexBounds n hn)

end SymmetricSubgroupAsymptotics.CFSGReduction
