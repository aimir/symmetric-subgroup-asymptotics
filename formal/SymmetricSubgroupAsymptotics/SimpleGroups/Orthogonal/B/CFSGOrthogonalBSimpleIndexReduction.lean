module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBSimpleIndexBounds

@[expose] public section

/-! The WHOLE original B family is removed from the exact remaining
simple-index model predicate. Every other original model obligation is
retained literally; no higher-level recognition input is substituted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction
open PrimitiveSocleRawStructure

def RemainingSimpleIndexModelWithoutTypeASuzukiCB : CFSG.Index → Prop
  | .B _ _ _ => False
  | i => RemainingSimpleIndexModelWithoutTypeASuzukiC i

theorem simpleIndex_model_or_remaining_without_typeA_suzuki_C_B (i : CFSG.Index)
    [IsSimpleGroup i.Model] (hn : ¬ IsMulCommutative i.Model) :
    ModelSimpleIndexBounds i ∨ RemainingSimpleIndexModelWithoutTypeASuzukiCB i := by
  cases i <;> try exact simpleIndex_model_or_remaining_without_typeA_suzuki_C _ hn
  case B r q hr hsimple =>
    letI : IsSimpleGroup (CFSG.Models.B r q) := hsimple
    exact Or.inl (typeB_simpleIndexBounds r hr q)

end SymmetricSubgroupAsymptotics.CFSGReduction
