module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGSimpleIndexRemainingModels
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.CFSGSuzukiOuterBound

@[expose] public section

/-! Exact simple-index dispatch after proving the pinned Suzuki family.
Only that proved family is removed from the existing open callback. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction
open PrimitiveSocleRawStructure

def RemainingSimpleIndexModelWithoutSuzuki : CFSG.Index→Prop
  | .suzuki _ _ => False
  | i => RemainingSimpleIndexModel i

theorem simpleIndex_model_or_remaining_without_suzuki (i : CFSG.Index)
    [IsSimpleGroup i.Model] (hn : ¬IsMulCommutative i.Model) :
    ModelSimpleIndexBounds i∨RemainingSimpleIndexModelWithoutSuzuki i := by
  cases i <;> try exact simpleIndex_model_or_remaining _ hn
  case suzuki m hm hsimple =>
    letI : IsSimpleGroup (CFSG.Models.Suzuki m) := hsimple
    exact Or.inl (CFSGSuzukiOuterBound.simpleIndexBounds m hm)

end SymmetricSubgroupAsymptotics.CFSGReduction
