module

public import CFSG.Blueprint.NativeSporadic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index

@[expose] public section

/-! Finite native carrier definitions only; no quantitative assumptions. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGNativeFiniteSporadicData
inductive Index where
  | j2 | ru | th

def Model : Index → Type
  | .j2 => CFSG.Blueprint.NativeSporadic.J2
  | .ru => CFSG.Blueprint.NativeSporadic.Ru
  | .th => CFSG.Blueprint.NativeSporadic.Th

instance (i : Index) : Group (Model i) := by cases i <;> dsimp [Model] <;> infer_instance

def actualName : Index → TauCeti.SporadicName
  | .j2 => .J2
  | .ru => .Ru
  | .th => .Th
end SymmetricSubgroupAsymptotics.CFSGNativeFiniteSporadicData
