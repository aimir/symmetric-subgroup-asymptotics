module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeFiniteSporadicData

@[expose] public section

/-! Literal native carrier definitions only. Declarations are moved verbatim
from ConsumerInstallers, in their original namespace; no quantitative imports. -/

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGNativeGTwoFFourConsumerInstallers

inductive Index where
  | finite (j : CFSGNativeFiniteSporadicData.Index)
  | g2 (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
  | f4 (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.F4 q).Valid)

def Model : Index → Type
  | .finite j => CFSGNativeFiniteSporadicData.Model j
  | .g2 q hv => TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩
  | .f4 q hv => TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩

instance (i : Index) : Group (Model i) := by cases i <;> dsimp [Model] <;> infer_instance


end SymmetricSubgroupAsymptotics.CFSGNativeGTwoFFourConsumerInstallers
