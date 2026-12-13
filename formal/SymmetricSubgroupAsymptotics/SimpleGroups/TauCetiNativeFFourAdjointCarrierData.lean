module

public import CFSG.Adapters.TauCetiExceptional.BridgeF4
public import CFSG.Adapters.TauCetiExceptional.EvenBridgeF4
public import CFSG.LieType.Chevalley.AdjointCenter

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourOuterBudget
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

 def f4EquivAdjoint (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = q.card) :
    TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩ ≃* adjointGroup .F4 K := by
  have he : Nonempty (AdjointQuotient .F4 K ≃*
      TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) := by
    by_cases hp : q.p = 2
    · exact CFSG.TauCetiBridge.Even.untwistedBridgeEven_F4 q hv hp K hK
    · exact CFSG.TauCetiBridge.untwistedBridge_F4 q hv hp K hK
  exact he.some.symm.trans ((QuotientGroup.quotientMulEquivOfEq
    (center_adjointGroup_eq_bot (τ := .F4) (K := K))).trans QuotientGroup.quotientBot)


end SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourOuterBudget
