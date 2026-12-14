module

public import CFSG.Adapters.TauCetiExceptional.BridgeG2
public import CFSG.Adapters.TauCetiExceptional.EvenBridgeG2
public import CFSG.LieType.Chevalley.AdjointCenter

@[expose] public section

/-! Literal native G2 carrier equivalence only, moved verbatim from the
outer-budget adapter with the original namespace and public API preserved. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourOuterBudget
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

 def g2EquivAdjoint (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = q.card) :
    TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩ ≃* adjointGroup .G2 K := by
  have he : Nonempty (AdjointQuotient .G2 K ≃*
      TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) := by
    by_cases hp : q.p = 2
    · exact CFSG.TauCetiBridge.Even.untwistedBridgeEven_G2 q hv hp K hK
    · exact CFSG.TauCetiBridge.untwistedBridge_G2 q hv hp K hK
  exact he.some.symm.trans ((QuotientGroup.quotientMulEquivOfEq
    (center_adjointGroup_eq_bot (τ := .G2) (K := K))).trans QuotientGroup.quotientBot)


end SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourOuterBudget
