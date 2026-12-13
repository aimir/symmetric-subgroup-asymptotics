module

public import CFSG.Sporadic.Bridge.Co3Surj

public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamCoThreeTauCetiEquivalence

/-- The complete actual upstream bridge, without its intermediate
finite/order hypotheses: those are already discharged in the owner. -/
def equiv : CFSG.Blueprint.NativeSporadic.Co3 ≃* TauCeti.SporadicName.Co3.Group :=
  Classical.choice CFSG.Sporadic.Bridge.Co3.nonempty_mulEquiv

end SymmetricSubgroupAsymptotics.UpstreamCoThreeTauCetiEquivalence
