import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFour

/-! Construction-only carrier frontier. No upstream exhaustion theorem is
imported, asserted, or replaced by an assumption here. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueCarrierData
open CFSGCatalogueWithNativeGTwoFFour

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)
end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueCarrierData
