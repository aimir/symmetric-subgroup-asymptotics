module
public import SymmetricSubgroupAsymptotics.HNNativeFixedConditional
public import SymmetricSubgroupAsymptotics.HNBrNativePowers
public import SymmetricSubgroupAsymptotics.HNOrdLowerBoundCore
public import SymmetricSubgroupAsymptotics.HNBrPresentationAssembly
public import Certificates.Kernel.HN.Bridge
public section
namespace SymmetricSubgroupAsymptotics.HNBrNativeFixed
/-- Deferred until actual lowerbound, all19 range, and independent upper checks pass. -/
theorem nonempty_mulEquiv :
    Nonempty (CFSG.Blueprint.NativeSporadic.HN ≃* TauCeti.SporadicName.HN.Group) :=
  HNNativeFixedConditional.native_fixed HNBrNativePowers.mA_sq HNBrNativePowers.mB_cube
    HNOrdLowerBoundCore.card_dvd HNBrPresentationAssembly.le_range
    CertificateChecks.KernelBounds.hn
end SymmetricSubgroupAsymptotics.HNBrNativeFixed
end
