module
public import SymmetricSubgroupAsymptotics.LyNativeFixedConditional
public import SymmetricSubgroupAsymptotics.LyPrimePartsSeed
public import SymmetricSubgroupAsymptotics.LyOrdersLowerbound
public import SymmetricSubgroupAsymptotics.LyBrRecoveryRange
public import SymmetricSubgroupAsymptotics.LyUpperDirectBridge
public section
namespace SymmetricSubgroupAsymptotics.LyBrNativeFixed
 theorem nonempty_mulEquiv :
    Nonempty (CFSG.Blueprint.NativeSporadic.Ly ≃* TauCeti.SporadicName.Ly.Group) := by
  obtain ⟨φ, hφ⟩ := SymmetricSubgroupAsymptotics.LyBrRecoveryRange.le_range
  have hj : CFSG.Sporadic.Ly.JS ≤ φ.range := by
    apply (Subgroup.closure_le φ.range).2
    intro g hg
    exact hφ g hg
  exact LyNativeFixedConditional.native_fixed LyPrimePartsSeed.det_sA LyPrimePartsSeed.det_sB
    LyOrdersLowerbound.card_dvd ⟨φ, hj⟩ CertificateChecks.KernelBounds.ly
end SymmetricSubgroupAsymptotics.LyBrNativeFixed
end
