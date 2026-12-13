module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyNativeFixedConditional
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyPrimePartsSeed
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyOrdersLowerbound
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyBrRecoveryRange
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import Certificates.Kernel.Ly.Words
public import Certificates.Kernel.Ly.Dce
public import Certificates.Kernel.Ly.Tables
public import CFSG.Certificates.Kernel.DceS5Sound
public import CFSG.Certificates.Kernel.DceSPSound
public import Certificates.Kernel.Ly.Bridge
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
