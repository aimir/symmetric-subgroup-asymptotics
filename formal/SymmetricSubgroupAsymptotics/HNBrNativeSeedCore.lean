module
public import CFSG.Sporadic.HN.Commutant
public import Certificates.Data.CFSGNative.HN.Data
public import Certificates.Kernel.Sporadic.HNBr.Seed
public import CFSG.Certificates.Kernel.J4Hub.RegSound
public import CFSG.Certificates.Kernel.Spor.OrdSound
public import Certificates.Kernel.Sporadic.BrChain
public import Certificates.Kernel.Sporadic.OrdCommon
import CFSG.Certificates.Kernel.Common.Harness
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.HNBrNativeSeedCore
open CFSG.KC.Ord CFSG.KS.Ord CFSG.KS.J4Hub CFSG.Sporadic.F5 CFSG.KD.BrHN
local notation "Dt" => CFSG.Sporadic.HN.Native.hnData

theorem consts : CFSG.KC.Ord.constsOK 5 13 1729 133 9 L H CM RM ONE LV HV = true := by quickRfl

theorem mA_eq : mA Dt = ordMat 5 133 13 1729 (RH 16) := by
  have hr := CertificateChecks.KernelSpor.BrChain.run_chain_to (run := decRun P1 256 17976 5 133 13 1729 RM (RH 16)) (fun _ => rfl)
      (decRun_append P1 256 17976 5 133 13 1729 RM (RH 16)) dL (fun k => DA1.getD k 0) 5 1 70759
      rfl rfl D1.all
  have h := seed_sound (hnb := rfl) consts seed1_bytes (by decide +kernel) hr d1_end
  change CFSG.Blueprint.NativeSporadic.decode 5 133 1 CFSG.Sporadic.HN.Native.seedA = _
  rw [HNSeedA.eq, h]

theorem mB_eq : mB Dt = ordMat 5 133 13 1729 (RH 24) := by
  have hr := CertificateChecks.KernelSpor.BrChain.run_chain_to (run := decRun P2 256 17976 5 133 13 1729 RM (RH 24)) (fun _ => rfl)
      (decRun_append P2 256 17976 5 133 13 1729 RM (RH 24)) dL (fun k => DA2.getD k 0) 5 1 70759
      rfl rfl D2.all
  have h := seed_sound (hnb := rfl) consts seed2_bytes (by decide +kernel) hr d2_end
  change CFSG.Blueprint.NativeSporadic.decode 5 133 1 CFSG.Sporadic.HN.Native.seedB = _
  rw [HNSeedB.eq, h]

end SymmetricSubgroupAsymptotics.HNBrNativeSeedCore
end
