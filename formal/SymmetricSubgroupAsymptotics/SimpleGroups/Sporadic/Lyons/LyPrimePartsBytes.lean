module

import CFSG.Certificates.Kernel.Common.Harness
public import Certificates.Kernel.Sporadic.RawGen
public import CFSG.Blueprint.NativeSporadic
public import Certificates.Kernel.Sporadic.LyBr.Seed
public import Certificates.Data.Kernel.Spor.Bytes
public import CFSG.Certificates.Kernel.Fam.LySeed.Data.Pay

public section

set_option maxRecDepth 400000

namespace SymmetricSubgroupAsymptotics.LyPrimePartsBytes

theorem seed1_bytes :
    CFSG.KS.Bytes.bytesEqK CFSG.KD.BrLy.LySeedA.chars CFSG.KD.FamLySeed.P1 256 18063 = true := by
  quickRfl

theorem seed2_bytes :
    CFSG.KS.Bytes.bytesEqK CFSG.KD.BrLy.LySeedB.chars CFSG.KD.FamLySeed.P2 256 18063 = true := by
  quickRfl

end SymmetricSubgroupAsymptotics.LyPrimePartsBytes

end
