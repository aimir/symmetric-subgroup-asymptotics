module

public import Certificates.Kernel.VecCert.SlpChain
public import Certificates.Kernel.Sporadic.RawGen
public import Certificates.Data.CFSGNative.Co3.Data
public import CFSG.Certificates.Kernel.Orders.Co3.RelsBind
public import CFSG.Certificates.Kernel.Bounds.Co3Alt.Binding
public import CFSG.Certificates.Kernel.Orders.Co3.GensBind
public import CFSG.Certificates.Kernel.Orders.Co3.Checks.R
public import CFSG.Certificates.Kernel.Orders.Co3.Checks.H
public import CFSG.Certificates.Kernel.Orders.Co3.Checks.D
public import CFSG.Certificates.Kernel.Orders.Co3.Checks.K
public import CFSG.Certificates.Kernel.Orders.Co3.Data.Pay
public import CFSG.Perm.ChainSpec
public import CFSG.Sporadic.Presentation.Common
public import CFSG.Sporadic.Th.F2Spec
public import Certificates.Kernel.VecCert.Co3Bound

/-! Re-export of `Certificates.Kernel.VecCert.Co3Bound`. This file used to repeat that module's
seed and range checks under the same declaration names; the Erdős 1162 endpoint already imports
`Co3Bound`, so a separate copy cannot sit in the same environment. -/
