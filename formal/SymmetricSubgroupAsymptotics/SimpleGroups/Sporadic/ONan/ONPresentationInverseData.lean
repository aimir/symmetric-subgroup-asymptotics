module
public import Certificates.Kernel.Sporadic.ON2.Words
public import Certificates.Kernel.Sporadic.ON2.GenWords
public meta import Certificates.Kernel.Sporadic.ON2.GenWords
public meta import Certificates.Data.CFSGNative.Bridge.ONGPL
public section
open Lean Elab Command
open CFSG.KC.Tab CFSG.KS.RawGen CFSG.KS.ONGen
-- Small word proposal only: exact7 original images, at most1000 letters each.
elab "#on_inverse7_small_selected" : command => do
  let ws := CFSG.Sporadic.Bridge.ONGPL.Native.imgWords ()
  if ws.size != 7 then throwError "original image count changed"
  if ws.any (fun w => w.length > 1000 || !(w.all fun z => z == 1 || z == -1 || z == 2 || z == -2)) then
    throwError "selected original7-image dictionary bounds failed"
  let inv := ws.map fun w => w.reverse.map fun z => -z
  withSync do
    addTree `SymmetricSubgroupAsymptotics.ONPresentationInverseCodes.WC (inv.map encW)
    addTree `SymmetricSubgroupAsymptotics.ONPresentationInverseCodes.WL (inv.map (·.length))
    addDef `SymmetricSubgroupAsymptotics.ONPresentationInverseCodes.N natT (lit inv.size)
#on_inverse7_small_selected
end
