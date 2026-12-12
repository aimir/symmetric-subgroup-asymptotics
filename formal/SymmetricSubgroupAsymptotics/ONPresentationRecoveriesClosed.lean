module
public import SymmetricSubgroupAsymptotics.ONPresentationRecovery0Closed
public import SymmetricSubgroupAsymptotics.ONPresentationRecovery1Closed
public import SymmetricSubgroupAsymptotics.ONPresentationValidity
public section
namespace SymmetricSubgroupAsymptotics.ONPresentationRecoveriesClosed
open CFSG.Sporadic.ON CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.ONGPL.Native
open ONPresentationWordAlgebra

theorem recoveryA :
    wordProd image (((surjWords ())[0]!).map signedPair) = ga :=
  ONPresentationRecovery0Closed.recovery

theorem recoveryB :
    wordProd image (((surjWords ())[1]!).map signedPair) = gb :=
  ONPresentationRecovery1Closed.recovery

end SymmetricSubgroupAsymptotics.ONPresentationRecoveriesClosed
end
