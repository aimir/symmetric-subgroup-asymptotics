module

public import SymmetricSubgroupAsymptotics.CFSGEvenBlockEndgameNarrowE
public import CFSG.Adapters.TauCetiExceptional.EvenMono
public import CFSG.Adapters.TauCetiExceptional.TwistedE6Carrier
public import CFSG.Adapters.TauCetiExceptional.TwistedE6Dual
public import CFSG.Adapters.TauCetiExceptional.EvenE6d

/-!
Re-export of AxiomMath's `CFSG.Adapters.TauCetiExceptional.EvenE6d`.

This file used to hold a narrow copy of some of that module's declarations, under the same names. AxiomMath's proof of the
classification imports the original, and Lean rejects the duplicate names, so the file now re-exports it. Its public imports are kept so
that importers see the same environment as before.
-/
