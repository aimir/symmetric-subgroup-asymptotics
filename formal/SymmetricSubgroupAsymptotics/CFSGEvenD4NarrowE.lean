module

public import SymmetricSubgroupAsymptotics.CFSGEvenBlockEndgameNarrowE
public import CFSG.Adapters.TauCetiExceptional.EvenMono
public import CFSG.Adapters.TauCetiExceptional.EvenInterface
public import CFSG.Adapters.TauCetiExceptional.TwistedD4Push
public import CFSG.Adapters.TauCetiExceptional.EvenD4

/-!
Re-export of AxiomMath's `CFSG.Adapters.TauCetiExceptional.EvenD4`.

This file used to hold a narrow copy of some of that module's declarations, under the same names. AxiomMath's proof of the
classification imports the original, and Lean rejects the duplicate names, so the file now re-exports it. Its public imports are kept so
that importers see the same environment as before.
-/
