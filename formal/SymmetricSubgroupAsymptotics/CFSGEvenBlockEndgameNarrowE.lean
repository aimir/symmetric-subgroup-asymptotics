module

public import SymmetricSubgroupAsymptotics.CFSGEvenTailNarrowE
public import CFSG.Adapters.TauCetiExceptional.TwistedIsogeny
public import CFSG.LieType.Chevalley.G2FieldFourEvenSimplePairs
public import CFSG.Adapters.TauCetiExceptional.EvenBlockEndgame

/-!
Re-export of AxiomMath's `CFSG.Adapters.TauCetiExceptional.EvenBlockEndgame`.

This file used to hold a narrow copy of some of that module's declarations, under the same names. AxiomMath's proof of the
classification imports the original, and Lean rejects the duplicate names, so the file now re-exports it. Its public imports are kept so
that importers see the same environment as before.
-/
