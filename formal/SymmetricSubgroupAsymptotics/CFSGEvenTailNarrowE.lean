module

public import SymmetricSubgroupAsymptotics.CFSGEvenDegreeNarrowE
public import CFSG.Adapters.TauCetiExceptional.EvenConj
public import CFSG.Adapters.TauCetiExceptional.BigCellEndgameE
public import CFSG.Adapters.TauCetiExceptional.EvenTail

/-!
Re-export of AxiomMath's `CFSG.Adapters.TauCetiExceptional.EvenTail`.

This file used to hold a narrow copy of some of that module's declarations, under the
same names, to keep import closures small. The Erdős 1162 endpoint imports both the
copy and the original, and Lean rejects the duplicate names, so the file now
re-exports the original. Its public imports are kept so that importers see the same
environment as before.
-/
