module

public import CFSG.Adapters.TauCetiExceptional.BigCellG2Three
public import SymmetricSubgroupAsymptotics.CFSGEvenFiniteFieldFrobeniusNarrowE
public import CFSG.Adapters.TauCetiExceptional.EvenDegree

/-!
Re-export of AxiomMath's `CFSG.Adapters.TauCetiExceptional.EvenDegree`.

This file used to hold a narrow copy of some of that module's declarations, under the
same names, to keep import closures small. The Erdős 1162 endpoint imports both the
copy and the original, and Lean rejects the duplicate names, so the file now
re-exports the original. Its public imports are kept so that importers see the same
environment as before.
-/
