module

public import SymmetricSubgroupAsymptotics.CFSGReeF4EquivNarrowE
public import SymmetricSubgroupAsymptotics.CFSGReeF4FiniteRootDataNarrow
public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Model

/-!
Re-export of AxiomMath's `CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Model`.

This file used to hold a narrow copy of some of that module's declarations, under the same names. AxiomMath's proof of the
classification imports the original, and Lean rejects the duplicate names, so the file now re-exports it. Its public imports are kept so
that importers see the same environment as before.
-/
