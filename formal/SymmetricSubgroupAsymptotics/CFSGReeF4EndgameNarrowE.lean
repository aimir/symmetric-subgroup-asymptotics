module

public import SymmetricSubgroupAsymptotics.CFSGEvenTailNarrowE
public import SymmetricSubgroupAsymptotics.ReeF4ExactNormalFormCoreNarrow
public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Endgame

/-!
Re-export of AxiomMath's `CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Endgame`.

This file used to hold a narrow copy of some of that module's declarations, under the same names. AxiomMath's proof of the
classification imports the original, and Lean rejects the duplicate names, so the file now re-exports it. Its public imports are kept so
that importers see the same environment as before.
-/
