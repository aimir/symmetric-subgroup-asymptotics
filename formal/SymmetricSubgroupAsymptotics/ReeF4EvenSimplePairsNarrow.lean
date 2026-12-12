module

public import CFSG.LieType.Chevalley.IntrinsicSimplePairs
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Tits.MsideParabolicEscape.F4AdjointCert
public import CFSG.LieType.Ree.Duality
public import CFSG.LieType.Chevalley.EvenF4SimplePairs

/-!
Re-export of AxiomMath's `CFSG.LieType.Chevalley.EvenF4SimplePairs`.

This file used to hold a narrow copy of some of that module's declarations, under the
same names, to keep import closures small. The Erdős 1162 endpoint imports both the
copy and the original, and Lean rejects the duplicate names, so the file now
re-exports the original. Its public imports are kept so that importers see the same
environment as before.
-/
