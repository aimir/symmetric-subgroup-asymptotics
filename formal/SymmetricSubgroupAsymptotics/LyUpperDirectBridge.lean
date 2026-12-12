module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import Certificates.Kernel.Ly.Words
public import Certificates.Kernel.Ly.Dce
public import Certificates.Kernel.Ly.Tables
public import CFSG.Certificates.Kernel.DceS5Sound
public import CFSG.Certificates.Kernel.DceSPSound
public import Certificates.Kernel.Ly.Bridge

/-!
Re-export of AxiomMath's `Certificates.Kernel.Ly.Bridge`.

This file used to hold a copy of that module without two of its imports, under the same
names, to keep import closures small. The Erdős 1162 step corollaries import both the copy
(through the endpoint) and the original (through the Lyons least-index proof), and Lean
rejects the duplicate names, so the file now re-exports the original. Its public imports are
kept so that importers see the same environment as before.
-/
