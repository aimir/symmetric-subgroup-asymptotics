# Source of the statement of the classification

The Lean statement of the classification of finite simple groups is copied
from the repository `cfsgStatement` at commit
`25507f8795f2e499b392f3312a576538e1c5ef78` into
`formal/SymmetricSubgroupAsymptotics/External/CFSG/`, with root module
`External/CFSG.lean`. Imports beginning with `CFSG` are prefixed with
`SymmetricSubgroupAsymptotics.External.`, and the filter on modules in the axiom
audit uses the same prefix. The declarations keep their original namespaces
and definitions. The copy does not follow later changes to the source
repository, whose Lean and mathlib versions are the same as this project's.

`CFSG.CFSGClassification` is a proposition, used only as an explicit
hypothesis of theorems; it is neither an axiom nor a proof of the
classification. It states that every finite simple group is isomorphic to one
of the listed models. It says nothing about the orders, simplicity,
generation, automorphisms or subgroup indices of the models; such properties
need their own proofs. The proposition is defined in
`External/CFSG/Classification.lean`, where it can be inspected. Defining the
models does not prove that they are the usual groups, or any further theorem.

The original code is under the Apache License 2.0; the licence and the full
notice of the source are kept in [CFSG/Apache-2.0.txt](CFSG/Apache-2.0.txt) and
[CFSG/NOTICE.md](CFSG/NOTICE.md). The locations and checksums of the data taken
from the ATLAS of Finite Group Representations are in
[CFSG/atlas.json](CFSG/atlas.json). The notice records the separate origin of
those data and of the permutations adapted for $M_{22}$; it does not claim a
licence for external databases.
