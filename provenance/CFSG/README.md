# The classification of finite simple groups

AxiomMath/CFSG proves the classification in Lean. Its theorem
`CFSGComparator.classification` proves TauCeti's statement
`TauCeti.ClassificationStatement`: every finite simple group is isomorphic to a
group in TauCeti's catalogue. AxiomMath/CFSG and TauCeti are Lake dependencies
of the [Lean proof](../../formal/README.md), pinned in
`formal/lake-manifest.json` and used unmodified.
`Erdos1162Unconditional.lean` applies AxiomMath's theorem, and the proof also
imports models, certificates and theorems about particular groups from it.

## The models

The proof uses its own list of models: the concrete models in
`formal/SymmetricSubgroupAsymptotics/External/CFSG/`, AxiomMath's models of
J2, Ru and Th and a model of the Monster built from AxiomMath's Y443
definitions, and TauCeti's groups G2(q) and F4(q).
`AxiomCFSGConditional.classification`, in
`Assembly/AxiomCFSGConditional.lean`, derives from TauCeti's statement that
every nonabelian finite simple group is isomorphic to a model in this list.

The list asserts no order, simplicity, generation, automorphism or
subgroup-index property of its models, and the proof proves each property it
uses.

## The copied models

The models in `External/CFSG/` are copied from `cfsgStatement` commit
`25507f8795f2e499b392f3312a576538e1c5ef78`, with its classification statement
`CFSG.CFSGClassification`, which the proof does not assume. Imports beginning
with `CFSG` are prefixed by `SymmetricSubgroupAsymptotics.External.`, and each
file is a Lean 4.35.0 module. The upstream root module and its audit are not
used. Mathematical declarations retain their upstream namespace and
definitions. The [source map](source-map.json) pins every copied file and its
upstream original.

The Mathieu group certificates in `External/CFSG/Certificates/` and the M22
permutations in `External/CFSG/Models/Mathieu22.lean` come from Kenta's
[finite-simple-groups-lean](https://github.com/KitaKen1/finite-simple-groups-lean)
at `7f09e33a9ceef6b59ce03e34cd4f0558c763e325`. The files
`m11-certificates.json`, `m11-conjugacy-certificates.json`,
`m12-certificates.json`, `m22-certificates.json`, `m23-certificates.json` and
`m24-certificates.json` record every copied file, its upstream and local
sha256, and the changes.

## Matrix data

The literal relators and matrices of the copied models are transcribed from the
ATLAS of Finite Group Representations. [atlas.json](atlas.json) gives the exact
data files and their hashes.

Two files of the proof copy matrices from AxiomMath/CFSG at
`69cb972f587a3ecc035e092253167ff2e303c962`.
`SimpleGroups/Sporadic/Conway/CFSGCoTwoNativeTwentyTwoBaseCaches.lean` holds
the two 22-dimensional binary Co2 matrices of
`CFSG/Blueprint/Data/Co2G1-f2r22B0.m1` and `.m2`.
`SimpleGroups/Sporadic/Janko/CFSGJankoTwoSelectedBaseCaches.lean` holds the two
14-dimensional J2 matrices over F5 of
`Certificates/Data/CFSGNative/SectionRank/J2Local.lean`. Lean checks every
property of these matrices that the proof uses.

## Licenses

The copied models and certificates are Apache-2.0. The upstream license and
notice are preserved in [Apache-2.0.txt](Apache-2.0.txt) and
[NOTICE.md](NOTICE.md). The upstream notice records the separate provenance of
the ATLAS data and of the M22 permutations, and it asserts no license over
external databases.

Code copied into the proof from AxiomMath/CFSG and other projects is listed in
[`External/NOTICE`](../../formal/SymmetricSubgroupAsymptotics/External/NOTICE).
