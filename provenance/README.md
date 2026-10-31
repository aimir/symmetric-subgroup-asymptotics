# Sources and dependencies

This directory records where the inputs of the proof come from.

* [LITERATURE.md](LITERATURE.md) lists the published results used, with their
  statements, locations in the cited papers, uses in the paper and status in
  the Lean proof.
* [claims.json](claims.json) lists the components of the proof and the
  declared dependencies between them. Its identifiers are finer than those
  of the [proof map](../docs/blueprint/README.md#components); each entry names
  the documents that explain it. A dependency records that one statement is
  used to prove another; it is not a proof.
* [CFSG_SOURCE.md](CFSG_SOURCE.md) and the directory `CFSG/` record the source
  and licences of the statement of the classification of finite simple groups
  used by the Lean project, and of the code taken for the Mathieu groups.
* [CFSG_COMPATIBILITY.md](CFSG_COMPATIBILITY.md) compares the optional work on
  the classification with the formalization AxiomMath/CFSG, and records the
  code and data taken from it and from other projects.

The finite data, their schemas and the checking programs are listed, with
their sizes and checksums, in
[certificates/manifests/finite_witnesses.json](../certificates/manifests/finite_witnesses.json).
The checksums identify the files; whether the data are correct and complete is
established by the checks, the classifications they rely on and the
completeness arguments in the schemas, as described in the
[certificate inventory](../certificates/README.md). All commands work in a
fresh clone with the documented software; nothing else is needed.
