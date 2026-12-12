module

/-
Copyright (c) 2025 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE-2.0.txt.
Authors: David Loeffler, Antoine Chambert-Loir
Selected PSL action lemmas ported from mathlib, revision
29c53517cf8e316f02ecadf525b142c15f8eb386.
-/
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Center

@[expose] public section

/-! Compatibility import for the PSL action results formerly backported here.
The pinned Mathlib now supplies these declarations, including the faithful
and primitive action instances, with the same names and statements. -/
