module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-! Algebraic dependencies for the actual prime-field character quotient.
This boundary deliberately contains no subgroup-counting definitions or
asymptotic statements. Both character constructions retain their existing
definitions and use the same finite-dimensional duality theorems. -/
