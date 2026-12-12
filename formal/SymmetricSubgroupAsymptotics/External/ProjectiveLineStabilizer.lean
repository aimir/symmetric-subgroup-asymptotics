/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie
-/

module

public import Mathlib.LinearAlgebra.Projectivization.PSL.Stabilizer
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! Compatibility import for the line-stabilizer declarations formerly
backported here. The pinned Mathlib supplies the same public definitions and
statements. Re-exporting them prevents duplicate declaration ownership when
combining the project and native CFSG dependency graphs. -/
