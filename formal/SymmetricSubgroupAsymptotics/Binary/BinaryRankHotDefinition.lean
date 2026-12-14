module

public import SymmetricSubgroupAsymptotics.Binary.BinaryAbelianization
public import Mathlib.Data.Real.Basic

@[expose] public section

/-! # The binary-rank hot predicate -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics

/-- The hot set of the binary rank at threshold `a`: `d₂(J) > a b`. -/
def BinaryRankHot (a : ℝ) {b : ℕ} (J : Subgroup (Equiv.Perm (Fin b))) : Prop :=
  a * b < binaryCharacterRank J

end SymmetricSubgroupAsymptotics

end
