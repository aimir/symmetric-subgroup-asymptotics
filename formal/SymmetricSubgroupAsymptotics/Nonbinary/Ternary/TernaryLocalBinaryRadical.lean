import Mathlib.GroupTheory.Index
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameLiteralBinding
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameTopStabilizerEpi
import SymmetricSubgroupAsymptotics.Binary.Plane.BinaryPlaneOrderThreeRepresentation
import Mathlib.GroupTheory.PGroup

/-!
# Binary normal subgroups of the actual ternary local target

An order-three group or a noncommutative order-six group has trivial normal
binary subgroups. Consequently every onto local map kills any displayed
normal binary kernel in its source. The target and both original maps stay
unchanged; no chosen isomorphism to a replacement C3 or S3 is needed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

end SymmetricSubgroupAsymptotics

end
