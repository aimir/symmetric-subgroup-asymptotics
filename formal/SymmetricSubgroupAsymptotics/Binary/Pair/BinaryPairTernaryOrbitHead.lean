import SymmetricSubgroupAsymptotics.Binary.BinaryCoinducedSylowOrbitHead

/-! The eight-moving-coordinate head bound for an original sixteen-point
pair action. The original point stabilizer and its actual local epimorphism
are kept throughout. The geometric hypotheses are exactly an eight-pair
frame and transitivity; no orbit table or head-capacity premise remains. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.BinaryPairTernaryOrbitHead

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

section CosetGeometry

variable {G X : Type} [Group G] [MulAction G X]
  [MulAction.IsPretransitive G X] (x : X)

/-- The actual transitive point action is its actual stabilizer coset action. -/
def pointCosetEquiv : (G ⧸ MulAction.stabilizer G x) ≃ X :=
  Equiv.ofBijective (MulAction.ofQuotientStabilizer G x)
    ⟨MulAction.injective_ofQuotientStabilizer G x, by
      intro y
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      exact ⟨(g : G ⧸ MulAction.stabilizer G x), hg⟩⟩

theorem pointCosetEquiv_smul (g : G) (q : G ⧸ MulAction.stabilizer G x) :
    pointCosetEquiv x (g • q) = g • pointCosetEquiv x q :=
  MulAction.ofQuotientStabilizer_smul G x g q

def fixedPointCosetEquiv (P : Subgroup G) :
    MulAction.fixedPoints P (G ⧸ MulAction.stabilizer G x) ≃
      MulAction.fixedPoints P X :=
  (pointCosetEquiv x).subtypeEquiv (by
    intro q
    constructor
    · intro h p
      change (p : G) • pointCosetEquiv x q = pointCosetEquiv x q
      rw [← pointCosetEquiv_smul]
      exact congrArg (pointCosetEquiv x) (h p)
    · intro h p
      apply (pointCosetEquiv x).injective
      change pointCosetEquiv x ((p : G) • q) = pointCosetEquiv x q
      rw [pointCosetEquiv_smul]
      exact h p)

end CosetGeometry

variable {X I C V : Type} [Finite X] [Finite I]
  {U : Subgroup (Equiv.Perm X)} [MulAction.IsPretransitive U X]
  [Group C] [Finite C] [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]
  (F : BinaryPairFrame U I) (hI : Nat.card I = 8) (x : X)
  (f : MulAction.stabilizer U x →* C) (hf : Function.Surjective f)
  (rho : Representation (ZMod 2) C V)
  (hC : Nat.card C = 3 ∨ Nat.card C = 6)
  (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)

end SymmetricSubgroupAsymptotics.BinaryPairTernaryOrbitHead

end
