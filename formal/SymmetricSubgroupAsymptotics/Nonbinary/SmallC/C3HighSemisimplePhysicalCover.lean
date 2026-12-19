import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryHighSemisimpleOwnerWithoutCatalogue
import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PhysicalStructuralOwner
import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3HighNestedCarrier
import SymmetricSubgroupAsymptotics.Nonbinary.LocalSemisimpleRoundingTransport

/-! A separate high-C3 sector keeps the actual degree10/12 nonaffine orbit.
The outer regular C3 stays in the untouched complement. The cover uses the
finite set of literal actions, each carrying a proved actual-kernel rounding
datum; no finite classification or canonical action recognition is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics

/-- The actual high semisimple orbit on a complete original physical group. -/
def C3PhysicalHighSemisimpleOwner (n : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ (b : ℕ) (e : TernaryCyclic⊕Fin b≃Fin n)
    (H : Subgroup (ternaryRegularAction×Equiv.Perm (Fin b))),
    relabelSubgroup e (H.map (fusionOrbitAction ternaryRegularAction))=G ∧
    H.map (MonoidHom.fst ternaryRegularAction (Equiv.Perm (Fin b)))=⊤ ∧
    ∃ o : OrbitProfileFromOrbits.Orbit (C3ComplementSource b H),
    ∃ (N : Subgroup (OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) o))
      (hN : N.Normal),
      letI := hN
      3*Nat.card o.orbit<20*Module.finrank (ZMod 3) (primeRelativeCharacters 3 N) ∧
      TernaryHighPrimitiveSemisimpleOwner
        (OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) o) o.orbit

def c3SemisimpleHighWidth (d : Fin 2) : ℕ := if d=0 then 10 else 12

/-- Fixed finite literal actions with their actual semisimple compression.
No census or model locator is a premise of this finite index. -/
abbrev C3HighSemisimpleIndex :=
  Σ d : Fin 2,{U : Subgroup (Equiv.Perm (Fin (c3SemisimpleHighWidth d))) //
    Nonempty (LocalSemisimpleRoundingCompressionData U (c3SemisimpleHighWidth d))}

instance c3HighSemisimpleIndexFinite : Finite C3HighSemisimpleIndex := by
  infer_instance

def c3HighSemisimpleAction (j : C3HighSemisimpleIndex) := j.2.1

def c3HighSemisimpleCompression (j : C3HighSemisimpleIndex) :
    LocalSemisimpleRoundingCompressionData (c3HighSemisimpleAction j)
      (c3SemisimpleHighWidth j.1) := Classical.choice j.2.2

end SymmetricSubgroupAsymptotics
