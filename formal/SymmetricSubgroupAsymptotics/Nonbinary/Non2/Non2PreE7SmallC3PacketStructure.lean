module

public import SymmetricSubgroupAsymptotics.Nonbinary.RepeatedC3TailPhysical
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7PhysicalFrontier
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PhysicalOwnerFusionCover

@[expose] public section

/-!
# The complete degree-three pre-E7 packet

If every pre-E7 alphabet violation has degree three, each such violation is
the literal regular `C3` action.  Extract all of those orbits simultaneously.
Any strict `3/20` relative-head violation in the remaining tail is forced by
the ternary degree menu to have degree `3,4,6,9,12`, or `27`.  Degree three
would again be a regular `C3` orbit, contrary to the definition of the tail;
all larger alternatives are literal pre-E7 violation orbits, contrary to the
packet hypothesis.  Thus the retained tail has the uniform `3/20` capacity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu

open RepeatedC3TailExtraction RepeatedC3TailPhysical

/-- The global small packet: every literal orbit failing the post-E7
alphabet has degree three. -/
def AllPreE7ViolationOrbitsDegreeThree {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ o : OrbitProfileFromOrbits.Orbit G,
    IsPreE7ViolationOrbit G o → Nat.card o.orbit = 3

private theorem tailOrbit_card_eq_ambient
    {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (q : OrbitProfileFromOrbits.Orbit (tailImage G)) :
    Nat.card q.orbit = Nat.card (ambientOrbit G q).1.orbit :=
  Nat.card_congr (orbitEquiv G q)

private theorem tailOrbit_not_twoGroup_of_high
    {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (q : OrbitProfileFromOrbits.Orbit (tailImage G))
    (N : Subgroup (OrbitProfileFromOrbits.orbitImage (tailImage G) q))
    [N.Normal]
    (hhigh : 3 * Nat.card q.orbit <
      20 * Module.finrank (ZMod 3) (primeRelativeCharacters 3 N)) :
    ¬ IsPGroup 2
      (OrbitProfileFromOrbits.orbitImage G (ambientOrbit G q).1) := by
  have htail : ¬ IsPGroup 2
      (OrbitProfileFromOrbits.orbitImage (tailImage G) q) :=
    strict_ternaryRelativeHead_not_isPGroup_two N hhigh
  intro hambient
  let e := orbitEquiv G q
  let A := OrbitProfileFromOrbits.orbitImage (tailImage G) q
  let B := OrbitProfileFromOrbits.orbitImage G (ambientOrbit G q).1
  have himage : relabelSubgroup e A = B := relabel_orbitImage G q
  let g : A ≃* B :=
    (e.permCongrHom.subgroupMap A).trans (MulEquiv.subgroupCongr himage)
  exact htail (hambient.of_equiv g.symm)

private theorem tailHigh_large_isViolation
    {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (q : OrbitProfileFromOrbits.Orbit (tailImage G))
    (N : Subgroup (OrbitProfileFromOrbits.orbitImage (tailImage G) q))
    [N.Normal]
    (hhigh : 3 * Nat.card q.orbit <
      20 * Module.finrank (ZMod 3) (primeRelativeCharacters 3 N))
    (hne : Nat.card q.orbit ≠ 3)
    (hle : Nat.card q.orbit ≤ 27) :
    IsPreE7ViolationOrbit G (ambientOrbit G q).1 := by
  refine ⟨tailOrbit_not_twoGroup_of_high G q N hhigh, ?_, ?_⟩
  · rintro ⟨e, _⟩
    have hcard := Nat.card_congr e
    have heq := tailOrbit_card_eq_ambient G q
    simp only [Nat.card_fin] at hcard
    omega
  · rintro ⟨d, hd, _, _⟩
    have hge := PairCountLabel.pairCount_ge_24 d
    have heq := tailOrbit_card_eq_ambient G q
    unfold PairCountLabel.sourceDegree at hd
    omega

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
