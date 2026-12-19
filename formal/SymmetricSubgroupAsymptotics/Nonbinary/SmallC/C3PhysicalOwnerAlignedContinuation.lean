module

public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PhysicalOwnerFiniteContinuation
public import SymmetricSubgroupAsymptotics.GroupTheory.RelativeAmbientTransport

@[expose] public section

/-!
# High-C3 continuation with the selected normal pair retained

The first-owner cover previously indexed a cell only by its width, global
owner branch, and abstract action class.  That was enough for set-theoretic
coverage, but it forgot that this particular action class was the orbit which
carried the strict high normal pair.  Branch-specific numerical estimates
could therefore not be applied safely to the enlarged canonical cell.

This file repairs that interface.  The refined finite index carries an actual
normal subgroup of the retained action, its strict high inequality, and the
intrinsic earlier-owner disjunction on that same action.  The physical cover
is rebuilt with the action chart still visible, and the forward continuation
is then assembled over only these certified cells.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

/-- The selected retained action still carries the literal high normal pair
and the intrinsic earlier owner which caused this c=1 state to be removed. -/
def C3HighAlignedAction {w : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w))) : Prop :=
  ∃ (N : Subgroup U) (hN : N.Normal),
    letI := hN
    3 * w < 20 * Module.finrank (ZMod 3) (primeRelativeCharacters 3 N) ∧
      TernaryHighEarlierOwner U (Fin w)

/-- The first-owner branch label is also certified on the selected action.
For the degree-six and degree-twelve branches this retains the exact width;
for the other two branches it retains the p-group or natural-A4 structure. -/
def C3HighAlignedOwnerAction {w : ℕ} (k : C3PhysicalOwnerKind)
    (U : Subgroup (Equiv.Perm (Fin w))) : Prop :=
  C3HighAlignedAction U ∧ k.property U (Fin w)

theorem C3PhysicalOwnerKind.property_relabel
    (k : C3PhysicalOwnerKind) {Ω Ξ : Type}
    (e : Ω ≃ Ξ) (A : Subgroup (Equiv.Perm Ω))
    (h : k.property A Ω) : k.property (relabelSubgroup e A) Ξ := by
  cases k with
  | ternaryPGroup =>
      exact h.of_equiv (e.permCongrHom.subgroupMap A)
  | naturalA4 =>
      exact TernaryHighEarlierOwner.naturalA4_relabel e A h
  | degreeSix =>
      change Nat.card Ξ = 6
      calc
        Nat.card Ξ = Nat.card Ω := (Nat.card_congr e).symm
        _ = 6 := h
  | degreeTwelve =>
      change Nat.card Ξ = 12
      calc
        Nat.card Ξ = Nat.card Ω := (Nat.card_congr e).symm
        _ = 12 := h

namespace C3HighNestedCarrier

/-- Transport the selected normal pair and its full-ambient invariant
characters through the exact action chart used by the fusion deletion. -/
theorem Data.alignedAction_of_chart
    {b w : ℕ}
    (H : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)))
    (C : Data H)
    (hw : Nat.card C.orbit.orbit = w)
    (hEarlier : TernaryHighEarlierOwner
      (OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) C.orbit)
      C.orbit.orbit)
    (U : Subgroup (Equiv.Perm (Fin w)))
    (e : Fin w ≃ C.orbit.orbit)
    (himage : relabelSubgroup e U =
      OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) C.orbit) :
    C3HighAlignedAction U := by
  let A := OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) C.orbit
  let g : U ≃* A :=
    (e.permCongrHom.subgroupMap U).trans (MulEquiv.subgroupCongr himage)
  let N : Subgroup U := C.normal.map g.symm.toMonoidHom
  have hN : N.Normal :=
    Subgroup.Normal.map C.normal_normal g.symm.toMonoidHom g.symm.surjective
  have hrel : relabelSubgroup e.symm A = U := by
    dsimp only [A]
    rw [← himage]
    exact relabelSubgroup_symm e U
  have hOwner : TernaryHighEarlierOwner U (Fin w) := by
    have h := TernaryHighEarlierOwner.relabel e.symm A hEarlier
    rwa [hrel] at h
  refine ⟨N, hN, ?_, hOwner⟩
  letI : C.normal.Normal := C.normal_normal
  letI : N.Normal := hN
  have hdim :=
    (relativeCharacterAmbientCongr 3 g.symm C.normal N rfl).finrank_eq
  simpa only [hw, hdim] using C.high

/-- The same chart transports the precise first-owner branch property as
well as the normal pair and the full earlier-owner witness. -/
theorem Data.alignedOwnerAction_of_chart
    {b w : ℕ}
    (H : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)))
    (C : Data H)
    (hw : Nat.card C.orbit.orbit = w)
    (hEarlier : TernaryHighEarlierOwner
      (OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) C.orbit)
      C.orbit.orbit)
    (k : C3PhysicalOwnerKind)
    (hk : k.property
      (OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) C.orbit)
      C.orbit.orbit)
    (U : Subgroup (Equiv.Perm (Fin w)))
    (e : Fin w ≃ C.orbit.orbit)
    (himage : relabelSubgroup e U =
      OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) C.orbit) :
    C3HighAlignedOwnerAction k U := by
  refine ⟨C.alignedAction_of_chart H hw hEarlier U e himage, ?_⟩
  have h := C3PhysicalOwnerKind.property_relabel k e.symm
    (OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) C.orbit) hk
  have hrel : relabelSubgroup e.symm
      (OrbitProfileFromOrbits.orbitImage (C3ComplementSource b H) C.orbit) = U := by
    rw [← himage]
    exact relabelSubgroup_symm e U
  rwa [hrel] at h

end C3HighNestedCarrier

/-- The finite first-owner index, now certified on the exact retained action
rather than only on the complete reconstructed subgroup. -/
abbrev C3HighAlignedFirstOwnerIndex :=
  {j : C3HighFirstOwnerIndex //
    C3HighAlignedOwnerAction (c3PhysicalOwnerKindEquiv j.2.1)
      (c3HighFirstOwnerAction j)}

def c3HighAlignedFirstOwnerWidth (j : C3HighAlignedFirstOwnerIndex) : ℕ :=
  c3HighFirstOwnerWidth j.1

def c3HighAlignedFirstOwnerAction (j : C3HighAlignedFirstOwnerIndex) :
    Subgroup (Equiv.Perm (Fin (c3HighAlignedFirstOwnerWidth j))) :=
  c3HighFirstOwnerAction j.1

def c3HighAlignedFirstOwnerPredicate
    (j : C3HighAlignedFirstOwnerIndex) (b : ℕ) :
    Subgroup (c3HighAlignedFirstOwnerAction j × Equiv.Perm (Fin b)) → Prop :=
  c3HighFirstOwnerPredicate j.1 b

theorem c3HighAlignedFirstOwnerWidth_pos (j : C3HighAlignedFirstOwnerIndex) :
    0 < c3HighAlignedFirstOwnerWidth j :=
  c3HighFirstOwnerWidth_pos j.1

theorem c3HighAlignedFirstOwnerWidth_le_of_twentySeven_le
    (n : ℕ) (hn : 27 ≤ n) (j : C3HighAlignedFirstOwnerIndex) :
    c3HighAlignedFirstOwnerWidth j ≤ n :=
  c3HighFirstOwnerWidth_le_of_twentySeven_le n hn j.1

theorem c3HighAlignedFirstOwnerPredicate_natural
    (j : C3HighAlignedFirstOwnerIndex) (b : ℕ) :
    FusionOrbitNatural (c3HighAlignedFirstOwnerAction j)
      (c3HighAlignedFirstOwnerPredicate j b) :=
  c3HighFirstOwnerPredicate_natural j.1 b

end SymmetricSubgroupAsymptotics

end
