module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2TransitiveActionClasses
public import SymmetricSubgroupAsymptotics.Capacity.FusionOrbitProfileChart
public import SymmetricSubgroupAsymptotics.Nonbinary.OrdinaryRemainderNaturality
public import SymmetricSubgroupAsymptotics.Markers.RepeatedMarkerOwnerBound

@[expose] public section

/-!
# Finite physical menu for the complete outside-orbit frontier

The menu has one label for every exact degree at least three and every
permutation-conjugacy class of non-2 transitive actions in that degree.  A
single selected bad orbit covers each original outside subgroup, while the
family attached to its label retains the whole subgroup and complement.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace RepeatedMarkerOwnerBound

abbrev OutsideFitsFamilyAt (n : ℕ) :=
  {H : OrdinaryRemainderSubgroups n //
    ¬ RepeatedMarkerOrbitProfiles.Fits H.1}

theorem outsideFitsAt_hasOrbit {n : ℕ}
    (H : OutsideFitsFamilyAt n) : Nonempty (OutsideOrbit H.1.1) := by
  have hbad := H.2
  change ¬ ∀ o : OrbitProfileFromOrbits.Orbit H.1.1,
    IsPGroup 2 (OrbitProfileFromOrbits.orbitImage H.1.1 o) ∨
      ∃ e : Fin 3 ≃ o.orbit,
        relabelSubgroup e oddMarkerActionSubgroup =
          OrbitProfileFromOrbits.orbitImage H.1.1 o at hbad
  push Not at hbad
  obtain ⟨o, hp, hs⟩ := hbad
  exact ⟨⟨o, hp, not_exists.mpr hs⟩⟩

abbrev Non2OutsideDegree (n : ℕ) :=
  {d : Fin (n+1) // 3 ≤ d.1}

abbrev Non2OutsideActionLabel (n : ℕ) :=
  Σ d : Non2OutsideDegree n,
    Non2TransitiveActionClass (Fin d.1.1)

def non2OutsideWidth {n : ℕ} (i : Non2OutsideActionLabel n) : ℕ :=
  i.1.1.1

def non2OutsideAction {n : ℕ} (i : Non2OutsideActionLabel n) :
    Subgroup (Equiv.Perm (Fin (non2OutsideWidth i))) :=
  i.2.representative

theorem non2OutsideWidth_three_le {n : ℕ}
    (i : Non2OutsideActionLabel n) : 3 ≤ non2OutsideWidth i :=
  i.1.2

theorem non2OutsideWidth_le {n : ℕ}
    (i : Non2OutsideActionLabel n) : non2OutsideWidth i ≤ n := by
  unfold non2OutsideWidth
  exact Nat.le_of_lt_succ i.1.1.2

/-- The outside remainder as a literal set of original permutation
subgroups, rather than as an iterated subtype. -/
def OutsideFitsSubgroupSetAt (n : ℕ) :
    Set (Subgroup (Equiv.Perm (Fin n))) :=
  {H | ¬ IsCriticalSubgroup n H ∧
    ¬ RepeatedMarkerOrbitProfiles.Fits H}

abbrev OutsideFitsSubgroupSet (N epsilon : ℕ) :=
  OutsideFitsSubgroupSetAt (2*N+epsilon)

def outsideFitsSubgroupSetAtEquiv (n : ℕ) :
    OutsideFitsFamilyAt n ≃ OutsideFitsSubgroupSetAt n where
  toFun H := ⟨H.1.1, H.1.2, H.2⟩
  invFun H := ⟨⟨H.1, H.2.1⟩, H.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def outsideFitsSubgroupSetEquiv (N epsilon : ℕ) :
    OutsideFitsFamily N epsilon ≃ OutsideFitsSubgroupSet N epsilon where
  toFun H := ⟨H.1.1, H.1.2, H.2⟩
  invFun H := ⟨⟨H.1, H.2.1⟩, H.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem outsideFitsSubgroupSet_card (N epsilon : ℕ) :
    Nat.card (OutsideFitsSubgroupSet N epsilon) =
      Nat.card (OutsideFitsFamily N epsilon) := by
  rw [Nat.card_congr (outsideFitsSubgroupSetEquiv N epsilon).symm]

/-- The one selected bad orbit in arbitrary ambient degree.  Keeping this
choice named prevents a subgroup with several bad orbits from entering more
than one width sector. -/
def selectedOutsideOrbitAt {n : ℕ}
    (H : OutsideFitsFamilyAt n) : OutsideOrbit H.1.1 :=
  Classical.choice (outsideFitsAt_hasOrbit H)

def selectedOutsideWidthAt {n : ℕ}
    (H : OutsideFitsFamilyAt n) : ℕ :=
  Nat.card (selectedOutsideOrbitAt H).1.orbit

abbrev selectedOutsideOrbit (N epsilon : ℕ)
    (H : OutsideFitsFamily N epsilon) : OutsideOrbit H.1.1 :=
  selectedOutsideOrbitAt H

def selectedOutsideWidth (N epsilon : ℕ)
    (H : OutsideFitsFamily N epsilon) : ℕ :=
  selectedOutsideWidthAt H

theorem selectedOutsideWidthAt_gt_two {n : ℕ}
    (H : OutsideFitsFamilyAt n) :
    2 < selectedOutsideWidthAt H :=
  outsideOrbit_card_gt_two H.1.1 (selectedOutsideOrbitAt H)

theorem selectedOutsideWidth_gt_two (N epsilon : ℕ)
    (H : OutsideFitsFamily N epsilon) :
    2 < selectedOutsideWidth N epsilon H :=
  selectedOutsideWidthAt_gt_two H

end RepeatedMarkerOwnerBound
end SymmetricSubgroupAsymptotics

end
