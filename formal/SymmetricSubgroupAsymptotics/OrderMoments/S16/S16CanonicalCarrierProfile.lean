module

public import SymmetricSubgroupAsymptotics.Binary.Degree.BinaryDegree16PhysicalAnalyticClosure
public import SymmetricSubgroupAsymptotics.Binary.Degree.BinaryDegreeEightCarrierSourceBridge
public import SymmetricSubgroupAsymptotics.Binary.BinaryMenuSmallCoverage
public import SymmetricSubgroupAsymptotics.Counting.CriticalOrbitCriterion
public import SymmetricSubgroupAsymptotics.GroupTheory.SmallOriginalOrbitCharts
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16CanonicalCarrierProfile

@[expose] public section

/-!
# The canonical retained-background profile below width sixteen

This is the carrier-sector copy of `BinaryS16CanonicalCarrierProfile`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16CanonicalCarrierProfile`.

This is the structural all-orbit split used by the retained-background
sector `S16`.  The source subgroup is fixed-point-free and binary, every
literal orbit has size at most sixteen, and the already counted direct
families in degrees eight and sixteen have been removed.

No arbitrary hypothesis about non-eight-point orbits is used.  Binaryity and
fixed-point-freeness force the exact list of widths `2,4,8,16`.  Width sixteen
is routed by the checked all-witness carrier theorem; width eight is routed by
the checked supported-or-E8 theorem; widths two and four use the complete
small action registry and quotient-identity mixture slots.

The structure `SmallRegistryMixtureEquations` isolates the four finite literal
equalities identifying the checked small registry rows with C2, C4, V4 and
D8.  The concrete value `smallRegistryMixtureEquations` below proves those
equalities from explicit point relabellings and the existing finite Cayley
certificates.  Thus the final dichotomy has no classification premise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16CanonicalCarrierProfile

open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
export SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile (Orbit OrbitColor Realizes SmallOrbitWitness SmallRegistryMixtureEquations c2PointEquiv criticalChart_transport critical_of_realizes_not_positive cyclicFourPointEquiv cyclicFour_relabel_eq_registry d8PointEquiv d8PointToFin d8_relabel_eq_registry finToD8Point finToV4Point orbit_card_cases smallKind4 smallRegistryMixtureEquations smallWitness small_relabel_of_registry v4PointEquiv v4PointToFin v4_relabel_eq_registry width2_identitySlot_and_critical width4_supported_or_critical witness16 witness8)

open SymmetricSubgroupAsymptotics
open BinaryCarrierProfileTransport
open BinaryCarrierMenuSlots
open BinaryDegreeEightPhysicalAnalyticClosure

/-! ## The finite small-registry bridge -/

/-! The concrete point charts for the four small original actions. -/

/-! ## Complete physical models on small actual orbits -/

namespace SmallOrbitWitness

variable {w n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
  (W : SmallOrbitWitness w H)

end SmallOrbitWitness

/-! ## Literal-orbit witnesses and the exact width split -/

variable {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))

/-! ## Quotient-identity routes in widths two and four -/

/-! ## The canonical all-orbit profile -/

/-- The retained-background assumptions: every orbit of size eight or sixteen carries a
carrier owner on its literal axis. -/
structure ResidualSector : Prop where
  binary : IsPGroup 2 H
  noFixedPoints : HasNoFixedPoints H
  orbit_le : ∀ o : Orbit H, Nat.card o.orbit ≤ 16
  carrier8 : ∀ W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness H,
    BinaryDegreeEightPhysicalAnalyticClosure.CarrierOwner W.action W.axis
  carrier16 : ∀ W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness H,
    BinaryDegree16SplitAnalyticClosure.CarrierOwner W.action W.axis

/-- Every literal orbit in the retained background has one of the seven exact
physical realizations. -/
theorem exists_realization (B : SmallRegistryMixtureEquations)
    (hH : ResidualSector H) (o : Orbit H) :
    ∃ c : OrbitColor, Realizes H o c := by
  rcases orbit_card_cases H hH.binary hH.noFixedPoints o (hH.orbit_le o) with
    h2 | h4 | h8 | h16
  · obtain ⟨_,e,he⟩ := width2_identitySlot_and_critical H B hH.binary o h2
    exact ⟨.c2,Realizes.c2 e he⟩
  · rcases width4_supported_or_critical H B hH.binary o h4 with hs | hc
    · let W := smallWitness H hH.binary 4 o h4
      let S := Classical.choice hs
      exact ⟨.cyclicFour,Realizes.cyclicFour W (by
        dsimp [W,smallWitness]
        exact Quotient.out_eq' o) S.1 S.2⟩
    · obtain ⟨i,e,he⟩ := hc
      cases i with
      | c2 => exact ⟨.c2,Realizes.c2 e he⟩
      | v4 => exact ⟨.v4,Realizes.v4 e he⟩
      | d8 => exact ⟨.d8,Realizes.d8 e he⟩
      | e8 => exact ⟨.e8,Realizes.e8 e he⟩
  · let W := witness8 H hH.binary o h8
    rcases BinaryDegreeEightCarrierSourceBridge.supportedAxisSlot_or_isE8Action
        (hH.carrier8 W) with hs | he8
    · let S := Classical.choice hs
      exact ⟨.carrier8,Realizes.carrier8 W (by
        dsimp [W,witness8]
        exact Quotient.out_eq' o) S.1 S.2⟩
    · obtain ⟨e,he⟩ := BinaryDegreeEightCarrierSourceBridge.isE8Orbit_of_isE8Action W he8
      have hpoint : Quotient.mk'' W.point = o := by
        dsimp [W,witness8]
        exact Quotient.out_eq' o
      simpa only [hpoint] using! (show ∃ c : OrbitColor, Realizes H
        (Quotient.mk'' W.point) c from ⟨.e8,Realizes.e8 e he⟩)
  · let W := witness16 H hH.binary o h16
    let S := Classical.choice
      (BinaryDegree16CarrierRouting.CarrierOwner.supportedAxisSlot (hH.carrier16 W))
    exact ⟨.carrier16,Realizes.carrier16 W (by
      dsimp [W,witness16]
      exact Quotient.out_eq' o) S.1 S.2⟩

/-- Canonical finite colour profile on the literal orbit quotient.  Choice is
used only to define a deterministic profile; it is not attached as a mark to
the subgroup being counted. -/
noncomputable def profile (B : SmallRegistryMixtureEquations)
    (hH : ResidualSector H) : Orbit H → OrbitColor :=
  fun o => Classical.choose (exists_realization H B hH o)

theorem profile_realizes (B : SmallRegistryMixtureEquations)
    (hH : ResidualSector H) (o : Orbit H) :
    Realizes H o (profile H B hH o) :=
  Classical.choose_spec (exists_realization H B hH o)

def HasPositiveSupport (B : SmallRegistryMixtureEquations)
    (hH : ResidualSector H) : Prop :=
  ∃ o : Orbit H, (profile H B hH o).IsPositive

/-- The retained background either contains a positive routed occurrence or
every literal orbit is already one of the four critical actions. -/
theorem hasPositiveSupport_or_allCritical
    (B : SmallRegistryMixtureEquations) (hH : ResidualSector H) :
    HasPositiveSupport H B hH ∨ CriticalOrbitCriterion.AllCriticalOrbits H := by
  by_cases hp : ∃ o : Orbit H, (profile H B hH o).IsPositive
  · exact Or.inl hp
  · right
    intro o
    exact critical_of_realizes_not_positive H
      (profile_realizes H B hH o) (fun ho => hp ⟨o,ho⟩)

/-- On the even physical set, the zero-support branch is exactly the already
counted complete critical owner. -/
theorem hasPositiveSupport_or_isEvenCritical {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin (2*N))))
    (B : SmallRegistryMixtureEquations) (hH : ResidualSector H) :
    HasPositiveSupport H B hH ∨ IsEvenCriticalSubgroup N H := by
  rcases hasPositiveSupport_or_allCritical H B hH with hp | hc
  · exact Or.inl hp
  · exact Or.inr ((CriticalOrbitCriterion.isEvenCritical_iff N H).2 hc)

/-- Assumption-free checked profile, using the exported finite small-registry
equations above. -/
abbrev checkedProfile (hH : ResidualSector H) : Orbit H → OrbitColor :=
  profile H smallRegistryMixtureEquations hH

/-- Final structural dichotomy for the actual retained `S16` background. -/
theorem checked_hasPositiveSupport_or_allCritical (hH : ResidualSector H) :
    HasPositiveSupport H smallRegistryMixtureEquations hH ∨
      CriticalOrbitCriterion.AllCriticalOrbits H :=
  hasPositiveSupport_or_allCritical H smallRegistryMixtureEquations hH

/-- Even-degree form consumed by the earlier-owner partition. -/
theorem checked_hasPositiveSupport_or_isEvenCritical {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin (2*N)))) (hH : ResidualSector H) :
    HasPositiveSupport H smallRegistryMixtureEquations hH ∨
      IsEvenCriticalSubgroup N H :=
  hasPositiveSupport_or_isEvenCritical H smallRegistryMixtureEquations hH

end SymmetricSubgroupAsymptotics.OrderMoments.S16CanonicalCarrierProfile

end
