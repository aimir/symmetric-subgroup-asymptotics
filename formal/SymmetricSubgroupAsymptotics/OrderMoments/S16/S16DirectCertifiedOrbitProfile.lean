module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierS16TaggedPositiveRoutes
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16CanonicalCarrierProfile
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16DirectCertifiedOrbitProfile

@[expose] public section

/-!
# Direct Type-valued certified orbit profile for the S16 residual sector

This is the carrier-sector copy of `BinaryS16DirectCertifiedOrbitProfile`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16DirectCertifiedOrbitProfile`.

This file constructs the physical orbit profile directly from
`ResidualSector`.  It does not first choose the proposition-valued
`checkedProfile` and does not compare a later certificate to that choice.

The four critical constructors retain their literal orbit charts.  Each
positive constructor retains the corresponding physical orbit witness, the
equality identifying its quotient-orbit point, and a numerically certified
exact-axis slot.  Existence is first proved in `Prop` as `Nonempty`; a single
classical choice then gives the Type-valued profile used by the physical word.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical Pointwise

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16DirectCertifiedOrbitProfile

open SymmetricSubgroupAsymptotics.BinaryS16DirectCertifiedOrbitProfile hiding orbitCertificate_nonempty profile profileColor profile_realizes
export SymmetricSubgroupAsymptotics.BinaryS16DirectCertifiedOrbitProfile (OrbitCertificate widthFour_certified_or_critical)

open SymmetricSubgroupAsymptotics
open BinaryCarrierCertifiedRetention
open BinaryCarrierProfileTransport
open BinaryCarrierS16TaggedPositiveRoutes
open BinaryCarrierS16RouteLocalCertificates
open BinaryDegreeEightPhysicalAnalyticClosure
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
open S16CanonicalCarrierProfile
variable {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))

/-! ## The missing certified width-four branch -/

/-! ## Type-valued orbit certificates -/

/-! ## Direct construction from the residual-sector hypotheses -/

/-- Every literal orbit has a complete Type-valued certificate.  The theorem
returns `Nonempty`, so all eliminations of proposition-valued classification
theorems remain in `Prop`. -/
theorem orbitCertificate_nonempty
    (hH : ResidualSector H) (o : Orbit H) :
    Nonempty (OrbitCertificate H o) := by
  rcases orbit_card_cases H hH.binary hH.noFixedPoints o (hH.orbit_le o) with
    h2 | h4 | h8 | h16
  · obtain ⟨_,e,he⟩ :=
      width2_identitySlot_and_critical H smallRegistryMixtureEquations
        hH.binary o h2
    exact ⟨.c2 e he⟩
  · rcases widthFourRoute_nonempty_or_critical H smallRegistryMixtureEquations
      hH.binary o h4 with hs | hc
    · let W := smallWitness H hH.binary 4 o h4
      change Nonempty (DegreeFourRoute W) at hs
      obtain ⟨R⟩ := hs
      refine ⟨.cyclicFour W ?_ R⟩
      dsimp [W,smallWitness]
      exact Quotient.out_eq' o
    · obtain ⟨i,e,he⟩ := hc
      cases i with
      | c2 => exact ⟨.c2 e he⟩
      | v4 => exact ⟨.v4 e he⟩
      | d8 => exact ⟨.d8 e he⟩
      | e8 => exact ⟨.e8 e he⟩
  · let W := witness8 H hH.binary o h8
    rcases degreeEightRoute_nonempty_or_e8 (hH.carrier8 W) with hs | he8
    · obtain ⟨R⟩ := hs
      refine ⟨.carrier8 W ?_ R⟩
      dsimp [W,witness8]
      exact Quotient.out_eq' o
    · obtain ⟨e,he⟩ := BinaryDegreeEightCarrierSourceBridge.isE8Orbit_of_isE8Action W he8
      have hpoint : Quotient.mk'' W.point = o := by
        dsimp [W,witness8]
        exact Quotient.out_eq' o
      obtain ⟨e',he'⟩ :=
        criticalChart_transport H .e8 hpoint ⟨e,he⟩
      exact ⟨.e8 e' he'⟩
  · let W := witness16 H hH.binary o h16
    obtain ⟨R⟩ := degreeSixteenRoute_nonempty (hH.carrier16 W)
    refine ⟨.carrier16 W ?_ R⟩
    dsimp [W,witness16]
    exact Quotient.out_eq' o

/-- The new deterministic physical profile.  Its certificate and colour are
chosen together, directly from the residual-sector classification. -/
def profile (hH : ResidualSector H) (o : Orbit H) : OrbitCertificate H o :=
  Classical.choice (orbitCertificate_nonempty H hH o)

/-- The colour associated to the new Type-valued profile. -/
def profileColor (hH : ResidualSector H) (o : Orbit H) : OrbitColor :=
  (profile H hH o).color

/-- The chosen certificate realizes its own chosen colour. -/
theorem profile_realizes (hH : ResidualSector H) (o : Orbit H) :
    Realizes H o (profileColor H hH o) :=
  (profile H hH o).toRealizes

end SymmetricSubgroupAsymptotics.OrderMoments.S16DirectCertifiedOrbitProfile

end
