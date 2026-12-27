module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierCertifiedPositivity
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16JointAxisRouting
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16JointCertifiedWord

@[expose] public section

/-!
# The complete certified canonical word for the S16 residual sector

This is the carrier-sector copy of `BinaryS16JointCertifiedWord`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16JointCertifiedWord`.

The direct joint profile, its seven-branch axis router, and its exact numerical
sums assemble into one canonical certified word.  Positive direct old support
then supplies the producer's required noncritical cell without extra marking.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16JointCertifiedWord

open SymmetricSubgroupAsymptotics.BinaryS16JointCertifiedWord hiding certifiedWord certifiedWord_hasPositiveOccurrence routedWord

open SymmetricSubgroupAsymptotics
open BinaryCarrierCanonicalCertifiedWord
open BinaryCarrierCertifiedPositivity
open BinaryCarrierDependentVariableWordProducer
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
open S16CanonicalCarrierProfile
variable {N : ℕ}
variable (H : Subgroup (Equiv.Perm (Fin (2 * N))))
variable (hH : ResidualSector H)

/-- The complete deterministic canonical word, with exact half-degree `N` and
exact direct old support. -/
def certifiedWord : CanonicalCertifiedWord
    (S16JointOrbitData.Points H hH)
    (S16JointOrbitData.action H hH) H
    (S16JointOrbitData.data H hH) N
    (S16JointOrbitData.oldSupport H hH) where
  parameter := fun q ↦ S16JointOrbitData.parameter H hH q.1
  oldSupport := fun q ↦ S16JointOrbitData.oldSupportAt H hH q.1
  certified := S16JointAxisRouting.axisRouting H hH
  parameter_sum := S16JointOrbitData.occurrence_parameter_sum H hH
  oldSupport_sum := S16JointOrbitData.occurrence_oldSupport_sum H hH

/-- Positive direct old support gives a positive canonical occurrence. -/
theorem certifiedWord_hasPositiveOccurrence
    (hpositive : 0 < S16JointOrbitData.oldSupport H hH) :
    (certifiedWord H hH).HasPositiveOccurrence :=
  canonicalCertifiedWord_hasPositiveOccurrence_of_Cold_pos
    (certifiedWord H hH) hpositive

/-- The direct positive branch is ready for the retained-bin producer, with
the original subgroup's complete correlated source preserved. -/
def routedWord
    (hpositive : 0 < S16JointOrbitData.oldSupport H hH) :
    RoutedWord N (S16JointOrbitData.oldSupport H hH) :=
  (certifiedWord H hH).routedWord
    (certifiedWord_hasPositiveOccurrence H hH hpositive)

end SymmetricSubgroupAsymptotics.OrderMoments.S16JointCertifiedWord

end
