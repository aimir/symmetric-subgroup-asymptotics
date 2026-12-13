import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.TauCetiSymplecticFixedCandidate
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticFullGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticElementaryProjectiveCenter
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCenterQuotientEquiv

/-! Direct actual-C to the independent natural elementary symplectic quotient.
The only old imports used are the natural-matrix construction/full-group
proof and the generic centre-quotient transport. No old Serre C group,
old-C simplicity, or Serre recognition equivalence occurs. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiSymplecticElementaryBridge
open TauCeti CFSGSymplecticSerreMatrices

/-- All maps here preserve the actual symplectic matrix, except the explicit
Fin(m+m) to Fin m ⊕ Fin m reindexing. -/
def classicalEquivElementary (m : ℕ) (K : Type) [Field K] :
    GLSymplecticFin m K ≃* elementaryRootGroup K m :=
  ((GLSymplecticFin.mulEquivGLSymplectic m K).trans
    (GLSymplectic.mulEquivSymplecticGroup (Fin m) K)).trans
      (CFSGSymplecticStabilizerCoordinates.elementarySymplecticEquiv K m).symm

def projectiveClassicalEquivElementary (m : ℕ) (K : Type) [Field K] :
    (GLSymplecticFin m K ⧸ Subgroup.center (GLSymplecticFin m K)) ≃*
      elementaryProjective K m :=
  CFSGCenterQuotientEquiv.equiv (classicalEquivElementary m K)

/-- Actual Frobenius fixed-point candidate to the target of the existing
independent elementary-symplectic quantitative theorems. -/
def fixedCandidateEquivElementary (n p e : ℕ) (L : Type) [Field L] [IsAlgClosed L]
    [Fact p.Prime] [CharP L p] (he : 0<e) (hn : 3 ≤ n+1) (hp : p≠2) :
    FixedPointCandidate (SpStd.frobenius n p e L) ≃*
      elementaryProjective (GaloisField p e) (n+1) :=
  (TauCetiSymplecticFixedCandidate.fixedCandidateToClassical n p e L he hn hp).trans
    (projectiveClassicalEquivElementary (n+1) (GaloisField p e))

end SymmetricSubgroupAsymptotics.TauCetiSymplecticElementaryBridge
