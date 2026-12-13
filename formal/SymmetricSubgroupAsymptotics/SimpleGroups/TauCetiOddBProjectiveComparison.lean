import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiOddBElementaryComparison
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBElementaryCenter

/-! Full-centre compatibility for the actual odd-B natural comparison.
The upstream scalar quotient is compared to our FULL centre using the
literal basis conjugation, not by an order or simplicity argument. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiOddBProjectiveComparison
open CFSGOrthogonalBSerreMatrices TauCetiOddBElementaryCoordinates
open TauCetiOddBElementaryComparison
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.Assembly.LowTwoRank
variable (K : Type) [Field K] (r : ℕ) (h2 : (2 : K) ≠ 0)

theorem transport_scalar_iff (g : (Mat K r)ˣ) :
    transport K r h2 g ∈ scalars K (NewIndex r → K) ↔
      ∃ c : K, (g : Mat K r) = c • 1 := by
  constructor
  · intro hg
    obtain ⟨c, hc⟩ := mem_scalars.mp hg
    have hv (v : Index r → K) : Matrix.mulVec (g : Mat K r) v = c • v := by
      apply (basis K r h2).injective
      have hh := hc (basis K r h2 v)
      change basis K r h2 (Matrix.mulVec (g : Mat K r) ((basis K r h2).symm (basis K r h2 v))) =
        c • basis K r h2 v at hh
      rw [LinearEquiv.symm_apply_apply] at hh
      exact hh.trans ((basis K r h2).map_smul c v).symm
    refine ⟨c, Matrix.ext_of_mulVec_single fun j => ?_⟩
    rw [hv, Matrix.smul_mulVec, Matrix.one_mulVec]
  · rintro ⟨c, hc⟩
    apply mem_scalars.mpr
    refine ⟨c, fun v => ?_⟩
    change basis K r h2 (Matrix.mulVec (g : Mat K r) ((basis K r h2).symm v)) = c • v
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul,
      LinearEquiv.apply_symm_apply]

theorem elementaryEquiv_coe (hr : 2 ≤ r) (g : elementaryRootGroup K r) :
    (elementaryEquiv K r h2 hr g : (NewIndex r → K) ≃ₗ[K] (NewIndex r → K)) =
      transport K r h2 g.val := rfl

theorem center_map (hr : 2 ≤ r + 1) :
    (Subgroup.center (elementaryRootGroup K (r + 1))).map
        (elementaryEquiv K (r + 1) h2 hr).toMonoidHom =
      (scalars K (NewIndex (r + 1) → K)).subgroupOf
        (elementaryGroup (quadOdd (r + 1) K)) := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    change (elementaryEquiv K (r + 1) h2 hr a :
      (NewIndex (r + 1) → K) ≃ₗ[K] (NewIndex (r + 1) → K)) ∈
        (scalars K (NewIndex (r+1) → K) :
          Subgroup ((NewIndex (r+1) → K) ≃ₗ[K] (NewIndex (r+1) → K)))
    rw [elementaryEquiv_coe, transport_scalar_iff]
    exact (elementaryRootGroup_center_iff_scalar K r h2 a).mp ha
  · intro hg
    let a := (elementaryEquiv K (r + 1) h2 hr).symm g
    have he : elementaryEquiv K (r + 1) h2 hr a = g :=
      (elementaryEquiv K (r + 1) h2 hr).apply_symm_apply g
    refine ⟨a, ?_, he⟩
    apply (elementaryRootGroup_center_iff_scalar K r h2 a).mpr
    apply (transport_scalar_iff K (r + 1) h2 a.val).mp
    rw [← elementaryEquiv_coe K (r + 1) h2 hr a, he]
    exact hg

def naturalProjectiveEquiv (hr : 2 ≤ r + 1) :
    elementaryProjective K (r + 1) ≃* ProjElementary (quadOdd (r + 1) K) :=
  QuotientGroup.congr _ _ (elementaryEquiv K (r + 1) h2 hr) (center_map K r h2 hr)

def statedProjEquivNatural (hr : 3 ≤ r + 1) :
    StatedProj (StatedOmega (StatedQuadOdd (r + 1) K)) ≃*
      elementaryProjective K (r + 1) :=
  (statedProjEquiv (coe_quadOdd (r + 1) K)
    (commutator_orthogonalGroup_quadOdd h2 hr)).trans
      (naturalProjectiveEquiv K r h2 (by omega)).symm

end SymmetricSubgroupAsymptotics.TauCetiOddBProjectiveComparison
