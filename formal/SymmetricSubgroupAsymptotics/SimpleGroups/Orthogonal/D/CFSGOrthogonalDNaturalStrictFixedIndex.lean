import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDNaturalStrictFixedSpecial
import CFSG.LocalAnalysis.ComponentInitial.CLSFourGroupOrthogonalAbelianization
import Mathlib.GroupTheory.Index

/-! The SECOND actual small-index bound for projective twisted-D descent.
It is derived for the independent strict natural matrix group, not assumed. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalStrictFixedIndex
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin CFSG.Assembly.LowTwoRank
open CFSGOrthogonalDNaturalStrictFixedOmega CFSGOrthogonalDNaturalStrictFixedSpecial
variable {m : ℕ} (hn : 4 ≤ m+1) {L : Type} [Field L] (theta : L →+* L)
    (S : Subfield L) [Finite S] (hS : ∀ x, x ∈ S ↔ theta x = x)
    (omega : L) (hne : omega ≠ theta omega) (hcycle : theta (theta omega) = omega)

theorem linear_descent_mem_special (g : strict hn theta) :
    toLinEquiv (MI m) S (descent hn theta S hS omega hne hcycle g) ∈
      TauCeti.QuadraticMap.specialOrthogonalGroup (quadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle)) := by
  apply TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr
  refine ⟨?_, descent_linear_det hn theta S hS omega hne hcycle g⟩
  have hg := descent_mem_isometries hn theta S hS omega hne hcycle g
  rw [closure_isometries_eq_comap (ι := MI m) (K := S) (coe_quadMinus (m+1) S _ _)] at hg
  exact hg

include hS hne hcycle in
theorem strict_commutator_index_le_two (hodd : ringChar S ≠ 2) :
    (commutator (strict hn theta)).index ≤ 2 := by
  letI : Finite ((MI m → S) ≃ₗ[S] (MI m → S)) :=
    Finite.of_injective
      (fun A : (MI m → S) ≃ₗ[S] (MI m → S) => (A : (MI m → S) → (MI m → S)))
      DFunLike.coe_injective
  let f := (toLinEquiv (MI m) S).toMonoidHom.comp (descent hn theta S hS omega hne hcycle)
  have hf : Function.Injective f :=
    (toLinEquiv (MI m) S).injective.comp (descent_injective hn theta S hS omega hne hcycle)
  let O : Subgroup ((MI m → S) ≃ₗ[S] (MI m → S)) := TauCeti.QuadraticMap.orthogonalGroup (quadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle))
  let SO : Subgroup ((MI m → S) ≃ₗ[S] (MI m → S)) := TauCeti.QuadraticMap.specialOrthogonalGroup (quadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle))
  letI : Finite SO := Finite.of_injective
    (fun A : SO => (A : (MI m → S) ≃ₗ[S] (MI m → S))) Subtype.val_injective
  let D := ⁅O,O⁆
  have hmap : (commutator (strict hn theta)).map f = D := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top]
    change ⁅((toLinEquiv (MI m) S).toMonoidHom.comp
      (descent hn theta S hS omega hne hcycle)).range,
      ((toLinEquiv (MI m) S).toMonoidHom.comp
      (descent hn theta S hS omega hne hcycle)).range⁆ = D
    rw [MonoidHom.range_comp, ← Subgroup.map_commutator,
      commutator_descent_range, statedOmega_eq_comap (ι := MI m) (K := S) (coe_quadMinus (m+1) S _ _),
      Subgroup.map_comap_eq_self_of_surjective (toLinEquiv (MI m) S).surjective]
  have hR : f.range ≤ SO := by
    rintro _ ⟨g,rfl⟩
    exact linear_descent_mem_special hn theta S hS omega hne hcycle g
  have hnd := nondegenerate_polarBilin_quadMinus_of_finite (m+1) S
    (coef_irreducible theta S hS hcycle hne)
  have hb := (CFSG.LocalAnalysis.ComponentInitial.odd_orthogonal_abelianization_order_bound
    hodd hnd).2.2.2
  change D.relIndex SO ≤ 2 at hb
  have hi := Subgroup.relIndex_map_map_of_injective (commutator (strict hn theta)) ⊤ hf
  rw [hmap, Subgroup.map_top, Subgroup.relIndex_top_right] at hi
  rw [← hi]
  exact (Subgroup.relIndex_le_of_le_right hR (show D.relIndex SO ≠ 0 from by
    change (D.subgroupOf SO).index ≠ 0
    exact Subgroup.index_ne_zero_of_finite)).trans hb

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalStrictFixedIndex
