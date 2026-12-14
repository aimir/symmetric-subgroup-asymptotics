module

public import SymmetricSubgroupAsymptotics.GroupTheory.DerivedTwoCosetGeneratorContainment

@[expose] public section

/-! Generic word cancellation and the three-generator instance of the literal
Schreier containment. These avoid elaborating concrete matrix group carriers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SymmetricSubgroupAsymptotics.ThreeGeneratorSchreierContainment

theorem conjugate_square_cancel {G : Type*} [Group G] (y w : G) :
    y * w * y⁻¹ = (y * (w * y ^ 2) * y⁻¹) * (y ^ 2)⁻¹ := by
  group

theorem three_generator_containment {G : Type*} [Group G]
    (H : Subgroup G) (x wo wm y : G)
    (hx : x ∈ H) (hwo : wo ∈ H) (hwm : wm ∈ H)
    (hcx : y * x * y⁻¹ ∈ H) (hcwo : y * wo * y⁻¹ ∈ H)
    (hcwm : y * wm * y⁻¹ ∈ H) (hsquare : y ^ 2 ∈ H) :
    DerivedTwoCosetGeneratorContainment.generatedSubgroup {x, wo, wm} y ≤ H := by
  apply (Subgroup.closure_le _).mpr
  intro z hz
  rcases hz with (hs | ⟨s, hs, rfl⟩) | hs
  · rcases hs with rfl | rfl | rfl
    · exact hx
    · exact hwo
    · exact hwm
  · rcases hs with rfl | rfl | rfl
    · exact hcx
    · exact hcwo
    · exact hcwm
  · have hz : z = y ^ 2 := hs
    subst z
    exact hsquare

end SymmetricSubgroupAsymptotics.ThreeGeneratorSchreierContainment
