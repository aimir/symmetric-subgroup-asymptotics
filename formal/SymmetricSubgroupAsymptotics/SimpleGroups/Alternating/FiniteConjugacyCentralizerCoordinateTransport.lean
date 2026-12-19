module

public import SymmetricSubgroupAsymptotics.GroupTheory.FiniteConjugacyCentralizerCard
public import Mathlib.GroupTheory.Index
public import SymmetricSubgroupAsymptotics.GroupTheory.FiniteConjugacyGeneratorInvariant

@[expose] public section

/-!
# Transport selected centralizer coordinates across a group equivalence

The bounded witness is checked in an executable finite-row group and then
identified with the literal permutation subgroup.  This file transports the
actual centralizers and their reversible kernel/range charts.  It does not
replace the original action by an unrelated isomorphic group: the supplied
equivalence is the checked Cayley reflection into that literal subgroup.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A group equivalence restricts to the centralizers of corresponding
literal elements. -/
def centralizerSingletonMulEquiv (e : G ≃* H) (g : G) :
    Subgroup.centralizer ({g} : Set G) ≃*
      Subgroup.centralizer ({e g} : Set H) where
  toFun x := ⟨e (x : G), by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hx := Subgroup.mem_centralizer_singleton_iff.mp x.property
    simpa only [map_mul] using! congrArg e hx⟩
  invFun y := ⟨e.symm (y : H), by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hy := Subgroup.mem_centralizer_singleton_iff.mp y.property
    simpa only [map_mul, e.symm_apply_apply] using! congrArg e.symm hy⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : G))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : H))
  map_mul' x y := Subtype.ext (map_mul e (x : G) (y : G))

/-- Precomposition by an equivalence identifies the two literal kernels. -/
def kerCompMulEquiv (f : G →* K) (e : G ≃* H) :
    (f.comp e.symm.toMonoidHom).ker ≃* f.ker where
  toFun x := ⟨e.symm (x : H), by exact x.property⟩
  invFun y := ⟨e (y : G), by
    change f (e.symm (e (y : G))) = 1
    simpa only [e.symm_apply_apply] using! y.property⟩
  left_inv x := Subtype.ext (e.apply_symm_apply (x : H))
  right_inv y := Subtype.ext (e.symm_apply_apply (y : G))
  map_mul' x y := Subtype.ext (map_mul e.symm (x : H) (y : H))

/-- Precomposition by a surjective equivalence leaves the literal range
subgroup unchanged. -/
theorem range_comp_mulEquiv (f : G →* K) (e : G ≃* H) :
    (f.comp e.symm.toMonoidHom).range = f.range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨e.symm x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨e x, ?_⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      e.symm_apply_apply]

end SymmetricSubgroupAsymptotics

end
