import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Solvable

/-! Full normalizer solubility from the actual centralizer of a cyclic
subgroup. This generic implication does not certify any sporadic row. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CyclicSylowNormalizerSolvable
theorem of_centralizer {G : Type*} [Group G] (Q : Subgroup G) [IsCyclic Q]
    (hC : Group.IsSolvable (Subgroup.centralizer (Q : Set G))) :
    Group.IsSolvable (Subgroup.normalizer (Q : Set G)) := by
  letI : Group.IsSolvable (Subgroup.centralizer (Q : Set G)) := hC
  let e := (inferInstance : IsCyclic Q).mulAutMulEquiv Q
  letI : CommGroup (MulAut Q) := e.toMonoidHom.commGroupOfInjective e.injective
  letI : Group.IsSolvable (MulAut Q) := inferInstance
  let f := Q.normalizerMonoidHom
  letI : Group.IsSolvable f.ker := by
    change Group.IsSolvable Q.normalizerMonoidHom.ker
    rw [Subgroup.normalizerMonoidHom_ker]
    let j := Subgroup.subgroupOfEquivOfLe
      (Subgroup.centralizer_le_normalizer (Q : Set G))
    exact Group.isSolvable_of_isSolvable_injective
      (f := j.toMonoidHom) j.injective
  exact Group.isSolvable_of_ker_le_range f.ker.subtype f
    (by rw [Subgroup.range_subtype])
end SymmetricSubgroupAsymptotics.CyclicSylowNormalizerSolvable
