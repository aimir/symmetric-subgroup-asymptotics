module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDNaturalA2Action
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSimpleProjectiveDescent

@[expose] public section

/-! The actual image of the derived fixed subgroup has a noncentral
fourth root of one in every characteristic. Simplicity is required only
for the SAME original twisted project's final central-quotient descent. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement
namespace SymmetricSubgroupAsymptotics.CFSGTwistedDFixedA2
open CFSGOrthogonalDSerreMatrices CFSGTwistedDA2MatrixWitness
variable (s : ℕ) (q : CFSG.PrimePower)

theorem image_weyl_four :
    ((derivedImageAction s q).rangeRestrict (weylWord s q)) ^ 4 = 1 := by
  apply Subtype.ext
  change (derivedImageAction s q (weylWord s q)) ^ 4 = 1
  rw [weylWord_image, ← map_pow, naturalWeyl_four, map_one]

theorem image_weyl_not_center :
    (derivedImageAction s q).rangeRestrict (weylWord s q) ∉
      Subgroup.center (derivedImageAction s q).range := by
  intro hc
  have hh := congrArg Subtype.val ((Subgroup.mem_center_iff.mp hc)
    ((derivedImageAction s q).rangeRestrict (positiveWord s q)))
  change derivedImageAction s q (positiveWord s q) * derivedImageAction s q (weylWord s q) =
    derivedImageAction s q (weylWord s q) * derivedImageAction s q (positiveWord s q) at hh
  rw [positiveWord_image, weylWord_image] at hh
  have hcomm : ⁅naturalAction s q
      (naturalWeyl (q.Extension 2) (s + 4) (coordinate s 0) (coordinate s 2)
        (coordinate_ne s (by decide))),
      naturalAction s q (chain (q.Extension 2) (s + 4) (coordinate s 0) (coordinate s 2)
        (coordinate_ne s (by decide)) 1)⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr hh.symm
  have hk : ⁅naturalWeyl (q.Extension 2) (s + 4) (coordinate s 0) (coordinate s 2)
        (coordinate_ne s (by decide)),
      chain (q.Extension 2) (s + 4) (coordinate s 0) (coordinate s 2)
        (coordinate_ne s (by decide)) 1⁆ ∈ (naturalAction s q).ker := by
    change naturalAction s q _ = 1
    rw [map_commutatorElement]
    exact hcomm
  change _ ∈ (elementaryImageAction (q.Extension 2) (s + 4) (by omega)).ker at hk
  rw [elementaryImageAction_ker (q.Extension 2) s] at hk
  exact naturalWeyl_commutator_not_center (q.Extension 2) s
    (coordinate s 0) (coordinate s 2) (coordinate_ne s (by decide)) hk

end SymmetricSubgroupAsymptotics.CFSGTwistedDFixedA2
