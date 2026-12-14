import CFSG.GroupTheory.LocalCores.Layer.CentralExtension
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Standard central-extension transport through the actual derived group
and FULL centers. Every structure premise is discharged in the Fi22 consumer. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CentralExtensionDerivedCenterTransport
variable {G H : Type*} [Group G] [Group H]

noncomputable def perfectCenterEquiv [Group.IsPerfect G]
    (f : G →* H) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center G) :
    G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H := by
  have hc : Subgroup.center G = ((QuotientGroup.mk' (Subgroup.center H)).comp f).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk',
      CFSG.LocalCores.comap_center_eq_of_perfect (inferInstance : Group.IsPerfect G) f hf hk]
  exact (QuotientGroup.quotientMulEquivOfEq hc).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ ((QuotientGroup.mk'_surjective _).comp hf))

noncomputable def derivedCenterEquiv [Group.IsPerfect H]
    (f : G →* H) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center G) :
    (commutator G) ⧸ Subgroup.center (commutator G) ≃* H ⧸ Subgroup.center H := by
  obtain ⟨_, hperf, hsurj⟩ := CFSG.LocalCores.central_extension_derived_of_surjective
    f hf hk (inferInstance : Group.IsPerfect H)
  letI : Group.IsPerfect (commutator G) := hperf
  let d := f.comp (commutator G).subtype
  apply perfectCenterEquiv d hsurj
  intro x hx
  have hxc : (x : G) ∈ Subgroup.center G := hk hx
  rw [Subgroup.mem_center_iff] at hxc ⊢
  intro y
  exact Subtype.ext (hxc (y : G))
end SymmetricSubgroupAsymptotics.CentralExtensionDerivedCenterTransport
