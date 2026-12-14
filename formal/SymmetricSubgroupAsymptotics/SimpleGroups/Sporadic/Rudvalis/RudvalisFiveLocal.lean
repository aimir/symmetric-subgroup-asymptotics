import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.RudvalisFiveLocalData
import CFSG.Certificates.Kernel.LocalQTSecSound
import Certificates.Kernel.LocalQT.Cmd
import CFSG.Blueprint.NativeSporadic

/-! The relations for `RudvalisFiveLocalData`, checked in the kernel. -/
set_option autoImplicit false
set_option maxRecDepth 100000

#lqt_sr_cub SymmetricSubgroupAsymptotics.RudvalisFiveLocal.Cert SymmetricSubgroupAsymptotics.RudvalisFiveLocal.data 2 28
  CFSG.Blueprint.NativeSporadic.RuSeed1 CFSG.Blueprint.NativeSporadic.RuSeed2

namespace SymmetricSubgroupAsymptotics.RudvalisFiveLocal
open CFSG.Blueprint CFSG.KC.LQT
open scoped commutatorElement

theorem witness : ∃ x y h : NativeSporadic.Ru,
    x ^ 5 = 1 ∧ y ^ 5 = 1 ∧ ⁅x, y⁆ ≠ 1 ∧ Commute ⁅x, y⁆ x ∧ Commute ⁅x, y⁆ y ∧
      Nat.card (Subgroup.closure ({x, y} : Set NativeSporadic.Ru)) = 5 ^ 3 ∧
      h * x * h⁻¹ = x ^ 0 * y ^ 1 * ⁅x, y⁆ ^ 2 ∧ h * y * h⁻¹ = x ^ 3 * y ^ 0 * ⁅x, y⁆ ^ 4 ∧
      h * ⁅x, y⁆ * h⁻¹ = ⁅x, y⁆ ^ 2 := by
  have h := cub_sound _ Cert.lay_ok Cert.decA Cert.decB Cert.one Cert.steps Cert.cub
  rw [← Cert.LA_eq, ← Cert.LB_eq] at h
  exact h

end SymmetricSubgroupAsymptotics.RudvalisFiveLocal
