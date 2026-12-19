module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticTernaryModelGeneration
public import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticLargeFieldModelGeneration
public import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticBinaryRankDispatch
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.CFSGSuzukiTwoGeneration
public import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeAModelGeneration

@[expose] public section

/-! The complete original C family has actual generating pairs. The
residual excludes the entire C tag while retaining every other previously
open concrete model obligation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction
open CFSGGeneration

theorem typeC_twoGenerated_of_index (r : ℕ) (q : CFSG.PrimePower)
    (hr : 2 ≤ r) (hsmall : r = 2 → q.order ≠ 2)
    [IsSimpleGroup (CFSG.Models.C r q)] : TwoGenerated (CFSG.Models.C r q) := by
  by_cases hq2 : q.order = 2
  · exact typeC_binary_twoGenerated_of_index r q hr hsmall hq2
  · by_cases hq3 : q.order = 3
    · exact typeC_ternary_twoGenerated_rank r q hr hq3
    · have hq : 2 ≤ q.order := by
        change 2 ≤ q.prime ^ q.exponent
        have hh := Nat.one_lt_pow (Nat.ne_of_gt q.exponent_pos) q.prime_isPrime.one_lt
        omega
      exact typeC_large_field_twoGenerated r hr q (by omega)

end SymmetricSubgroupAsymptotics.CFSGReduction
