import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGInfiniteSimplePolylogRank
import SymmetricSubgroupAsymptotics.GroupTheory.IntegerLogSquareRootCeilingCertificate

/-! A uniform actual nonaffine primitive rank budget from CFSG alone.
The finite menu is absorbed by genuine finite constants, not by assuming
orders, displayed pairs or numerical outer callbacks. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.CFSGNonaffinePrimitivePolylogRank
open PrimitiveSocleRawStructure PrimitiveSocleLargeOneFactorOrdinaryCFSGReduction
open FiniteModelPrimitiveOrdinaryBudget

def finiteModel : Option CFSG.Sporadic → Type
  | none => CFSG.Models.Tits
  | some s => s.Model

instance (i : Option CFSG.Sporadic) : Group (finiteModel i) := by
  cases i <;> unfold finiteModel <;> infer_instance

private theorem remaining_budget (C : ℕ)
    (hC : ∀ i,HasModelBudget (finiteModel i) C)
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X) (i : CFSG.Index) (hi : RemainingModel i)
    (e : D.Simple ≃* i.Model) :
    MarkedC4.genRank G ≤ (Nat.log 2 (Nat.card X)+2)*C+(Nat.log 2 (Nat.card X))^2 := by
  cases i <;> try { exact hi.elim }
  case tits => exact hC none D e
  case sporadic s => exact hC (some s) D e

theorem logb_le_natLog_add_one (n : ℕ) (hn : 0<n) :
    Real.logb 2 (n : ℝ) ≤ (Nat.log 2 n : ℝ)+1 := by
  have hh := IntegerLogSquareRootCeilingCertificate.log_upper n 1 (Nat.log 2 n+1)
    hn (by decide)
    (by simpa only [pow_one] using! (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le)
  simpa only [Nat.cast_add,Nat.cast_one,div_one] using! hh

end SymmetricSubgroupAsymptotics.CFSGNonaffinePrimitivePolylogRank
