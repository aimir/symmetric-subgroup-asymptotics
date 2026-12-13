import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimpleDataExceptional
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.NativeFFourHeisenbergIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.NativeGTwoFFourLeastIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.NativeGTwoFFourOuterOrder
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeGTwoAdjointCarrierData
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeFFourAdjointCarrierData
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiFFourOriginalAdjointGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiGTwoOriginalAdjointGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiUntwistedE6OldModel
import SymmetricSubgroupAsymptotics.Analysis.NumericalOuterTwoTransport

/-! The class-number data of TauCeti's groups `G₂(q)` and `F₄(q)`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SimpleDataNativeLie
open PrimitiveNonaffineBudget PrimitiveSocleRawStructure CFSGReduction SimpleDataExceptional
open CFSG.Models.Chevalley CFSG.Blueprint CFSG.Blueprint.Chevalley TauCetiNativeGTwoFFourOuterBudget
open TauCetiUntwistedE6OldModel (oldPrimePower)

theorem card_field (q : TauCeti.PrimePower) : Nat.card (oldPrimePower q).Field = q.card :=
  (CFSG.PrimePower.card_field (oldPrimePower q)).trans rfl

/-- A group with a simple nonabelian isomorphic copy has trivial centre. -/
def quotientCenterEquiv {S M : Type} [Group S] [Group M] [IsSimpleGroup S] (hn : ¬IsMulCommutative S) (e : S ≃* M) :
    S ≃* M ⧸ Subgroup.center M :=
  have hc : Subgroup.center M = ⊥ := by
    have : IsSimpleGroup M := e.symm.isSimpleGroup
    rcases (inferInstance : (Subgroup.center M).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exact absurd ((CFSGReduction.isMulCommutative_congr e).mpr
        ⟨⟨fun a b => (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a)⟩⟩) hn
  e.trans ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot).symm

theorem g2 (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    [Finite (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)] [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    (hn : ¬IsMulCommutative (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)) :
    SimpleData (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) := by
  let P := oldPrimePower q
  have hthree : 3 ≤ Nat.card P.Field := by
    rw [card_field q]
    exact (TauCeti.LieTypeIndex.inStandardRange_iff (.G2 q)).mp ((TauCeti.LieTypeIndex.valid_iff (.G2 q)).mp hv).1
  let e : TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩ ≃* Model CartanMatrix.G₂ P.Field :=
    (g2EquivAdjoint q hv P.Field (card_field q)).trans
      ((TauCetiGTwoOriginalAdjointGroup.sourceEquivNativeFixed P.Field).trans
        (CFSG.HardMathSupport.Seitz.TrialityOdd.Inner.d4FixedG2EquivAll P.Field (by
          rw [ENat.card_eq_coe_natCard]; exact_mod_cast hthree))).symm
  let e' : TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩ ≃* CFSG.Models.G2 P := quotientCenterEquiv hn e
  have : IsSimpleGroup (CFSG.Models.G2 P) := e'.symm.isSimpleGroup
  have : Finite (CFSG.Models.G2 P) := Finite.of_equiv _ e'.toEquiv
  have hq : P.order ≠ 2 := by
    have h1 : Nat.card P.Field = P.order := CFSG.PrimePower.card_field P
    omega
  exact SimpleData.congr e' (typeG2 P hq fun h => hn ((CFSGReduction.isMulCommutative_congr e').mpr h))

theorem f4 (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    [Finite (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)] [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    (hn : ¬IsMulCommutative (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) :
    SimpleData (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) := by
  let P := oldPrimePower q
  have hcard : Nat.card P.Field = P.order := CFSG.PrimePower.card_field P
  let e : TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩ ≃* adjointGroup .F4 P.Field := f4EquivAdjoint q hv P.Field (card_field q)
  have htwo : 2 ≤ P.order := P.prime_isPrime.two_le.trans (Nat.le_self_pow P.exponent_pos.ne' P.prime)
  by_cases hq : 3 ≤ P.order
  · have hcomponent : Nat.card (ConjClasses (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) *
        Nat.card (Outer (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) ≤ P.order ^ 66 := by
      have h1 : Nat.card (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) ≤ P.order ^ 52 := by
        rw [Nat.card_congr e.toEquiv, CFSG.Timmesfeld.ExceptionalOrders.card_adjointGroup_F4, hcard]
        unfold CFSG.Open.ordF4
        calc _ ≤ P.order ^ 24 * P.order ^ 12 * P.order ^ 8 * P.order ^ 6 * P.order ^ 2 := by
              gcongr <;> exact Nat.sub_le _ _
          _ = P.order ^ 52 := by ring
      have h2 : Nat.card (Outer (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) ≤ P.order ^ 3 := by
        have h3 := NumericalOuterTwoTransport.outer_card_le_of_actual_equiv e
          (NativeGTwoFFourOuterOrder.f4_card_le P.prime P.exponent P.prime_isPrime P.exponent_pos P.Field hcard)
        exact h3.trans ((by omega : 2 * P.exponent ≤ 6 * P.exponent).trans
          (CFSGExceptionalOriginalComponentUpper.six_exponent_le_order_cube P))
      calc _ ≤ P.order ^ 52 * P.order ^ 3 := Nat.mul_le_mul ((class_card_le _).trans h1) h2
        _ = P.order ^ 55 := by ring
        _ ≤ P.order ^ 66 := Nat.pow_le_pow_right (by omega) (by decide)
    refine simpleData_of_packet (fun K hK => ?_) (fun ell hell => ?_)
    · refine ((Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hcomponent 3)).trans
        (HeisenbergScaledClassEnvelopeNumerics.scaled_order_cube P.order P.prime hq P.prime_isPrime.two_le
          (three_le_prime_of_order_eq_three P))).trans (Nat.pow_le_pow_right (by decide) ?_)
      have h := NativeFFourHeisenbergIndex.le_index P.Field e P.prime K hK
      rwa [hcard] at h
    · rw [Nat.card_congr e.toEquiv]
      exact NativeGTwoFFourLeastIndexSquare.f4_square P.Field ell (CFSGReduction.leastProperIndex_of_mulEquiv e ell hell)
  · have hp : P.prime = 2 := by
      have h1 : P.prime ≤ P.order := Nat.le_self_pow P.exponent_pos.ne' P.prime
      have h2 := P.prime_isPrime.two_le
      omega
    have hchar : CharP P.Field 2 := hp ▸ (inferInstance : CharP P.Field P.prime)
    let e' : TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩ ≃* CFSG.Models.F4 P :=
      quotientCenterEquiv hn (e.trans (TauCetiFFourOriginalAdjointGroup.originalEquivAdjoint P.Field).symm)
    have : IsSimpleGroup (CFSG.Models.F4 P) := e'.symm.isSimpleGroup
    have : Finite (CFSG.Models.F4 P) := Finite.of_equiv _ e'.toEquiv
    exact SimpleData.congr e' (typeF4 P fun h => hn ((CFSGReduction.isMulCommutative_congr e').mpr h))

end SymmetricSubgroupAsymptotics.SimpleDataNativeLie
