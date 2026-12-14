module

public import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeGTwoFFourOuterBudget
public import CFSG.Timmesfeld.Orders.ExceptionalUntwisted
public import CFSG.LieType.Chevalley.MinimalBorelOvergroups
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Proper native Borel/parabolic subgroups prove the least-index square bound.
The F4 field-two case uses two strict parabolic steps, not a model order oracle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeGTwoFFourLeastIndexSquare
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open PrimitiveSocleRawStructure CFSG.Timmesfeld.ExceptionalOrders

local instance (τ : Tag) : NeZero τ.rank := ⟨by cases τ <;> decide⟩

 theorem least_square_of_large_subgroup {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hH : H ≠ ⊤) (hc : Nat.card G < (Nat.card H)^2)
    (ell : ℕ) (hell : LeastProperIndex G ell) : ell^2 < Nat.card G := by
  have he := H.card_mul_index
  have hp : 0 < Nat.card G := Nat.card_pos
  have hia : H.index < Nat.card H := by
    by_contra h
    have hle : Nat.card H ≤ H.index := Nat.le_of_not_gt h
    have hh : (Nat.card H)^2 ≤ Nat.card G := by
      calc
        (Nat.card H)^2 = Nat.card H * Nat.card H := pow_two _
        _ ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ hle
        _ = Nat.card G := he
    omega
  have hi : 0 < H.index := by nlinarith [he]
  have hsq : H.index^2 < Nat.card G := by nlinarith [he]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (hell.2 H hH) 2) hsq

 theorem twice_card_le_of_lt {G : Type*} [Group G] [Finite G]
    {H J : Subgroup G} (h : H < J) : 2 * Nat.card H ≤ Nat.card J := by
  let U := H.subgroupOf J
  have hu : U ≠ ⊤ := by
    intro hh
    exact h.not_ge (Subgroup.subgroupOf_eq_top.mp hh)
  have hi : 2 ≤ U.index := U.one_lt_index_of_ne_top hu
  have he := U.card_mul_index
  have hc : Nat.card U = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.le).toEquiv
  rw [hc] at he
  nlinarith

 theorem parabolic_proper (τ : Tag) (K : Type) [Field K]
    (J : Set (Fin τ.rank)) (i : Fin τ.rank) (hi : i ∉ J) :
    (parabolicSubgroup τ K J).subgroupOf (adjointGroup τ K) ≠ ⊤ := by
  intro hh
  have hw : weylElt τ K i 1 ∈ parabolicSubgroup τ K J :=
    (Subgroup.subgroupOf_eq_top.mp hh) (weylElt_mem_adjointGroup i 1)
  exact hi (weylElt_mem_parabolicSubgroup_iff.mp hw)

private theorem card_borel_G2 (K : Type) [Field K] [Finite K] :
    Nat.card (borelGroup .G2 K) = (Nat.card K-1)^2 * Nat.card K^6 := by
  rw [card_borelGroup, card_torusGroup_G2, card_posUnipotent, ncard_posRoots_G2]

private theorem card_borel_F4 (K : Type) [Field K] [Finite K] :
    Nat.card (borelGroup .F4 K) = (Nat.card K-1)^4 * Nat.card K^24 := by
  rw [card_borelGroup, card_torusGroup_F4, card_posUnipotent, ncard_posRoots_F4]

private theorem base_le_square_pred (q : ℕ) (hq : 3 ≤ q) : q ≤ (q-1)^2 := by
  have h1 : 2 ≤ q-1 := by omega
  have h2 : q ≤ 2*(q-1) := by omega
  nlinarith

private theorem g2_order_lt_borel_square (q : ℕ) (hq : 3 ≤ q) :
    CFSG.Open.ordG2 q < ((q-1)^2*q^6)^2 := by
  have hp : 0 < q := by omega
  have h6 : q^6-1 < q^6 := Nat.sub_lt (pow_pos hp _) (by decide)
  have h2 : q^2-1 < q^2 := Nat.sub_lt (pow_pos hp _) (by decide)
  have hlt : CFSG.Open.ordG2 q < q^14 := by
    unfold CFSG.Open.ordG2
    calc
      q^6*(q^6-1)*(q^2-1) < q^6*q^6*q^2 := by gcongr
      _ = q^14 := by ring
  have hh := base_le_square_pred q hq
  have hle : q^14 ≤ ((q-1)^2*q^6)^2 := by
    calc
      q^14 = (q*q^6)^2 := by ring
      _ ≤ ((q-1)^2*q^6)^2 := by gcongr
  exact hlt.trans_le hle

private theorem f4_order_lt_borel_square (q : ℕ) (hq : 3 ≤ q) :
    CFSG.Open.ordF4 q < ((q-1)^4*q^24)^2 := by
  have hp : 0 < q := by omega
  have hlt : CFSG.Open.ordF4 q < q^52 := by
    unfold CFSG.Open.ordF4
    calc
      q^24*(q^12-1)*(q^8-1)*(q^6-1)*(q^2-1) <
          q^24*q^12*q^8*q^6*q^2 := by
        gcongr <;> exact Nat.sub_lt (pow_pos hp _) (by decide)
      _ = q^52 := by ring
  have hh := base_le_square_pred q hq
  have hle : q^52 ≤ ((q-1)^4*q^24)^2 := by
    calc
      q^52 = (q^2*q^24)^2 := by ring
      _ ≤ ((q-1)^4*q^24)^2 := by
        have hpow := Nat.pow_le_pow_left hh 2
        simp only [← pow_mul] at hpow
        gcongr
  exact hlt.trans_le hle

 theorem g2_square (K : Type) [Field K] [Finite K] (hq : 3 ≤ Nat.card K)
    (ell : ℕ) (hell : LeastProperIndex (adjointGroup .G2 K) ell) :
    ell^2 < Nat.card (adjointGroup .G2 K) := by
  letI := finite_modGL (τ := Tag.G2) (K := K)
  let H := (borelGroup .G2 K).subgroupOf (adjointGroup .G2 K)
  have hc : Nat.card H = (Nat.card K-1)^2*Nat.card K^6 := by
    rw [card_subgroupOf_of_le borelGroup_le_adjointGroup', card_borel_G2]
  have hh : H ≠ ⊤ := by
    simpa only [H, parabolicSubgroup_empty] using!
      parabolic_proper .G2 K ∅ 0 (by simp)
  apply least_square_of_large_subgroup H hh _ ell hell
  rw [card_adjointGroup_G2, hc]
  exact g2_order_lt_borel_square _ hq

 theorem f4_square (K : Type) [Field K] [Finite K]
    (ell : ℕ) (hell : LeastProperIndex (adjointGroup .F4 K) ell) :
    ell^2 < Nat.card (adjointGroup .F4 K) := by
  letI := finite_modGL (τ := Tag.F4) (K := K)
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  by_cases hthree : 3 ≤ Nat.card K
  · let H := (borelGroup .F4 K).subgroupOf (adjointGroup .F4 K)
    have hc : Nat.card H = (Nat.card K-1)^4*Nat.card K^24 := by
      rw [card_subgroupOf_of_le borelGroup_le_adjointGroup', card_borel_F4]
    have hh : H ≠ ⊤ := by
      simpa only [H, parabolicSubgroup_empty] using!
        parabolic_proper .F4 K ∅ 0 (by simp)
    apply least_square_of_large_subgroup H hh _ ell hell
    rw [card_adjointGroup_F4, hc]
    exact f4_order_lt_borel_square _ hthree
  · have htwo : Nat.card K = 2 := by omega
    let J : Set (Fin Tag.F4.rank) := {0,3}
    let P := parabolicSubgroup .F4 K J
    let H := P.subgroupOf (adjointGroup .F4 K)
    have h01 : borelGroup .F4 K < parabolicSubgroup .F4 K {0} :=
      borelGroup_lt_parabolicSubgroup (Set.singleton_nonempty 0)
    have h12 : parabolicSubgroup .F4 K {0} < P := by
      apply lt_of_le_of_ne
      · exact parabolicSubgroup_le_parabolicSubgroup_iff.mpr (by simp [J])
      · intro he
        have hs := parabolicSubgroup_injective he
        have : (3 : Fin Tag.F4.rank) ∈ ({0} : Set (Fin Tag.F4.rank)) := by
          rw [hs]; simp [J]
        norm_num at this
    have hlarge : 4*Nat.card (borelGroup .F4 K) ≤ Nat.card P := by
      have h1 := twice_card_le_of_lt h01
      have h2 := twice_card_le_of_lt h12
      omega
    have hc : Nat.card H = Nat.card P :=
      card_subgroupOf_of_le (parabolicSubgroup_le_adjointGroup .F4 K J)
    have hh : H ≠ ⊤ := parabolic_proper .F4 K J 1 (by simp [J])
    apply least_square_of_large_subgroup H hh _ ell hell
    rw [card_adjointGroup_F4, hc]
    have hnum : CFSG.Open.ordF4 2 < (4*((2-1)^4*2^24))^2 := by
      norm_num [CFSG.Open.ordF4]
    rw [card_borel_F4, htwo] at hlarge
    rw [htwo]
    exact hnum.trans_le (Nat.pow_le_pow_left hlarge 2)

end SymmetricSubgroupAsymptotics.NativeGTwoFFourLeastIndexSquare
