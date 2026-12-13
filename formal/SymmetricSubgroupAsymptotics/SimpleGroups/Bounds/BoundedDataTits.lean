import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Tits.TitsWords
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiReeFFourOriginalNativeFixed
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Tits.CFSGTitsCompleteOuterBudget
import CFSG.Sporadic.Schreier.TitsIso

/-! The Tits group: index at least 38, by `TitsMotion`. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataTits
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor CFSGReeFFourFieldParameters
  CFSG.LieType.Ree CFSG.LieType.Chevalley CFSG.Blueprint.Chevalley TauCetiReeFFourOriginalNativeFixed

/-- The relations hold in every image in which `z` and `t` stay nontrivial. -/
theorem map {G H : Type*} [Group G] [Group H] (ψ : G →* H) {t e f h k z : G} (D : TitsMotion.Data t e f h k z) (ht : ψ t ≠ 1)
    (hz : ψ z ≠ 1) : TitsMotion.Data (ψ t) (ψ e) (ψ f) (ψ h) (ψ k) (ψ z) := by
  have q : ∀ {a b : G}, a = b → ψ a = ψ b := fun h => congrArg ψ h
  exact
  { t5 := by simpa using q D.t5
    t1 := ht
    e2 := by simpa using q D.e2
    ee1 := by simpa using q D.ee1
    ee2 := by simpa using q D.ee2
    z2 := by simpa using q D.z2
    z1 := hz
    zt := by simpa using q D.zt
    ze := by simpa using q D.ze
    zf := by simpa using q D.zf
    f0 := by simpa using q D.f0
    f1 := by simpa using q D.f1
    f2 := by simpa using q D.f2
    f3 := by simpa using q D.f3
    f4 := by simpa using q D.f4
    st := by simpa using q D.st
    ks := by simpa using q D.ks
    ht := by simpa using q D.ht
    hs := by simpa using q D.hs }

theorem t_not_central {G : Type*} [Group G] {t e f h k z : G} (D : TitsMotion.Data t e f h k z) : t ∉ Subgroup.center G := by
  intro hc
  have h1 : h * t * h⁻¹ = t := by rw [Subgroup.mem_center_iff.mp hc h, mul_inv_cancel_right]
  have h2 := D.ht
  rw [h1, pow_two] at h2
  exact D.t1 (mul_left_cancel (a := t) (h2.symm.trans (mul_one t).symm))

theorem fixed_eq : reeFixed ReeTag.F4 (Field 0) 0 = TauCeti.fixedSubgroup (CFSG.TauCetiBridge.ReeF4.reeF (Field 0) 0) := by
  ext g
  exact Iff.rfl

theorem data : ∃ t e f h k z : CFSG.Models.Tits, TitsMotion.Data t e f h k z := by
  have : ∃ t e f h k z : TauCeti.FixedPointCandidate (CFSG.TauCetiBridge.ReeF4.reeF (Field 0) 0), TitsMotion.Data t e f h k z := by
    change ∃ t e f h k z : TauCeti.DerivedCentralQuotient (TauCeti.fixedSubgroup (CFSG.TauCetiBridge.ReeF4.reeF (Field 0) 0)),
      TitsMotion.Data t e f h k z
    rw [← fixed_eq]
    have D := TitsWords.data (Field 0)
    refine ⟨_, _, _, _, _, _, map (QuotientGroup.mk' (Subgroup.center (TitsWords.D (Field 0)))) D ?_ ?_⟩
    · intro h1
      exact t_not_central D ((QuotientGroup.eq_one_iff _).mp h1)
    · intro h1
      exact TitsWords.not_commute (Field 0) (Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp h1) _).symm
  obtain ⟨t, e, f, h, k, z, D⟩ := this
  have hinj := originalTitsEquivNativeCandidate.symm.injective
  exact ⟨_, _, _, _, _, _, map originalTitsEquivNativeCandidate.symm.toMonoidHom D
    (fun h1 => D.t1 (hinj (h1.trans (map_one _).symm))) (fun h1 => D.z1 (hinj (h1.trans (map_one _).symm)))⟩

theorem budget : Budget 38 ((17971200 / 38 + 1) * 6) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem card : Nat.card CFSG.Models.Tits = 17971200 := by
  have hK : Nat.card (Field 0) = 2 := field_card 0
  have : Fact (Nat.card (Field 0) = 2) := ⟨hK⟩
  rw [Nat.card_congr originalTitsEquivNativeCandidate.toEquiv]
  change Nat.card (TauCeti.DerivedCentralQuotient (TauCeti.fixedSubgroup (CFSG.TauCetiBridge.ReeF4.reeF (Field 0) 0))) = _
  rw [← fixed_eq]
  change Nat.card (_ ⧸ Subgroup.center (commutator (reeFixed ReeTag.F4 (Field 0) 0))) = _
  rw [CFSG.Sporadic.Schreier.Tits.center_commutator_reeFixed hK,
    Nat.card_congr (QuotientGroup.quotientBot (G := commutator (reeFixed ReeTag.F4 (Field 0) 0))).toEquiv,
    Nat.card_congr (CFSG.Sporadic.Schreier.Tits.titsDerivedIso (K := Field 0)).toEquiv]
  exact CFSG.Sporadic.Schreier.Tits.card_titsD

theorem tits [Finite CFSG.Models.Tits] [IsSimpleGroup CFSG.Models.Tits] (hn : ¬IsMulCommutative CFSG.Models.Tits) :
    BoundedData CFSG.Models.Tits := by
  obtain ⟨t, e, f, h, k, z, D⟩ := data
  exact SporadicBoundedData.of_index hn (MulEquiv.refl _) 17971200 6 38 card CFSGTitsCompleteOuterBudget.outer_card_le_six
    (TitsMotion.Data.floor D D (by rw [card]; decide)) (by decide) budget (by decide)

end SymmetricSubgroupAsymptotics.BoundedDataTits
