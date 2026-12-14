import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairLiteralTopModel
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightTop29SmallAxes
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightTopGroupBounds
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightTop29K30AxisZeroCapacity
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightTop29K30Axis22Pilot
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightTop29K30Axis23Capacity
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairCoarseNormalQuotientCenter
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairSharedJointAxisCards
import SymmetricSubgroupAsymptotics.Binary.CentralIndexFourDerivedBound
import SymmetricSubgroupAsymptotics.Binary.NormalFPacketOfActualProduct
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightTop31K44ZeroCapacity
import SymmetricSubgroupAsymptotics.Binary.RDT.RDTNormalFTop31ProperSelected
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightTop31K45AxisCoverage
section

/-! Every SAME original normal quotient in the selected actual8T29/K30
family. Large axes use generic actual order bounds. Only the three small
axes use finite coordinate envelopes. No lift offset or split extension
is selected; the exact excess-one adapter supplies the derived-denominator
and full quotient-abelianization hypotheses. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairFrame
open BinaryRegularEightNaturalRegistry (chart0 chart22 chart23 chart30)

variable {X : Type} [Finite X] {U : Subgroup (Equiv.Perm X)}
    (F : BinaryPairFrame U (Fin 8))

/-- Algebraic input from the original rank-preserving excess-one quotient
is explicit here; no new retained hypothesis is added by this installer. -/
theorem top29_kernel30_all_normal_unit
    (hU : IsPGroup 2 U) (hrank : 5 ≤ MarkedC4.genRank U)
    (hH : F.top.range = BinaryEightTop29CoordinateAction.H)
    (hK : F.kernelSpace = chart30.space)
    (N : Subgroup U) [N.Normal] (hNderived : N ≤ commutator U)
    (hAbQ : Nat.card (Abelianization (U ⧸ N)) ≤ 32)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b=b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧
      MarkedC4.ActualNormalFMarkedPeel.commutatorLog W +
        MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 8 ∧
      MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 4 := by
  let e : BinaryEightTop29CoordinateAction.H ≃* F.top.range :=
    (MulEquiv.subgroupCongr hH).symm
  have he : ∀ g v, BinaryEightTop29CoordinateAction.rho g v =
      F.coordinateTopAction (e g) v := fun _ _ => rfl
  have hkcard : Nat.card F.kernelSpace = 32 := by rw [hK,chart30.card]; norm_num
  have htopcard : Nat.card F.top.range = 64 :=
    (Nat.card_congr e.symm.toEquiv).trans BinaryMenuCayley8T29.exact_card
  have hu : Nat.card U = 2048 := by
    have hh := F.kernelSpace_card_mul_top
    rw [hkcard,htopcard] at hh
    omega
  have habU : 32 ≤ Nat.card (Abelianization U) := by
    have hp := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hrank).trans
      (pGroup_pow_genRank_le_abelianization_card 2 hU)
    norm_num at hp
    exact hp
  have hdU : Nat.card (commutator U) ≤ 64 := by
    have hc := (commutator U).card_eq_card_quotient_mul_card_subgroup
    change Nat.card U = Nat.card (Abelianization U) * Nat.card (commutator U) at hc
    rw [hu] at hc
    nlinarith
  have hdN : Nat.card N * Nat.card (commutator (U ⧸ N)) ≤ 64 := by
    have hc := quotient_derived_card_mul_intersection N
    rw [inf_eq_left.mpr hNderived] at hc
    exact hc.le.trans hdU
  have haN : Nat.card (F.ambientAxis N) ≤ Nat.card N := by
    rw [F.axis_card_eq_kernel_intersection N]
    exact Subgroup.card_le_of_le inf_le_right
  have hAD : Nat.card (F.ambientAxis N) * Nat.card (commutator (U ⧸ N)) ≤ 64 :=
    (Nat.mul_le_mul_right _ haN).trans hdN
  have hzTop : Nat.card (Subgroup.center F.top.range) ≤ 2 := by
    have hc := Nat.card_congr (RDTDegreeEightExceptionalTransport.centerEquiv e).toEquiv
    rw [← hc]
    exact BinaryEightTop29GroupBounds.center_card_le_two
  have finish (hd hz : ℕ)
      (hderived : Nat.card (commutator (U ⧸ N)) ≤ hd)
      (hcenter : Nat.card (Subgroup.center (U ⧸ N)) ≤ hz)
      (hprod : hd * hz ≤ 256) (hzc : hz ≤ 16) :
      ∃ W : Subgroup (U ⧸ N), W.Normal ∧
        MarkedC4.ActualNormalFMarkedPeel.commutatorLog W +
          MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 8 ∧
        MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 4 := by
    have hp := normalF_unit_packet_of_actual_product_bound (⊤ : Subgroup (U ⧸ N)) 8 4
      (by simpa only [MarkedC4.RDTNormalFInterface.targetCommutator,
        MarkedC4.RDTNormalFInterface.targetCentralizer,Subgroup.coe_top,
        Subgroup.centralizer_univ] using! (Nat.mul_le_mul hderived hcenter).trans hprod)
      (by simpa only [MarkedC4.RDTNormalFInterface.targetCentralizer,
        Subgroup.coe_top,Subgroup.centralizer_univ] using! hcenter.trans hzc)
    exact ⟨⊤,inferInstance,hp.1,hp.2⟩
  have small (hsmall : Nat.card (F.ambientAxis N) < 8) :
      ∃ W : Subgroup (U ⧸ N), W.Normal ∧
        MarkedC4.ActualNormalFMarkedPeel.commutatorLog W +
          MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 8 ∧
        MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 4 := by
    let A := F.literalTopAxis BinaryEightTop29CoordinateAction.H hH N
    have hAs : A.toSubmodule = F.ambientAxis N := F.literalTopAxis_space _ hH N
    rcases BinaryEightTop29SmallAxes.small_space A (by simpa only [hAs] using! hsmall) with
      hzero | htwo | hone
    · have haxis : F.ambientAxis N = chart0.space := hAs.symm.trans hzero
      have hz : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^1 := by
        apply F.center_card_le_of_joint_axis N 1
        by_cases hN : N ≤ F.top.ker
        · rw [if_pos hN]
          rw [F.shared_fixed_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,
            F.shared_central_top_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,haxis]
          exact BinaryEightTop29K30AxisZeroCapacity.central_coordinate_capacity.trans (by rw [chart0.card]; norm_num [hN])
        · rw [if_neg hN]
          rw [F.shared_fixed_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,
            F.shared_top_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,haxis]
          exact BinaryEightTop29K30AxisZeroCapacity.coordinate_capacity.trans (by rw [chart0.card]; norm_num [hN])
      have hd : Nat.card (commutator (U ⧸ N)) ≤ 64 := by
        rw [haxis,chart0.card] at hAD
        norm_num at hAD
        omega
      exact finish 64 (2^1) hd hz (by norm_num) (by norm_num)
    · have haxis : F.ambientAxis N = chart22.space := hAs.symm.trans htwo
      have hz : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^4 := by
        apply F.center_card_le_of_joint_axis N 4
        by_cases hN : N ≤ F.top.ker
        · rw [if_pos hN]
          rw [F.shared_fixed_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,
            F.shared_central_top_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,haxis]
          exact BinaryEightTop29K30Axis22Pilot.central_coordinate_capacity.trans (by rw [chart22.card]; norm_num [hN])
        · rw [if_neg hN]
          rw [F.shared_fixed_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,
            F.shared_top_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,haxis]
          exact BinaryEightTop29K30Axis22Pilot.coordinate_capacity.trans (by rw [chart22.card]; norm_num [hN])
      have hd : Nat.card (commutator (U ⧸ N)) ≤ 16 := by
        rw [haxis,chart22.card] at hAD
        norm_num at hAD
        omega
      exact finish 16 (2^4) hd hz (by norm_num) (by norm_num)
    · have haxis : F.ambientAxis N = chart23.space := hAs.symm.trans hone
      have hz : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^2 := by
        apply F.center_card_le_of_joint_axis N 2
        by_cases hN : N ≤ F.top.ker
        · rw [if_pos hN]
          rw [F.shared_fixed_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,
            F.shared_central_top_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,haxis]
          exact BinaryEightTop29K30Axis23Capacity.central_coordinate_capacity.trans (by rw [chart23.card]; norm_num [hN])
        · rw [if_neg hN]
          rw [F.shared_fixed_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,
            F.shared_top_axis_card BinaryEightTop29CoordinateAction.rho e he N
            chart30.space hK.symm,haxis]
          exact BinaryEightTop29K30Axis23Capacity.coordinate_capacity.trans (by rw [chart23.card]; norm_num [hN])
      have hd : Nat.card (commutator (U ⧸ N)) ≤ 32 := by
        rw [haxis,chart23.card] at hAD
        norm_num at hAD
        omega
      exact finish 32 (2^2) hd hz (by norm_num) (by norm_num)
  by_cases hN : N ≤ F.top.ker
  · by_cases hbig : 4 ≤ Nat.card (F.ambientAxis N)
    · have hn : 4 ≤ Nat.card N := hbig.trans haN
      have hd : Nat.card (commutator (U ⧸ N)) ≤ 16 := by nlinarith
      have hz : Nat.card (Subgroup.center (U ⧸ N)) ≤ 16 := by
        have hh := (F.kernel_normal_center_card_mul_le_kernel_mul_top_center N hN).trans
          (Nat.mul_le_mul (le_of_eq hkcard) hzTop)
        nlinarith
      exact finish 16 16 hd hz (by norm_num) le_rfl
    · exact small (by omega)
  · by_cases hbig : 8 ≤ Nat.card (F.ambientAxis N)
    · have hi := two_mul_inf_card_le_of_not_le F.top.ker N hN
      rw [← F.axis_card_eq_kernel_intersection N] at hi
      have hn : 16 ≤ Nat.card N := by omega
      have hd : Nat.card (commutator (U ⧸ N)) ≤ 4 := by nlinarith
      have hz := CentralIndexFourDerivedBound.center_card_le_sixteen_of_small_derived
        (hU.to_quotient N) hd hAbQ hnonab
      exact finish 4 16 hd hz (by norm_num) le_rfl
    · exact small (by omega)

end SymmetricSubgroupAsymptotics.BinaryPairFrame

end

end

section

/-! All original normal quotients in the small31/K44 family. One
zero-axis coordinate bound supplements generic source/derived cardinal
estimates. No original normal or source-row census is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairFrame
open BinaryRegularEightNaturalRegistry (chart0 chart44)
variable {X : Type} [Finite X] {U : Subgroup (Equiv.Perm X)}
    (F : BinaryPairFrame U (Fin 8))

theorem top31_kernel44_all_normal_unit
    (hU : IsPGroup 2 U) (hrank : 5 ≤ MarkedC4.genRank U)
    (hH : F.top.range = BinaryEightTop31CoordinateAction.H)
    (hK : F.kernelSpace = chart44.space)
    (N : Subgroup U) [N.Normal] (hNderived : N ≤ commutator U)
    (hAbQ : Nat.card (Abelianization (U ⧸ N)) ≤ 32)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b=b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧
      MarkedC4.ActualNormalFMarkedPeel.commutatorLog W +
        MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 8 ∧
      MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 4 := by
  let e : BinaryEightTop31CoordinateAction.H ≃* F.top.range := (MulEquiv.subgroupCongr hH).symm
  have he : ∀ r v, BinaryEightTop31CoordinateAction.rho r v =
      F.coordinateTopAction (e r) v := fun _ _ => rfl
  have hkcard : Nat.card F.kernelSpace = 8 := by rw [hK,chart44.card]; norm_num
  have hu : Nat.card U = 512 := by
    have ht : Nat.card F.top.range = 64 :=
      (Nat.card_congr e.symm.toEquiv).trans BinaryMenuCayley8T31.exact_card
    have hh := F.kernelSpace_card_mul_top
    rw [hkcard,ht] at hh
    omega
  have habU : 32 ≤ Nat.card (Abelianization U) := by
    have hp := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hrank).trans
      (pGroup_pow_genRank_le_abelianization_card 2 hU)
    norm_num at hp
    exact hp
  have hdU : Nat.card (commutator U) ≤ 16 := by
    have hc := (commutator U).card_eq_card_quotient_mul_card_subgroup
    change Nat.card U = Nat.card (Abelianization U) * Nat.card (commutator U) at hc
    rw [hu] at hc
    nlinarith
  have hdN : Nat.card N * Nat.card (commutator (U ⧸ N)) ≤ 16 := by
    have hc := quotient_derived_card_mul_intersection N
    rw [inf_eq_left.mpr hNderived] at hc
    exact hc.le.trans hdU
  have hn : 0 < Nat.card N := Nat.card_pos
  have hd : Nat.card (commutator (U ⧸ N)) ≤ 16 := by nlinarith
  have hzTop : Nat.card (Subgroup.center F.top.range) ≤ 2 := by
    have hc := Nat.card_congr (RDTDegreeEightExceptionalTransport.centerEquiv e).toEquiv
    rw [← hc]
    exact BinaryEightTop31GroupBounds.center_card_le_two
  have hz : Nat.card (Subgroup.center (U ⧸ N)) ≤ 16 := by
    by_cases hN : N ≤ F.top.ker
    · have hh := (F.kernel_normal_center_card_mul_le_kernel_mul_top_center N hN).trans
        (Nat.mul_le_mul (le_of_eq hkcard) hzTop)
      nlinarith
    · by_cases hbig : 2 ≤ Nat.card (F.ambientAxis N)
      · have hh := two_mul_inf_card_le_of_not_le F.top.ker N hN
        rw [← F.axis_card_eq_kernel_intersection N] at hh
        have hdsmall : Nat.card (commutator (U ⧸ N)) ≤ 4 := by nlinarith
        exact CentralIndexFourDerivedBound.center_card_le_sixteen_of_small_derived
          (hU.to_quotient N) hdsmall hAbQ hnonab
      · have hc : Nat.card (F.ambientAxis N) =
            2^Module.finrank (ZMod 2) (F.ambientAxis N) := by
          simpa only [Nat.card_zmod] using!
            (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F.ambientAxis N))
        have hzero : Module.finrank (ZMod 2) (F.ambientAxis N) = 0 := by
          by_contra h
          have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
            (show 1 ≤ Module.finrank (ZMod 2) (F.ambientAxis N) by omega)
          norm_num at hp
          omega
        have hbot : F.ambientAxis N = ⊥ := Submodule.finrank_eq_zero.mp hzero
        have haxis : F.ambientAxis N = chart0.space := hbot.trans
          (Submodule.finrank_eq_zero.mp chart0.finrank).symm
        have hh := F.arbitrary_normal_center_card_mul_le N
        rw [F.shared_fixed_axis_card BinaryEightTop31CoordinateAction.rho e he N chart44.space hK.symm,
          F.shared_top_axis_card BinaryEightTop31CoordinateAction.rho e he N chart44.space hK.symm,haxis] at hh
        have hp := hh.trans BinaryEightTop31K44ZeroCapacity.coordinate_capacity
        have hNC := two_mul_inf_card_le_of_not_le F.top.ker N hN
        have ha : 0 < Nat.card (F.top.ker ⊓ N : Subgroup U) := Nat.card_pos
        nlinarith
  have hp := normalF_unit_packet_of_actual_product_bound (⊤ : Subgroup (U ⧸ N)) 8 4
    (by simpa only [MarkedC4.RDTNormalFInterface.targetCommutator,
      MarkedC4.RDTNormalFInterface.targetCentralizer,Subgroup.coe_top,
      Subgroup.centralizer_univ] using! (Nat.mul_le_mul hd hz).trans (by norm_num : 16*16 ≤ 2^8))
    (by simpa only [MarkedC4.RDTNormalFInterface.targetCentralizer,Subgroup.coe_top,
      Subgroup.centralizer_univ] using! hz)
  exact ⟨⊤,inferInstance,hp.1,hp.2⟩
end SymmetricSubgroupAsymptotics.BinaryPairFrame

end

end

section

/-! Every SAME original normal quotient in the31 augmentation family.
Only zero/constant kernel denominators use selected proper normal images.
All other axes use joint Qtop factors; large outside normals use the
proved small-derived/abelianization bound. No split extension is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairFrame
open BinaryRegularEightNaturalRegistry (chart45)
open BinaryEightTop31K45JointCounts
variable {X : Type} [Finite X] {U : Subgroup (Equiv.Perm X)}
    (F : BinaryPairFrame U (Fin 8))

theorem top31_kernel45_all_normal_unit
    (hU : IsPGroup 2 U) (hrank : 5 ≤ MarkedC4.genRank U)
    (hH : F.top.range = BinaryEightTop31CoordinateAction.H)
    (hK : F.kernelSpace = chart45.space)
    (N : Subgroup U) [N.Normal] (hNderived : N ≤ commutator U)
    (hAbQ : Nat.card (Abelianization (U ⧸ N)) ≤ 32)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b=b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧
      MarkedC4.ActualNormalFMarkedPeel.commutatorLog W +
        MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 8 ∧
      MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 4 := by
  let e : BinaryEightTop31CoordinateAction.H ≃* F.top.range := (MulEquiv.subgroupCongr hH).symm
  have he : ∀ r v, BinaryEightTop31CoordinateAction.rho r v =
      F.coordinateTopAction (e r) v := fun _ _ => rfl
  have hu : Nat.card U = 8192 := by
    have hk : Nat.card F.kernelSpace = 128 := by rw [hK,chart45.card]; norm_num
    have ht : Nat.card F.top.range = 64 :=
      (Nat.card_congr e.symm.toEquiv).trans BinaryMenuCayley8T31.exact_card
    have hh := F.kernelSpace_card_mul_top
    rw [hk,ht] at hh
    omega
  have habU : 32 ≤ Nat.card (Abelianization U) := by
    have hp := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hrank).trans
      (pGroup_pow_genRank_le_abelianization_card 2 hU)
    norm_num at hp
    exact hp
  have hdU : Nat.card (commutator U) ≤ 256 := by
    have hc := (commutator U).card_eq_card_quotient_mul_card_subgroup
    change Nat.card U = Nat.card (Abelianization U) * Nat.card (commutator U) at hc
    rw [hu] at hc
    nlinarith
  have hdN : Nat.card N * Nat.card (commutator (U ⧸ N)) ≤ 256 := by
    have hc := quotient_derived_card_mul_intersection N
    rw [inf_eq_left.mpr hNderived] at hc
    exact hc.le.trans hdU
  have hAD : Nat.card (F.ambientAxis N) * Nat.card (commutator (U ⧸ N)) ≤ 256 :=
    (Nat.mul_le_mul_right _ (by
      rw [F.axis_card_eq_kernel_intersection N]
      exact Subgroup.card_le_of_le inf_le_right)).trans hdN
  let A := F.literalTopAxis BinaryEightTop31CoordinateAction.H hH N
  have hAs : A.toSubmodule = F.ambientAxis N := F.literalTopAxis_space _ hH N
  obtain ⟨i,hi⟩ := BinaryEightTop31K45AxisCoverage.complete A (by
    rw [hAs,← hK]
    exact F.ambientAxis_le_kernelSpace N)
  have haxis : F.ambientAxis N = (axes i).2.space := hAs.symm.trans hi
  have hd : Nat.card (commutator (U ⧸ N)) ≤ 2^(derivedExponent i) := by
    have hp : 0 < Nat.card (F.ambientAxis N) := Nat.card_pos
    have hc := derived_arithmetic i
    rw [← haxis] at hc
    nlinarith
  have finish (d z : ℕ)
      (hderived : Nat.card (commutator (U ⧸ N)) ≤ d)
      (hcenter : Nat.card (Subgroup.center (U ⧸ N)) ≤ z)
      (hprod : d*z ≤ 256) (hzc : z ≤ 16) :
      ∃ W : Subgroup (U ⧸ N), W.Normal ∧
        MarkedC4.ActualNormalFMarkedPeel.commutatorLog W +
          MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 8 ∧
        MarkedC4.ActualNormalFMarkedPeel.centralLog W ≤ 4 := by
    have hp := normalF_unit_packet_of_actual_product_bound (⊤ : Subgroup (U ⧸ N)) 8 4
      (by simpa only [MarkedC4.RDTNormalFInterface.targetCommutator,
        MarkedC4.RDTNormalFInterface.targetCentralizer,Subgroup.coe_top,
        Subgroup.centralizer_univ] using! (Nat.mul_le_mul hderived hcenter).trans hprod)
      (by simpa only [MarkedC4.RDTNormalFInterface.targetCentralizer,
        Subgroup.coe_top,Subgroup.centralizer_univ] using! hcenter.trans hzc)
    exact ⟨⊤,inferInstance,hp.1,hp.2⟩
  by_cases hN : N ≤ F.top.ker
  · by_cases hzero : i = 0
    · subst i
      exact F.top31_kernel45_zero_axis_unit hH hK N hN haxis
    by_cases hone : i = 5
    · subst i
      exact F.top31_kernel45_constant_axis_unit hH hK N hN haxis
    have hz : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^(insideExponent i) := by
      apply F.center_card_le_of_joint_axis N (insideExponent i)
      simp only [if_pos hN,one_mul]
      rw [F.shared_fixed_axis_card BinaryEightTop31CoordinateAction.rho e he N chart45.space hK.symm,
        F.shared_central_top_axis_card BinaryEightTop31CoordinateAction.rho e he N chart45.space hK.symm,
        haxis]
      exact inside_capacity i
    exact finish _ _ hd hz (inside_cost i hzero hone).1 (inside_cost i hzero hone).2
  · by_cases hlarge : 5 ≤ (axes i).1
    · have hbig : 32 ≤ Nat.card (F.ambientAxis N) := by
        rw [haxis,(axes i).2.card]
        exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hlarge
      have hNcard := two_mul_inf_card_le_of_not_le F.top.ker N hN
      rw [← F.axis_card_eq_kernel_intersection N] at hNcard
      have hdsmall : Nat.card (commutator (U ⧸ N)) ≤ 4 := by nlinarith
      have hz := CentralIndexFourDerivedBound.center_card_le_sixteen_of_small_derived (hU.to_quotient N) hdsmall hAbQ hnonab
      exact finish 4 16 hdsmall hz (by norm_num) (by norm_num)
    · have hz : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^(outsideExponent i) := by
        apply F.center_card_le_of_joint_axis N (outsideExponent i)
        simp only [if_neg hN]
        rw [F.shared_fixed_axis_card BinaryEightTop31CoordinateAction.rho e he N chart45.space hK.symm,
          F.shared_top_axis_card BinaryEightTop31CoordinateAction.rho e he N chart45.space hK.symm,haxis]
        exact outside_capacity i
      exact finish _ _ hd hz (outside_cost i (by omega)).1 (outside_cost i (by omega)).2
end SymmetricSubgroupAsymptotics.BinaryPairFrame

end

end
