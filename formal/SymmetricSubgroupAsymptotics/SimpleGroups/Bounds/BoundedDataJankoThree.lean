import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.CoprimeExtraspecialFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.SectionIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoThreeNumericalData6156
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoThreeOriginalNativeEquivalence
import CFSG.ClassicalInvolution.SmallCases.Sporadic.J3
import Certificates.Kernel.Sporadic.J3C.GlueU

/-! J3: the subgroup `2^(1+4) : 5` and the prime 19 give index at least 38. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataJankoThree
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor Subgroup
open CFSG.ClassicalInvolution CertificateChecks.KernelSpor

theorem budget : Budget 38 ((50232960 / 38 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

set_option maxRecDepth 400000 in
private theorem values : ∃ i < 4, ∃ j < 4, Nat.beq (J3C.UL i (J3C.UL j 0)) (J3C.UL j (J3C.UL i 0)) = false := by
  decide +kernel

private theorem noncomm : ∃ a ∈ J3Groups.U, ∃ b ∈ J3Groups.U, a * b ≠ b * a := by
  obtain ⟨i, hi, j, hj, h⟩ := values
  refine ⟨J3CGlue.υ i, J3CGlue.υU i hi, J3CGlue.υ j, J3CGlue.υU j hj, fun hab => ?_⟩
  have h0 : (0 : ℕ) < 20520 := by decide
  have h1 := congrArg (fun g => CFSG.KS.PC.actN g 0) hab
  simp only [CFSG.KS.PC.actN_mul] at h1
  rw [J3CGlue.actU j hj 0 h0, J3CGlue.actU i hi 0 h0] at h1
  rw [J3CGlue.actU i hi _ (by rw [← J3CGlue.actU j hj 0 h0]; exact CFSG.KS.PC.actN_lt _ h0),
    J3CGlue.actU j hj _ (by rw [← J3CGlue.actU i hi 0 h0]; exact CFSG.KS.PC.actN_lt _ h0)] at h1
  rw [h1, Nat.beq_refl] at h
  exact absurd h (by decide)

private theorem K_le : J3Groups.K ≤ J3Proof.P3 := J3Proof.kChain_eq ▸ J3Proof.kChain_le_P3

private theorem floorPerm [IsSimpleGroup J3Proof.P3] : Floor J3Proof.P3 32 := by
  obtain ⟨hnorm, hcard, hcent⟩ := J3Proof.u_check
  have hUK : J3Groups.U ≤ J3Groups.K := J3CGlue.uK
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := J3Groups.K) 5 (by rw [J3Proof.cent_check.1]; decide)
  have hto : orderOf (t : Equiv.Perm (Fin 20520)) = 5 := by rw [orderOf_coe, ht]
  have htU : (t : Equiv.Perm (Fin 20520)) ∉ J3Groups.U := by
    intro h
    have h1 : orderOf (⟨t, h⟩ : J3Groups.U) ∣ 32 := hcard ▸ orderOf_dvd_natCard _
    rw [← orderOf_coe, hto] at h1
    exact absurd h1 (by decide)
  have hUP : J3Groups.U ≤ J3Proof.P3 := hUK.trans K_le
  obtain ⟨a, ha, b, hb, hab⟩ := noncomm
  refine CoprimeExtraspecialFloor.floor (J3Groups.U.subgroupOf J3Proof.P3) (t := ⟨t, K_le t.2⟩) (p := 2) (n := 2) (r := 5) (k := 1)
    Nat.prime_two Nat.prime_five (by decide) CoprimeExtraspecialFloor.order_two_five ?_ ?_ ?_ ?_ ?_ (by decide) (by decide)
  · rw [pow_one]; exact Subtype.ext (by rw [← hto]; exact pow_orderOf_eq_one _)
  · rw [Nat.card_congr (subgroupOfEquivOfLe hUP).toEquiv, hcard]; norm_num
  · rw [mem_normalizer_iff]
    intro x
    exact mem_normalizer_iff.mp (hnorm t.2) x
  · by_contra hcon
    push Not at hcon
    refine htU (hcent t t.2 fun u hu => ?_)
    exact (congrArg Subtype.val (hcon ⟨u, hUP hu⟩ (mem_subgroupOf.mpr hu))).symm
  · exact ⟨⟨a, hUP ha⟩, mem_subgroupOf.mpr ha, ⟨b, hUP hb⟩, mem_subgroupOf.mpr hb, fun h => hab (congrArg Subtype.val h)⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.J3 = 50232960 := CFSG.Sporadic.J3.card_J3

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.J3) ≤ 2 :=
  JankoThreeNumericalData6156.outer_card_le_two

theorem floor_of_hom {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (e : J3Proof.P3 ≃* G)
    (h : Nat.card G = 50232960) : Floor G 38 := by
  have : Nontrivial J3Proof.P3 := e.toEquiv.nontrivial
  have : IsSimpleGroup J3Proof.P3 := IsSimpleGroup.isSimpleGroup_of_surjective e.symm.toMonoidHom e.symm.surjective
  have h1 : Floor G 32 := SectionIndexFloor.floor_of_injective floorPerm e.toMonoidHom e.injective
  exact (h1.mono (by decide : 21 ≤ _)).double (p := 19) (by norm_num) (by rw [h]; decide) (by decide) (by rw [h]; decide)

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.J3) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.J3 inferInstance inferInstance
    inferInstance inferInstance hn e 50232960 2 38
    nativeCard nativeOuter (floor_of_hom (e.trans J3Proof.nativeEquivP3).symm ((Nat.card_congr e.toEquiv).trans nativeCard))
    (by decide) budget (by decide)

theorem j3 [Finite CFSG.Models.Presentations.J3.Model] [IsSimpleGroup CFSG.Models.Presentations.J3.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.J3.Model) : BoundedData CFSG.Models.Presentations.J3.Model :=
  of_native hn JankoThreeOriginalNativeEquivalence.equiv

end SymmetricSubgroupAsymptotics.BoundedDataJankoThree
