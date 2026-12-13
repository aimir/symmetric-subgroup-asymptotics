import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.CoprimeExtraspecialFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.SectionIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.J2NumericalData315
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.J2OriginalNativeEquivalence
import CFSG.ClassicalInvolution.SmallCases.Sporadic.J2
import Certificates.Kernel.SchreierFam.J2UN

/-! J2: the subgroup `2^(1+4) : 5` gives index at least 32. The subgroup and its normalizer are AxiomMath's
checked chains on 315 points; `structure_facts` repeats the proof of `J2Proof.cent2A_structure` for the named
subgroup, which that theorem only asserts to exist. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataJankoTwo
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor
open CFSG.Certificates CFSG.Certificates.Native CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.ComponentClassification.J2Cover CFSG.Sporadic.RuSchreier CFSG.ClassicalInvolution.J2Data
  CFSG.ClassicalInvolution CFSG.ClassicalInvolution.J2Proof

theorem budget : Budget 32 ((604800 / 32 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem structure_facts : uChain.originalSubgroup ≤ cent2AChain.originalSubgroup ∧
    cent2AChain.originalSubgroup ≤ Subgroup.normalizer (uChain.originalSubgroup : Set (Equiv.Perm (Fin 315))) ∧
    cent2AChain.originalSubgroup ⊓ Subgroup.centralizer (uChain.originalSubgroup : Set (Equiv.Perm (Fin 315))) ≤
      uChain.originalSubgroup := by
  obtain ⟨hin, hnorm, hall⟩ := cent2A_structure_check
  have hUgen : ∀ i < 4, Rep 315 uStrong[i]! (permOfArr 315 uStrong[i]!) := fun i hi =>
    rep_permOfArr_of_chainOK uChain_ok (by rw [uStrong_size]; exact hi)
  have hKgen : ∀ i < 2, Rep 315 cent2AStrong[i]! (permOfArr 315 cent2AStrong[i]!) := fun i hi =>
    rep_permOfArr_of_chainOK cent2A_ok (by
      have : cent2AStrong.size = 5 := rfl
      omega)
  have hKinv : ∀ i < 2, Rep 315 (invCand 315 cent2AStrong[i]!) (permOfArr 315 cent2AStrong[i]!)⁻¹ :=
    fun i hi => rep_inv_of_chainOK cent2A_ok (by
      have : cent2AStrong.size = 5 := rfl
      omega)
  have hmemU : ∀ {t : Array ℕ} {g : Equiv.Perm (Fin 315)}, Rep 315 t g →
      (siftA 315 uLevels uBase 0 t = true ↔ g ∈ uChain.originalSubgroup) := fun {t g} h =>
    ofArrays_mem_iff (by norm_num) uChain_ok h
  have hmemK : ∀ {t : Array ℕ} {g : Equiv.Perm (Fin 315)}, Rep 315 t g →
      (siftA 315 cent2ALevels cent2ABase 0 t = true ↔ g ∈ cent2AChain.originalSubgroup) :=
    fun {t g} h => ofArrays_mem_iff (by norm_num) cent2A_ok h
  have hUc : uChain.originalSubgroup =
      Subgroup.closure {g | ∃ i < 4, permOfArr 315 uStrong[i]! = g} := ofArrays_originalSubgroup
  refine ⟨?_, ?_, ?_⟩
  · rw [hUc, Subgroup.closure_le]
    rintro g ⟨i, hi, rfl⟩
    have := (hmemK (hUgen i hi)).1 (hin i hi)
    exact this
  · rw [cent2AChain, ofArrays_originalSubgroup, hUc]
    refine closure_le_normalizer_closure _ _ ?_
    rintro _ ⟨k, hk, rfl⟩ _ ⟨i, hi, rfl⟩
    have := (hmemU (rep_conjA (hKgen k hk) (hKinv k hk) (hUgen i hi))).1 (hnorm k hk i hi)
    rwa [hUc] at this
  · rintro g ⟨hgK, hgC⟩
    have hP : ∀ g ∈ cent2AChain.originalSubgroup,
        (∀ i < 4, g * permOfArr 315 uStrong[i]! = permOfArr 315 uStrong[i]! * g) →
          g ∈ uChain.originalSubgroup := by
      refine chain_forall_of_all3 (ofArrays_chainArrays cent2A_ok) (by norm_num) cent2A_ok
        (by show 3 ≤ 3; exact le_rfl) (fun i hi hi' => by
          have : i < 3 := hi'
          omega) ?_ hall
      intro t g ht hp hcomm
      simp only [selfCentTest, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false] at hp
      rcases hp with hp | hp
      · exfalso
        obtain ⟨i, hi, hne⟩ := hp
        have hi4 : i < 4 := List.mem_range.1 hi
        have := hcomm i hi4
        have hc : commA t uStrong[i]! = true := by
          unfold commA
          exact (eqA_iff (rep_compA ht (hUgen i hi4)) (rep_compA (hUgen i hi4) ht)).2 this
        rw [hc] at hne
        exact absurd hne (by simp)
      · exact (hmemU ht).1 hp
    refine hP g hgK fun i hi => ?_
    have := Subgroup.mem_centralizer_iff.1 hgC (permOfArr 315 uStrong[i]!) (by
      rw [uChain, ofArrays_originalSubgroup]
      exact Subgroup.subset_closure ⟨i, hi, rfl⟩)
    exact this.symm

private theorem card_K : Nat.card cent2AChain.originalSubgroup = 1920 := by
  rw [cent2AChain, ofArrays_card (by norm_num) cent2A_ok]
  exact (congrArg List.prod cent2A_check.2.1).trans (by norm_num)

private theorem K_le : cent2AChain.originalSubgroup ≤ P := by
  obtain ⟨-, -, -, -, h⟩ := inner_classes
  rw [← h]
  exact inf_le_left

open CertificateChecks.KernelSchreierFam in
set_option maxRecDepth 400000 in
private theorem packed : ∃ i < 4, ∃ j < 4,
    (CFSG.KS.Raw.unpack 315 9 (JU.S i))[(CFSG.KS.Raw.unpack 315 9 (JU.S j))[0]!]! ≠
      (CFSG.KS.Raw.unpack 315 9 (JU.S j))[(CFSG.KS.Raw.unpack 315 9 (JU.S i))[0]!]! := by
  decide +kernel

private theorem noncomm : ∃ a ∈ uChain.originalSubgroup, ∃ b ∈ uChain.originalSubgroup, a * b ≠ b * a := by
  obtain ⟨i, hi, j, hj, h⟩ := packed
  rw [← CertificateChecks.KernelSchreierFam.J2.uS i hi, ← CertificateChecks.KernelSchreierFam.J2.uS j hj] at h
  have hgen : ∀ i < 4, Rep 315 uStrong[i]! (permOfArr 315 uStrong[i]!) := fun i hi =>
    rep_permOfArr_of_chainOK uChain_ok (by rw [uStrong_size]; exact hi)
  have hmem : ∀ i < 4, permOfArr 315 uStrong[i]! ∈ uChain.originalSubgroup := fun i hi => by
    rw [uChain, ofArrays_originalSubgroup]
    exact Subgroup.subset_closure ⟨i, hi, rfl⟩
  refine ⟨_, hmem i hi, _, hmem j hj, fun hab => h ?_⟩
  have h0 := congrArg (fun g : Equiv.Perm (Fin 315) => (g 0 : ℕ)) hab
  simp only [Equiv.Perm.mul_apply] at h0
  rw [← hgen i hi, ← hgen j hj, ← hgen j hj, ← hgen i hi] at h0
  exact h0

private theorem floorPerm [IsSimpleGroup P] : Floor P 32 := by
  obtain ⟨hUK, hnorm, hcent⟩ := structure_facts
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := cent2AChain.originalSubgroup) 5 (by rw [card_K]; decide)
  have hto : orderOf (t : Equiv.Perm (Fin 315)) = 5 := by rw [Subgroup.orderOf_coe, ht]
  have htU : (t : Equiv.Perm (Fin 315)) ∉ uChain.originalSubgroup := by
    intro h
    have h1 : orderOf (⟨t, h⟩ : uChain.originalSubgroup) ∣ 32 := card_uChain ▸ orderOf_dvd_natCard _
    rw [← Subgroup.orderOf_coe, hto] at h1
    exact absurd h1 (by decide)
  have hUP : uChain.originalSubgroup ≤ P := hUK.trans K_le
  obtain ⟨a, ha, b, hb, hab⟩ := noncomm
  refine CoprimeExtraspecialFloor.floor (uChain.originalSubgroup.subgroupOf P) (t := ⟨t, K_le t.2⟩) (p := 2) (n := 2)
    (r := 5) (k := 1) Nat.prime_two Nat.prime_five (by decide) CoprimeExtraspecialFloor.order_two_five ?_ ?_ ?_ ?_ ?_
    (by decide) (by decide)
  · rw [pow_one]; exact Subtype.ext (by rw [← hto]; exact pow_orderOf_eq_one _)
  · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUP).toEquiv, card_uChain]; norm_num
  · rw [Subgroup.mem_normalizer_iff]
    intro x
    exact Subgroup.mem_normalizer_iff.mp (hnorm t.2) x
  · by_contra hcon
    push Not at hcon
    refine htU (hcent ⟨t.2, Subgroup.mem_centralizer_iff.mpr fun u hu => ?_⟩)
    exact congrArg Subtype.val (hcon ⟨u, hUP hu⟩ (Subgroup.mem_subgroupOf.mpr hu))
  · exact ⟨⟨a, hUP ha⟩, Subgroup.mem_subgroupOf.mpr ha, ⟨b, hUP hb⟩, Subgroup.mem_subgroupOf.mpr hb,
      fun h => hab (congrArg Subtype.val h)⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.J2 = 604800 :=
  (Nat.card_congr nativeEquivP.toEquiv).trans card_P

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.J2) ≤ 2 :=
  J2NumericalData315.outer_card_le_two

private theorem floor_of_equiv {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (e : P ≃* G) : Floor G 32 := by
  have : Nontrivial P := e.toEquiv.nontrivial
  have : IsSimpleGroup P := IsSimpleGroup.isSimpleGroup_of_surjective e.symm.toMonoidHom e.symm.surjective
  exact SectionIndexFloor.floor_of_injective floorPerm e.toMonoidHom e.injective

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.J2) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.J2 inferInstance inferInstance
    inferInstance inferInstance hn e 604800 2 32 nativeCard nativeOuter (floor_of_equiv (e.trans nativeEquivP).symm)
    (by decide) budget (by decide)

theorem j2 [Finite CFSG.Models.Presentations.J2.Model] [IsSimpleGroup CFSG.Models.Presentations.J2.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.J2.Model) : BoundedData CFSG.Models.Presentations.J2.Model :=
  of_native hn J2OriginalNativeEquivalence.oldEquivNative

end SymmetricSubgroupAsymptotics.BoundedDataJankoTwo
