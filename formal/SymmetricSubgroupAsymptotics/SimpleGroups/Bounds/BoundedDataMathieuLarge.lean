import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.MultiplyTransitiveCentralizer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.OddIndexAlternating
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.MathieuTwentyTwoActualPermutationChartEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwentyThreeTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwentyFourTauCetiPresentationEquiv
import CFSG.Sporadic.Bridge.M23Surj
import CFSG.Sporadic.Bridge.M24Surj
import CFSG.Sporadic.Schreier.MathieuOddCoreM22
import CFSG.Sporadic.Schreier.MathieuOddCoreM23
import CFSG.Sporadic.Schreier.MathieuOddCoreM24

/-! M22, M23 and M24: the class number is at most `|P| + max |C(y)|`, with `P` a Sylow 2-subgroup and `y` of odd prime order.
Stabilizers of three points (M22), four and five points (M23), five and six points (M24) have at most 48, 48, 16, 48
and 16 elements. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataMathieuLarge
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor MultiplyTransitiveCentralizer
  CFSG.Blueprint CFSG.Sporadic.Mathieu CFSG.Sporadic.Mathieu.Native CFSG.Sporadic.Schreier MulAction
  CFSG.ComponentClassification.OuterAutomorphisms

theorem outer_card_le {G : Type} [Group G] [Finite G] (hZ : Subgroup.center G = ⊥) {c : ℕ}
    (h : Nat.card (MulAut G) ≤ c * Nat.card G) : Nat.card (Outer G) ≤ c := by
  have hinj : Function.Injective (MulAut.conj : G →* MulAut G) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have : g ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun x => by
      have h1 := DFunLike.congr_fun hg x
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h1
      exact h1.symm
    rwa [hZ, Subgroup.mem_bot] at this
  have h1 : Nat.card (inner G) = Nat.card G := (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  have h2 := Subgroup.card_mul_index (inner G)
  rw [h1] at h2
  have h3 : (inner G).index ≤ c := Nat.le_of_mul_le_mul_left
    (h2.trans_le (h.trans_eq (Nat.mul_comm _ _))) Nat.card_pos
  exact h3

theorem sylow_le {G : Type} [Group G] [Finite G] {N e : ℕ} (hN : Nat.card G = N) (he : ¬2 ^ (e + 1) ∣ N) (P : Sylow 2 G) :
    Nat.card P ≤ 2 ^ e := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  rw [hk]
  refine Nat.pow_le_pow_right (by decide) ?_
  by_contra hlt
  push Not at hlt
  exact he ((pow_dvd_pow 2 hlt).trans (hN ▸ hk ▸ (P : Subgroup G).card_subgroup_dvd_card))

section Perm
variable {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))

/-- A primitive group that does not contain the alternating group: elements of order three move at least six points. -/
theorem card_centralizer_three (hP : IsPreprimitive G (Fin n)) (hn : 2 ≤ n) (hlt : 2 * Nat.card G < n.factorial) {M : ℕ}
    (hM : Small G (Fin n) 6 M) {y : G} (hy : orderOf y = 3) : Nat.card (Subgroup.centralizer {y}) ≤ n * ((n - 3) * M) := by
  have hy3 : y ^ 3 = 1 := hy ▸ pow_orderOf_eq_one y
  have hy1 : y ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hy
    exact absurd hy (by decide)
  obtain ⟨a, ha⟩ := exists_moved (X := Fin n) hy1
  by_cases h : ∃ a', y • a' ≠ a' ∧ ∀ i < 3, a' ≠ y ^ i • a
  · obtain ⟨a', h1, h2⟩ := h
    have := card_centralizer_le_three hM hy3 ha h1 h2
    rwa [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at this
  · exfalso
    push Not at h
    have hi := powers_injective Nat.prime_three hy3 le_rfl ha
    have hsupp : (y : Equiv.Perm (Fin n)).support = Finset.univ.image fun i : Fin 3 => y ^ (i : ℕ) • a := by
      ext x
      rw [Equiv.Perm.mem_support, Finset.mem_image]
      constructor
      · intro hx
        obtain ⟨i, hi3, hxi⟩ := h x hx
        exact ⟨⟨i, hi3⟩, Finset.mem_univ _, hxi.symm⟩
      · rintro ⟨i, -, rfl⟩ hx
        apply ha
        have h1 : y • y ^ (i : ℕ) • a = y ^ (i : ℕ) • a := hx
        rw [← mul_smul, ← pow_succ', pow_succ, mul_smul] at h1
        exact smul_left_cancel _ h1
    have h3 : (y : Equiv.Perm (Fin n)).IsThreeCycle := by
      rw [← card_support_eq_three_iff, hsupp, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    have hle := Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hP h3 y.2
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    have hA : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
      rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
    have := Subgroup.card_le_of_le hle
    omega

end Perm

/-- A group is `k`-transitive if the stabilizer of some `k` points is as small as possible. -/
theorem transitive_of_card {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] {k : ℕ} (x : Fin k ↪ X)
    (h : (Nat.card X).descFactorial k * Nat.card (stabilizer G x) ≤ Nat.card G) : IsMultiplyPretransitive G X k := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have h2 : Nat.card (Fin k ↪ X) = (Nat.card X).descFactorial k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, Nat.card_eq_fintype_card]
  have h1 := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
  rw [Nat.card_prod] at h1
  have h3 : Nat.card (Fin k ↪ X) ≤ (orbit G x).ncard := by
    rw [h2, ← Nat.card_coe_set_eq]
    exact Nat.le_of_mul_le_mul_right (h.trans_eq h1.symm) Nat.card_pos
  have h4 : orbit G x = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
    rwa [Set.ncard_univ]
  exact (isPretransitive_iff_orbit_eq_univ x).mpr h4

/-- The stabilizer of the first `m` base points of a checked chain. -/
theorem card_fix_le {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {D : Data} {a b : G} (H : Hyp G D a b) {m : ℕ}
    (hm : m ≤ D.base.size) (K : Subgroup G)
    (hK : ∀ g ∈ K, ∀ i < m, CFSG.Sporadic.Th.idx n g D.base[i]! = D.base[i]!) :
    Nat.card K ≤ ∏ l ∈ Finset.Ico m D.base.size, D.sizes.getD l 0 := by
  have hF := checkFacts H.cert
  have hC := CFSG.Sporadic.Mathieu.chain H
  have hle : ∀ i ≤ m, K ≤ lvl D a b i := by
    intro i
    induction i with
    | zero => intro _; rw [lvl_zero H]; exact le_top
    | succ i ih =>
      intro hi g hg
      exact (hC.2.1 i (by omega) g (ih (by omega) hg)).mp (hK g hg i (by omega))
  refine (Subgroup.card_le_of_le (hle m le_rfl)).trans_eq ((hC.2.2 m hm).trans (Finset.prod_congr rfl fun l hl => ?_))
  have htrees : (trees n D).size = D.base.size := (CFSG.Perm.chainOK_parts hF.chain).2.2.1
  have hl' : l < (trees n D).size := by rw [htrees]; exact (Finset.mem_Ico.mp hl).2
  have h1 : l < (CFSG.Perm.Native.orbitSizes (trees n D)).length := by
    rw [CFSG.Perm.Native.orbitSizes, List.length_map, Array.length_toList]; exact hl'
  rw [← hF.sizes, List.getD_eq_getElem _ _ h1]
  simp only [CFSG.Perm.Native.orbitSizes, List.getElem_map, Array.getElem_toList]
  rw [getElem!_pos (trees n D) l hl']

theorem boundedData {G : Type} [Group G] [Finite G] {b o B : ℕ} (hb : 5 ≤ b) (hf : Floor G b)
    (hk : Nat.card (ConjClasses G) ≤ B) (ho : Nat.card (Outer G) ≤ o) (hB : Budget b (B * o)) (hsq : b ^ 2 < Nat.card G) :
    BoundedData G := ⟨b, B * o, hb, hf, Nat.mul_le_mul hk ho, hB, hsq⟩

/-! ### M22 -/

theorem m22_transitive : IsMultiplyPretransitive NativeSporadic.M22 (Fin 22) 3 := by
  let x : Fin 3 ↪ Fin 22 := ⟨![0, 1, 2], by decide⟩
  refine transitive_of_card x ?_
  have h := card_fix_le m22_hyp (m := 3) (by decide) (stabilizer NativeSporadic.M22 x) fun g hg i hi => by
    have hx : ∀ j : Fin 3, (g : Equiv.Perm (Fin 22)) (x j) = x j := fun j => DFunLike.congr_fun hg j
    interval_cases i
    · exact (CFSG.Sporadic.Th.idx_of_lt g (by decide : 0 < 22)).trans (congrArg Fin.val (hx 0))
    · exact (CFSG.Sporadic.Th.idx_of_lt g (by decide : 1 < 22)).trans (congrArg Fin.val (hx 1))
    · exact (CFSG.Sporadic.Th.idx_of_lt g (by decide : 2 < 22)).trans (congrArg Fin.val (hx 2))
  rw [card_M22, Nat.card_eq_fintype_card (α := Fin 22), Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ h).trans (by decide)

theorem m22_classes : Nat.card (ConjClasses NativeSporadic.M22) ≤ 1184 := by
  have hS : Small NativeSporadic.M22 (Fin 22) 3 48 :=
    small_of_transitive m22_transitive
      (by rw [card_M22, Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
  obtain ⟨P⟩ : Nonempty (Sylow 2 NativeSporadic.M22) := inferInstance
  refine (ClassNumberCentralizerBound.card_conjClasses_le Nat.prime_two P (M := 1056) fun q hq hq2 y hy => ?_).trans
    (Nat.add_le_add_right (sylow_le (e := 7) card_M22 (by decide) P) 1056)
  have h := card_centralizer_le hS hq (by have := hq.two_le; omega) hy
  rw [Nat.card_eq_fintype_card (α := Fin 22), Fintype.card_fin] at h
  exact h

theorem m22_floor {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (hc : Nat.card G = 443520) : Floor G 22 := by
  have h11 : Floor G 11 := floor_prime (by decide) (by rw [hc]; decide)
  have h12 : Floor G 12 := floor_of_coatom fun K hK => by
    have h1 := h11 K hK.1
    have h2 := OddIndexAlternating.index_ne hn (p := 7) (m := 11) (i := 45) (by decide) (by rw [hc]; decide) (by decide)
      (by decide) (by decide) (by decide) (by rw [hc]; decide) K hK
    omega
  have h13 : Floor G 13 := floor_of_coatom fun K hK => by
    have h1 := h12 K hK.1
    by_contra h2
    have h3 : K.index = 12 := by omega
    have h4 := descFactorial_dvd (p := 7) (by decide) (by rw [hc]; decide) K hK (by omega) (by omega)
    rw [h3, hc] at h4
    exact absurd h4 (by decide)
  exact Floor.double h13 (p := 11) (by decide) (by rw [hc]; decide) (by decide) (by rw [hc]; decide)

theorem m22_native : BoundedData NativeSporadic.M22 := by
  have : IsSimpleGroup NativeSporadic.M22 := fam_m22_simplicity.2.2
  have hn : ¬IsMulCommutative NativeSporadic.M22 := fun h => m22_gens_not_comm (h.is_comm.comm _ _)
  refine boundedData (b := 22) (B := 1184) (o := 2) (by decide) (m22_floor hn card_M22) m22_classes
    (outer_card_le m22_center_eq_bot' m22_mulAut_card) ?_ (by rw [card_M22]; decide)
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem m22 [Finite CFSG.Models.Mathieu22] : BoundedData CFSG.Models.Mathieu22 :=
  m22_native.congr MathieuTwentyTwoActualPermutationChartEquivalence.nativeEquivOld.symm

/-! ### M24 -/

def m24Three : NativeSporadic.M24 := m24b * m24a * m24b * m24a * m24b⁻¹
def m24Three' : NativeSporadic.M24 := m24a * m24b * m24a * m24b * m24a * m24b * m24a * m24b⁻¹ * m24a * m24b * m24a * m24b * m24a * m24b * m24a * m24b⁻¹ * m24a * m24b * m24a * m24b * m24a * m24b * m24a * m24b⁻¹ * m24a * m24b * m24a

def m24Base : Fin 5 ↪ Fin 24 := ⟨![2, 9, 13, 20, 22], by decide⟩

theorem m24_transitive : IsMultiplyPretransitive NativeSporadic.M24 (Fin 24) 5 := by
  let x : Fin 5 ↪ Fin 24 := ⟨![0, 1, 2, 3, 4], by decide⟩
  refine transitive_of_card x ?_
  have h := card_fix_le m24_hyp (m := 5) (by decide) (stabilizer NativeSporadic.M24 x) fun g hg i hi => by
    have hx : ∀ j : Fin 5, (g : Equiv.Perm (Fin 24)) (x j) = x j := fun j => DFunLike.congr_fun hg j
    interval_cases i
    · exact (CFSG.Sporadic.Th.idx_of_lt g (by decide : 0 < 24)).trans (congrArg Fin.val (hx 0))
    · exact (CFSG.Sporadic.Th.idx_of_lt g (by decide : 1 < 24)).trans (congrArg Fin.val (hx 1))
    · exact (CFSG.Sporadic.Th.idx_of_lt g (by decide : 2 < 24)).trans (congrArg Fin.val (hx 2))
    · exact (CFSG.Sporadic.Th.idx_of_lt g (by decide : 3 < 24)).trans (congrArg Fin.val (hx 3))
    · exact (CFSG.Sporadic.Th.idx_of_lt g (by decide : 4 < 24)).trans (congrArg Fin.val (hx 4))
  rw [card_M24, Nat.card_eq_fintype_card (α := Fin 24), Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ h).trans (by decide)

theorem m24_three_facts : (m24Three : Equiv.Perm (Fin 24)) ^ 3 = 1 ∧ (m24Three' : Equiv.Perm (Fin 24)) ^ 3 = 1 ∧
    (∀ i, (m24Three : Equiv.Perm (Fin 24)) (m24Base i) = m24Base i) ∧
    (∀ i, (m24Three' : Equiv.Perm (Fin 24)) (m24Base i) = m24Base i) ∧
    ∀ p : Fin 24, (∃ i, m24Base i = p) ∨ (m24Three : Equiv.Perm (Fin 24)) p ≠ p ∨ (m24Three' : Equiv.Perm (Fin 24)) p ≠ p := by
  decide +kernel

theorem m24_classes : Nat.card (ConjClasses NativeSporadic.M24) ≤ 9088 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := m24_three_facts
  have hS5 : Small NativeSporadic.M24 (Fin 24) 5 48 := small_of_transitive m24_transitive
    (by rw [card_M24, Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
  have hS6 : Small NativeSporadic.M24 (Fin 24) 6 16 := small_succ_of_three m24_transitive
    (by rw [card_M24, Nat.card_eq_fintype_card, Fintype.card_fin]; decide) m24Base fun p hp => by
      rcases h5 p with h | h | h
      · exact absurd h hp
      · exact ⟨m24Three, Subtype.ext h1, h3, h⟩
      · exact ⟨m24Three', Subtype.ext h2, h4, h⟩
  have hprim : IsPreprimitive NativeSporadic.M24 (Fin 24) :=
    isPreprimitive_of_is_two_pretransitive (isMultiplyPretransitive_two m24_hyp (by decide) (by decide))
  obtain ⟨P⟩ : Nonempty (Sylow 2 NativeSporadic.M24) := inferInstance
  refine (ClassNumberCentralizerBound.card_conjClasses_le Nat.prime_two P (M := 8064) fun q hq hq2 y hy => ?_).trans
    (Nat.add_le_add_right (sylow_le (e := 10) card_M24 (by decide) P) 8064)
  by_cases hq3 : q = 3
  · subst hq3
    exact card_centralizer_three _ hprim (by decide) (by rw [card_M24]; decide) hS6 hy
  · have hq5 : 5 ≤ q := by
      have := hq.two_le
      by_contra hlt
      have h4 : q = 4 := by omega
      subst h4
      exact absurd hq (by decide)
    have h := card_centralizer_le hS5 hq hq5 hy
    rw [Nat.card_eq_fintype_card (α := Fin 24), Fintype.card_fin] at h
    exact h.trans (by decide)

theorem m24_native : BoundedData NativeSporadic.M24 := by
  have : IsSimpleGroup NativeSporadic.M24 := fam_m24_simplicity.2.2
  refine boundedData (b := 23) (B := 9088) (o := 1) (by decide)
    (floor_prime (by decide) (by rw [card_M24]; decide)) m24_classes
    (outer_card_le m24_center_eq_bot' (m24_mulAut_card.trans_eq (one_mul _).symm)) ?_ (by rw [card_M24]; decide)
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem m24 [Finite CFSG.Models.Presentations.M24.Model] : BoundedData CFSG.Models.Presentations.M24.Model := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M24.nonempty_mulEquiv
  exact m24_native.congr (CFSGMathieuTwentyFourTauCetiPresentationEquiv.oldEquivTauCeti.trans e.symm)

/-! ### M23 -/

abbrev G23 := CFSG.M23.M23Group.M23Gen

def m23a : G23 := ⟨CFSG.M23.M23Group.a, Subgroup.subset_closure (Set.mem_insert _ _)⟩
def m23b : G23 := ⟨CFSG.M23.M23Group.b, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

def m23Three : G23 := m23b * m23a * m23b * m23a * m23b * m23b * m23a * m23b * m23a * m23b⁻¹
def m23Three' : G23 := m23b⁻¹ * m23a * m23b * m23a * m23b * m23b * m23a * m23b * m23a * m23b

def m23Base : Fin 4 ↪ Fin 23 := ⟨![0, 6, 10, 12], by decide⟩

theorem m23_three_facts : (m23Three : Equiv.Perm (Fin 23)) ^ 3 = 1 ∧ (m23Three' : Equiv.Perm (Fin 23)) ^ 3 = 1 ∧
    (∀ i, (m23Three : Equiv.Perm (Fin 23)) (m23Base i) = m23Base i) ∧
    (∀ i, (m23Three' : Equiv.Perm (Fin 23)) (m23Base i) = m23Base i) ∧
    ∀ p : Fin 23, (∃ i, m23Base i = p) ∨ (m23Three : Equiv.Perm (Fin 23)) p ≠ p ∨ (m23Three' : Equiv.Perm (Fin 23)) p ≠ p := by
  decide +kernel

theorem card_G23 : Nat.card G23 = 10200960 :=
  Nat.card_eq_fintype_card.trans CFSG.M23.M23Group.card_M23

theorem m23_classes : Nat.card (ConjClasses G23) ≤ 7488 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := m23_three_facts
  have ht : IsMultiplyPretransitive G23 (Fin 23) 4 := CFSG.M23.M23Group.four_pretransitive
  have hS4 : Small G23 (Fin 23) 4 48 := small_of_transitive ht
    (by rw [card_G23, Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
  have hS6 : Small G23 (Fin 23) 6 16 := Small.succ (small_succ_of_three ht
    (by rw [card_G23, Nat.card_eq_fintype_card, Fintype.card_fin]; decide) m23Base fun p hp => by
      rcases h5 p with h | h | h
      · exact absurd h hp
      · exact ⟨m23Three, Subtype.ext h1, h3, h⟩
      · exact ⟨m23Three', Subtype.ext h2, h4, h⟩)
  have hprim : IsPreprimitive G23 (Fin 23) := by
    letI : IsMultiplyPretransitive G23 (Fin 23) 4 := ht
    exact isPreprimitive_of_is_two_pretransitive (isMultiplyPretransitive_of_le (n := 4) (by decide) (by simp))
  obtain ⟨P⟩ : Nonempty (Sylow 2 G23) := inferInstance
  refine (ClassNumberCentralizerBound.card_conjClasses_le Nat.prime_two P (M := 7360) fun q hq hq2 y hy => ?_).trans
    (Nat.add_le_add_right (sylow_le (e := 7) card_G23 (by decide) P) 7360)
  by_cases hq3 : q = 3
  · subst hq3
    exact card_centralizer_three _ hprim (by decide) (by rw [card_G23]; decide) hS6 hy
  · have hq4 : 4 ≤ q := by have := hq.two_le; omega
    have h := card_centralizer_le hS4 hq hq4 hy
    rw [Nat.card_eq_fintype_card (α := Fin 23), Fintype.card_fin] at h
    exact h.trans (by decide)

theorem m23_native : BoundedData NativeSporadic.M23 := by
  have : IsSimpleGroup NativeSporadic.M23 := fam_m23_simplicity.2.2
  have hc : Nat.card NativeSporadic.M23 = 10200960 := by rw [nativeM23_eq]; exact card_G23
  refine boundedData (b := 23) (B := 7488) (o := 1) (by decide)
    (floor_prime (by decide) (by rw [hc]; decide)) (by rw [nativeM23_eq]; exact m23_classes)
    (outer_card_le m23_center_eq_bot' (m23_mulAut_card.trans_eq (one_mul _).symm)) ?_ (by rw [hc]; decide)
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem m23 [Finite CFSG.Models.Presentations.M23.Model] : BoundedData CFSG.Models.Presentations.M23.Model := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M23.nonempty_mulEquiv
  exact m23_native.congr (CFSGMathieuTwentyThreeTauCetiPresentationEquiv.oldEquivTauCeti.trans e.symm)

end SymmetricSubgroupAsymptotics.BoundedDataMathieuLarge
