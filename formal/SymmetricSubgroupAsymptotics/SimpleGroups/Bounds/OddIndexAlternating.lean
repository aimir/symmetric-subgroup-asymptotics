import SymmetricSubgroupAsymptotics.SimpleGroups.SimpleIndexFloor
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! A primitive group of degree `n` that contains a `p`-cycle with `p + 3 ≤ n` is 4-transitive. If it also lies in the
alternating group with odd index, it contains a double transposition, hence a 3-cycle, and it is the alternating group. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SymmetricSubgroupAsymptotics.OddIndexAlternating
open MulAction Equiv.Perm Equiv

/-- The transitivity step of `descFactorial_dvd_card_of_prime_order`. -/
theorem multiplyPretransitive {X : Type*} [Fintype X] (P : Subgroup (Equiv.Perm X))
    (hP : IsPreprimitive P X) (p : ℕ) (hp : p.Prime)
    (g : Equiv.Perm X) (hg : g∈P) (horder : orderOf g=p)
    (hlarge : p<Nat.card X) (hsmall : Nat.card X<2*p) : IsMultiplyPretransitive P X (Nat.card X-p+1) := by
  classical
  have hcycle : g.IsCycle := Equiv.Perm.isCycle_of_prime_order'
    (by simpa only [horder] using! hp)
    (by simpa only [Nat.card_eq_fintype_card,horder] using! hsmall)
  have hsupport : g.support.card=p := hcycle.orderOf.symm.trans horder
  have hfixcard : Nat.card (SubMulAction.ofFixingSubgroup P (g.supportᶜ : Set X))=p := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,←hsupport]
    apply congr_arg
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff]
  haveI : IsPretransitive (fixingSubgroup P (g.supportᶜ : Set X))
      (SubMulAction.ofFixingSubgroup P (g.supportᶜ : Set X)) :=
    Equiv.Perm.isPretransitive_of_isCycle_mem hcycle hg
  have hfixprim : IsPreprimitive (fixingSubgroup P (g.supportᶜ : Set X))
      (SubMulAction.ofFixingSubgroup P (g.supportᶜ : Set X)) :=
    IsPreprimitive.of_prime_card (by simpa only [hfixcard] using! hp)
  have hsum : g.support.card+(g.supportᶜ : Set X).ncard=Nat.card X := by
    simpa only [Set.ncard_coe_finset] using! Set.ncard_add_ncard_compl (g.support : Set X)
  have hcomp : (g.supportᶜ : Set X).ncard=(Nat.card X-p-1)+1 := by
    rw [hsupport] at hsum
    omega
  have hp2 := hp.two_le
  have hmulti : IsMultiplyPreprimitive P X ((Nat.card X-p-1)+2) :=
    hP.isMultiplyPreprimitive hcomp (by omega) hfixprim
  have heq : (Nat.card X-p-1)+2=Nat.card X-p+1 := by omega
  rw [heq] at hmulti
  letI : IsMultiplyPreprimitive P X (Nat.card X-p+1) := hmulti
  infer_instance

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem exists_conj_mem {A : Type*} [Group A] [Finite A] (Q : Subgroup A) (hodd : ¬2 ∣ Q.index) {t : A} (ht : t ^ 2 = 1) :
    ∃ a : A, a⁻¹ * t * a ∈ Q := by
  classical
  letI : Fintype (A ⧸ Q) := Fintype.ofFinite _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : Function.End (A ⧸ Q) := fun x => t • x
  have hf : f ^ 2 ^ 1 = 1 := by
    funext x
    change t • t • x = x
    rw [← mul_smul, ← pow_two, ht, one_smul]
  have h := Equiv.Perm.card_fixedPoints_modEq hf
  have hne : Fintype.card (Function.fixedPoints f) ≠ 0 := by
    intro h0
    rw [h0, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at h
    exact hodd ((Nat.modEq_zero_iff_dvd).mp h)
  obtain ⟨x, hx⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨a, ?_⟩
  have h1 : ((t * a : A) : A ⧸ Q) = (a : A ⧸ Q) := hx
  have h2 := QuotientGroup.eq.mp h1.symm
  rwa [← mul_assoc] at h2

theorem swap_conj (f : Perm X) (a b : X) : f⁻¹ * swap a b * f = swap (f⁻¹ a) (f⁻¹ b) := by
  rw [swap_apply_apply, inv_inv]

omit [Fintype X] [DecidableEq X] in
theorem inj_four {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd h hab
      | exact absurd h hac
      | exact absurd h had
      | exact absurd h hbc
      | exact absurd h hbd
      | exact absurd h hcd
      | exact absurd h.symm hab
      | exact absurd h.symm hac
      | exact absurd h.symm had
      | exact absurd h.symm hbc
      | exact absurd h.symm hbd
      | exact absurd h.symm hcd

theorem disjoint_swaps {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Disjoint (swap a b) (swap c d) := by
  rw [disjoint_iff_disjoint_support, support_swap hab, support_swap hcd, Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h
  exacts [hac h, had h, hbc h, hbd h]

theorem exists_double_swap (P : Subgroup (Perm X)) (hodd : ¬2 ∣ (P.subgroupOf (alternatingGroup X)).index)
    (hX : 4 ≤ Fintype.card X) : ∃ a b c d : X, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ swap a b * swap c d ∈ P := by
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ X) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j h h' => h (e.injective h')
  let t : alternatingGroup X := ⟨swap (e 0) (e 1) * swap (e 2) (e 3), by
    rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (hne 0 1 (by decide)), sign_swap (hne 2 3 (by decide))]; rfl⟩
  have hdis := disjoint_swaps (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 1 2 (by decide))
    (hne 1 3 (by decide)) (hne 2 3 (by decide))
  have ht : t ^ 2 = 1 := Subtype.ext (by
    change (swap (e 0) (e 1) * swap (e 2) (e 3)) ^ 2 = 1
    rw [hdis.commute.mul_pow, pow_two, pow_two, swap_mul_self, swap_mul_self, one_mul])
  obtain ⟨f, hf⟩ := exists_conj_mem _ hodd ht
  have hmem : (f : Perm X)⁻¹ * (swap (e 0) (e 1) * swap (e 2) (e 3)) * f ∈ P := Subgroup.mem_subgroupOf.mp hf
  have hi : ∀ i j : Fin 4, i ≠ j → (f : Perm X)⁻¹ (e i) ≠ (f : Perm X)⁻¹ (e j) := fun i j h h' =>
    hne i j h ((f : Perm X)⁻¹.injective h')
  refine ⟨_, _, _, _, hi 0 1 (by decide), hi 0 2 (by decide), hi 0 3 (by decide), hi 1 2 (by decide), hi 1 3 (by decide),
    hi 2 3 (by decide), ?_⟩
  rw [← swap_conj, ← swap_conj]
  convert hmem using 1
  group

theorem alternatingGroup_le (P : Subgroup (Perm X)) (hP : IsPreprimitive P X) (h4 : IsMultiplyPretransitive P X 4)
    (hX : 5 ≤ Fintype.card X) (hodd : ¬2 ∣ (P.subgroupOf (alternatingGroup X)).index) : alternatingGroup X ≤ P := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hmem⟩ := exists_double_swap P hodd (by omega)
  obtain ⟨e, he⟩ : ∃ e, e ∉ ({a, b, c, d} : Finset X) := by
    by_contra h
    push Not at h
    have h1 : Fintype.card X ≤ ({a, b, c, d} : Finset X).card := Finset.card_le_card fun x _ => h x
    have h2 := Finset.card_le_four (a := a) (b := b) (c := c) (d := d)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  obtain ⟨hea, heb, hec, hed⟩ := he
  let u : Fin 4 ↪ X := ⟨![a, b, c, d], inj_four hab hac had hbc hbd hcd⟩
  let v : Fin 4 ↪ X := ⟨![a, b, c, e], inj_four hab hac (Ne.symm hea) hbc (Ne.symm heb) (Ne.symm hec)⟩
  obtain ⟨g, hg⟩ := h4.exists_smul_eq u v
  have hg' : ∀ i, (g : Perm X) (u i) = v i := fun i => DFunLike.congr_fun hg i
  have h1 : swap a b * swap c e ∈ P := by
    have h2 := P.mul_mem (P.mul_mem g.2 hmem) (P.inv_mem g.2)
    have h3 : (g : Perm X) * (swap a b * swap c d) * (g : Perm X)⁻¹ =
        swap ((g : Perm X) a) ((g : Perm X) b) * swap ((g : Perm X) c) ((g : Perm X) d) := by
      rw [swap_apply_apply, swap_apply_apply]
      group
    rw [h3, show (g : Perm X) a = a from hg' 0, show (g : Perm X) b = b from hg' 1, show (g : Perm X) c = c from hg' 2,
      show (g : Perm X) d = e from hg' 3] at h2
    exact h2
  have hdis := disjoint_swaps hab hac had hbc hbd hcd
  have h2 : swap c d * swap c e ∈ P := by
    have h3 := P.mul_mem hmem h1
    have h4 : swap a b * swap c d * (swap a b * swap c e) = swap c d * swap c e := by
      rw [hdis.commute.eq, mul_assoc, ← mul_assoc (swap a b), swap_mul_self, one_mul]
    rwa [h4] at h3
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hP
    (isThreeCycle_swap_mul_swap_same hcd (Ne.symm hec) (Ne.symm hed)) h2

/-- A nonabelian simple group of order `N` has no maximal subgroup of index `m` if `N` has a prime divisor `p` with
`p + 3 ≤ m < 2 * p` and the index `m! / (2 * N)` would be odd and larger than one. -/
theorem index_ne {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (hn : ¬IsMulCommutative S) {p m : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card S) (h1 : p + 3 ≤ m) (h2 : m < 2 * p) {i : ℕ} (hi : 1 < i) (hodd : ¬2 ∣ i)
    (hc : 2 * (i * Nat.card S) = m.factorial) (K : Subgroup S) (hK : IsCoatom K) : K.index ≠ m := by
  classical
  rintro rfl
  letI : Fintype (S ⧸ K) := Fintype.ofFinite _
  have : Nontrivial (S ⧸ K) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [← K.index_eq_card]; exact K.one_lt_index_of_ne_top hK.1)
  letI : MulAction.IsPreprimitive S (S ⧸ K) := by
    apply (MulAction.isCoatom_stabilizer_iff_preprimitive S ((1 : S) : S ⧸ K)).mp
    rw [MulAction.stabilizer_quotient]
    exact hK
  let f := MulAction.toPermHom S (S ⧸ K)
  have hf : Function.Injective f := PrimitiveSocleRawStructure.simple_cosetAction_injective K hK.1
  let P : Subgroup (Equiv.Perm (S ⧸ K)) := f.range
  let q : S →* P := f.rangeRestrict
  let points : (S ⧸ K) →ₑ[q] (S ⧸ K) := { toFun := id, map_smul' := by intros; rfl }
  have hP : MulAction.IsPreprimitive P (S ⧸ K) :=
    MulAction.IsPreprimitive.of_surjective (f := points) Function.surjective_id
  have hq : Function.Bijective q := ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hcard : Nat.card P = Nat.card S := (Nat.card_congr (Equiv.ofBijective q hq)).symm
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hcard]; exact hd)
  have ha' : orderOf (a : Equiv.Perm (S ⧸ K)) = p := (orderOf_injective P.subtype Subtype.val_injective a).trans ha
  have hX : Nat.card (S ⧸ K) = K.index := K.index_eq_card.symm
  have ht := multiplyPretransitive P hP p hp a a.2 ha' (by omega) (by omega)
  have h4 : IsMultiplyPretransitive P (S ⧸ K) 4 := by
    refine isMultiplyPretransitive_of_le (n := Nat.card (S ⧸ K) - p + 1) (by omega) ?_
    have := hp.two_le
    omega
  have hPA : P ≤ alternatingGroup (S ⧸ K) := by
    have hs : (Equiv.Perm.sign.comp f).ker = ⊤ := by
      rcases (inferInstance : (Equiv.Perm.sign.comp f).ker.Normal).eq_bot_or_eq_top with h | h
      · exfalso
        have hinj := (MonoidHom.ker_eq_bot_iff _).mp h
        exact hn ⟨⟨fun x y => hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact h
    rintro _ ⟨s, rfl⟩
    have : s ∈ (Equiv.Perm.sign.comp f).ker := hs ▸ Subgroup.mem_top s
    exact this
  have hA : 2 * Nat.card (alternatingGroup (S ⧸ K)) = K.index.factorial := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, hX]
  have hidx : (P.subgroupOf (alternatingGroup (S ⧸ K))).index = i := by
    have h3 := Subgroup.card_mul_index (P.subgroupOf (alternatingGroup (S ⧸ K)))
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPA).toEquiv, hcard] at h3
    have hpos : 0 < Nat.card S := Nat.card_pos
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    have h5 : 2 * (Nat.card S * (P.subgroupOf (alternatingGroup (S ⧸ K))).index) = 2 * (i * Nat.card S) := by
      rw [h3, hA, hc]
    rw [Nat.mul_comm (Nat.card S) i]
    exact Nat.eq_of_mul_eq_mul_left Nat.two_pos h5
  have hle := alternatingGroup_le P hP h4 (by rw [← Nat.card_eq_fintype_card]; have := hp.two_le; omega) (hidx ▸ hodd)
  have htop : P.subgroupOf (alternatingGroup (S ⧸ K)) = ⊤ := Subgroup.subgroupOf_eq_top.mpr hle
  rw [htop, Subgroup.index_top] at hidx
  omega

end SymmetricSubgroupAsymptotics.OddIndexAlternating
