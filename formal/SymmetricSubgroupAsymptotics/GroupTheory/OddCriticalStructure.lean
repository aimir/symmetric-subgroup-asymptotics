module

public import SymmetricSubgroupAsymptotics.GroupTheory.CriticalSubgroupStructure
public import Mathlib.GroupTheory.SchurZassenhaus

@[expose] public section

/-!
# Critical subgroups with an orbit of length 3

A critical subgroup of `S_n` that acts as `S₃` on an orbit of length 3 is a semidirect product
`A ⋊ P` of a normal subgroup `A` of order 3 and a 2-group `P`, in which some element of `P` acts
on `A` by inversion (`IsCriticalSubgroup.isPGroup_two_or_isInversionSemidirect`). Such a group is
not nilpotent (`IsInversionSemidirect.not_isNilpotent`), while 2-groups are. By
`card_not_le_of_T1`, T1 gives one of the two structures to all but an `O(2^{-cn})` fraction of the
subgroups of `S_n`, so almost all subgroups of `S_n` that are not nilpotent are such semidirect
products.
-/

set_option autoImplicit false

noncomputable section

namespace SymmetricSubgroupAsymptotics

/-- `G` is a semidirect product `A ⋊ P` of a normal subgroup `A` of order 3 and a 2-group `P`, and
some element of `P` acts on `A` by inversion. -/
def IsInversionSemidirect (G : Type*) [Group G] : Prop :=
  ∃ A P : Subgroup G, A.Normal ∧ Nat.card A = 3 ∧ IsPGroup 2 P ∧ A.IsComplement' P ∧
    ∃ p ∈ P, ∀ a ∈ A, p * a * p⁻¹ = a⁻¹

/-- A semidirect product `A ⋊ P` in which an element of `P` inverts `A` is not nilpotent. -/
theorem IsInversionSemidirect.not_isNilpotent {G : Type*} [Group G] [Finite G]
    (hG : IsInversionSemidirect G) : ¬ Group.IsNilpotent G := by
  obtain ⟨A, P, -, hA3, hP, -, p, hp, hinv⟩ := hG
  intro hnil
  haveI := hnil
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- the Sylow subgroups containing `A` and `P` are normal and intersect trivially
  obtain ⟨S, hS⟩ := (IsPGroup.of_card (p := 3) (n := 1) (by rw [hA3, pow_one])).exists_le_sylow
  obtain ⟨T, hT⟩ := hP.exists_le_sylow
  have hST : Disjoint (S : Subgroup G) T :=
    IsPGroup.disjoint_of_ne 3 2 (by norm_num) _ _ S.isPGroup' T.isPGroup'
  haveI : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by rw [hA3]; norm_num)
  obtain ⟨a, ha1⟩ := exists_ne (1 : A)
  have hcomm : Commute (a : G) p :=
    Subgroup.commute_of_normal_of_disjoint (S : Subgroup G) T inferInstance inferInstance hST _ _
      (hS a.2) (hT hp)
  -- so `p` commutes with `a`, and `a = a⁻¹` has order dividing 2 and 3
  have hinv' := hinv a a.2
  rw [← hcomm.eq, mul_inv_cancel_right] at hinv'
  have hsq : (a : G) * a = 1 := mul_eq_one_iff_eq_inv.mpr hinv'
  have h3 : (a : G) ^ 3 = 1 := by
    have h := pow_natCard_eq_one_of_mem a.2
    rwa [hA3] at h
  apply ha1
  apply Subtype.ext
  calc (a : G) = a * (a * a) := by rw [hsq, mul_one]
    _ = a ^ 3 := (pow_three _).symm
    _ = 1 := h3

/-- In `S₃`, conjugating an even permutation by an odd one inverts it. -/
private theorem perm_fin_three_conj :
    ∀ σ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = -1 → Equiv.Perm.sign τ = 1 →
      σ * τ * σ⁻¹ = τ⁻¹ := by
  decide

private theorem perm_three_conj {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 3) {σ τ : Equiv.Perm α} (hσ : Equiv.Perm.sign σ = -1)
    (hτ : Equiv.Perm.sign τ = 1) : σ * τ * σ⁻¹ = τ⁻¹ := by
  let f := (Fintype.equivFinOfCardEq hα).permCongrHom
  apply f.injective
  rw [map_mul, map_mul, map_inv, map_inv]
  exact perm_fin_three_conj _ _
    (by rw [← hσ]; exact Equiv.Perm.sign_permCongr _ _)
    (by rw [← hτ]; exact Equiv.Perm.sign_permCongr _ _)

private theorem card_alternatingGroup_three {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 3) : Nat.card (alternatingGroup α) = 3 := by
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h2 := two_mul_nat_card_alternatingGroup (α := α)
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := α), hα,
    show (3 : ℕ).factorial = 6 from rfl] at h2
  omega

namespace IsCriticalSubgroup

section LengthThree

variable {X : Type*} [Finite X] {q : CriticalProfile}
  {e : OrbitProfilePoints oddCriticalActionPoints (oddCriticalMultiplicity true q) ≃ X}
  {H : Subgroup (Equiv.Perm X)}

private theorem card_threePoints : Fintype.card (oddCriticalActionPoints .marker) = 3 := by
  rw [Fintype.card_eq_nat_card]
  show Nat.card (Fin 3) = 3
  simp

/-- The only orbit of length 3. -/
private def threeBlock (q : CriticalProfile) : Fin (oddCriticalMultiplicity true q .marker) :=
  ⟨0, by simp [oddCriticalMultiplicity]⟩

private theorem eq_threeBlock (j : Fin (oddCriticalMultiplicity true q .marker)) :
    j = threeBlock q := by
  apply Fin.ext
  have h := j.isLt
  simp [oddCriticalMultiplicity] at h
  simp [threeBlock, h]

/-- The action on the orbit of length 3. -/
private abbrev threeHom (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) :
    H →* Equiv.Perm (oddCriticalActionPoints .marker) :=
  hH.blockHom .marker (threeBlock q)

/-- The elements that act evenly on the orbit of length 3 and trivially on every other orbit. -/
private def threeKernel (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) : Subgroup H :=
  (Equiv.Perm.sign.comp (threeHom hH)).ker ⊓
    ⨅ (k : CriticalActionKind) (j : Fin (oddCriticalMultiplicity true q (.binary k))),
      (hH.blockHom (.binary k) j).ker

private theorem threeKernel_normal (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) :
    (threeKernel hH).Normal := by
  haveI : (⨅ (k : CriticalActionKind) (j : Fin (oddCriticalMultiplicity true q (.binary k))),
      (hH.blockHom (.binary k) j).ker).Normal :=
    Subgroup.normal_iInf_normal fun k => Subgroup.normal_iInf_normal fun j => inferInstance
  exact Subgroup.normal_inf_normal _ _

private theorem mem_threeKernel (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) {h : H} :
    h ∈ threeKernel hH ↔ Equiv.Perm.sign (threeHom hH h) = 1 ∧
      ∀ k j, hH.blockHom (.binary k) j h = 1 := by
  simp only [threeKernel, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.comp_apply,
    Subgroup.mem_iInf]

/-- An element of the kernel that acts trivially on the orbit of length 3 is trivial. -/
private theorem eq_one_of_threeKernel (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H)
    {h : H} (hk : h ∈ threeKernel hH) (h1 : threeHom hH h = 1) : h = 1 :=
  hH.eq_one_of_blockHom h fun i j => by
    cases i with
    | fixed => exact absurd j.isLt (by simp [oddCriticalMultiplicity])
    | marker => rw [eq_threeBlock j]; exact h1
    | binary k => exact ((mem_threeKernel hH).mp hk).2 k j

private theorem eq_of_threeKernel (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H)
    {g h : H} (hg : g ∈ threeKernel hH) (hh : h ∈ threeKernel hH)
    (he : threeHom hH g = threeHom hH h) : g = h :=
  mul_inv_eq_one.mp (eq_one_of_threeKernel hH (mul_mem hg (inv_mem hh))
    (by rw [map_mul, map_inv, he, mul_inv_cancel]))

/-- The 32nd power of every element lies in the kernel. -/
private theorem pow_mem_threeKernel (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H)
    (h : H) : h ^ 2 ^ 5 ∈ threeKernel hH := by
  rw [mem_threeKernel]
  refine ⟨?_, fun k j => ?_⟩
  · rw [map_pow, map_pow, show (2 : ℕ) ^ 5 = 2 * 16 by norm_num, pow_mul, Int.units_sq, one_pow]
  · rw [map_pow]
    exact criticalAction_pow_eq_one k (hH.blockHom_mem (.binary k) j h)

/-- The quotient by the kernel is a 2-group. -/
private theorem index_threeKernel (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) :
    ∃ k : ℕ, (threeKernel hH).index = 2 ^ k := by
  haveI := threeKernel_normal hH
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (H ⧸ threeKernel hH) := by
    intro x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨5, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact pow_mem_threeKernel hH h⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
  exact ⟨k, by rw [Subgroup.index_eq_card, hk]⟩

/-- The kernel has order 3. -/
private theorem card_threeKernel (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) :
    Nat.card (threeKernel hH) = 3 := by
  obtain ⟨k, hk⟩ := index_threeKernel hH
  -- the kernel embeds in the alternating group of the orbit of length 3
  have hdvd : Nat.card (threeKernel hH) ∣ 3 := by
    let f : threeKernel hH →* alternatingGroup (oddCriticalActionPoints .marker) :=
      ((threeHom hH).comp (threeKernel hH).subtype).codRestrict _ fun a =>
        Equiv.Perm.mem_alternatingGroup.mpr ((mem_threeKernel hH).mp a.2).1
    have hf : Function.Injective f := fun a b hab => by
      have h' := congrArg Subtype.val hab
      exact Subtype.ext (eq_of_threeKernel hH a.2 b.2 h')
    rw [← card_alternatingGroup_three card_threePoints]
    exact Subgroup.card_dvd_of_injective f hf
  -- `H` maps onto the symmetric group of the orbit of length 3, so 3 divides its order
  have hs : Function.Surjective (threeHom hH) := fun u =>
    hH.exists_blockHom_eq .marker (threeBlock q) (u := u) (Subgroup.mem_top u)
  have h6 : 3 ∣ Nat.card H := by
    refine dvd_trans ?_ (Subgroup.card_dvd_of_surjective hs)
    rw [Nat.card_perm, Nat.card_eq_fintype_card, card_threePoints]
    decide
  rw [← Subgroup.card_mul_index (threeKernel hH), hk] at h6
  exact Nat.dvd_antisymm hdvd
    (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_right k (by norm_num)) h6)

/-- A critical subgroup with an orbit of length 3 is a semidirect product `A ⋊ P` of a normal
subgroup `A` of order 3 and a 2-group `P`, in which some element of `P` inverts `A`. -/
theorem isInversionSemidirect_of_lengthThree
    (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) : IsInversionSemidirect H := by
  haveI := threeKernel_normal hH
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := index_threeKernel hH
  have hcard := card_threeKernel hH
  -- a complement `P` exists by the Schur–Zassenhaus theorem
  obtain ⟨P, hc⟩ := Subgroup.exists_right_complement'_of_coprime (N := threeKernel hH)
    (by rw [hcard, hk]; exact Nat.Coprime.pow_right k (by norm_num))
  have hPcard : Nat.card P = 2 ^ k := by
    have h1 := hc.card_mul_card
    rw [← Subgroup.card_mul_index (threeKernel hH), hcard, hk] at h1
    omega
  refine ⟨threeKernel hH, P, inferInstance, hcard, IsPGroup.of_card hPcard, hc, ?_⟩
  -- an element of `H` acting oddly on the orbit of length 3
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card
    (α := oddCriticalActionPoints .marker) (by rw [card_threePoints]; norm_num)
  obtain ⟨h, hh⟩ := hH.exists_blockHom_eq .marker (threeBlock q)
    (u := Equiv.swap x y) (Subgroup.mem_top _)
  -- its component in `P` also acts oddly
  obtain ⟨⟨a, p⟩, hap⟩ := hc.2 h
  have hap' : (a : H) * p = h := hap
  have ha : Equiv.Perm.sign (threeHom hH a) = 1 := ((mem_threeKernel hH).mp a.2).1
  have hp : Equiv.Perm.sign (threeHom hH p) = -1 := by
    have h1 : Equiv.Perm.sign (threeHom hH h) = -1 := by
      show Equiv.Perm.sign (hH.blockHom .marker (threeBlock q) h) = -1
      rw [hh, Equiv.Perm.sign_swap hxy]
    rw [← hap', map_mul, map_mul, ha, one_mul] at h1
    exact h1
  refine ⟨p, p.2, fun b hb => ?_⟩
  have hb1 : Equiv.Perm.sign (threeHom hH b) = 1 := ((mem_threeKernel hH).mp hb).1
  refine eq_of_threeKernel hH ((threeKernel_normal hH).conj_mem b hb p) (inv_mem hb) ?_
  rw [map_mul, map_mul, map_inv, map_inv]
  exact perm_three_conj card_threePoints hp hb1

end LengthThree

/-- A critical subgroup is a 2-group, or a semidirect product `A ⋊ P` of a normal subgroup `A` of
order 3 and a 2-group `P`, in which some element of `P` inverts `A`. -/
theorem isPGroup_two_or_isInversionSemidirect {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (hH : IsCriticalSubgroup n H) : IsPGroup 2 H ∨ IsInversionSemidirect H := by
  obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact Or.inl (isPGroup_two ⟨N, by ring⟩ hH)
  · obtain ⟨b, q, e, hfull⟩ := exists_odd hH
    cases b with
    | false => exact Or.inl (isPGroup_two_of_fixed hfull)
    | true => exact Or.inr (isInversionSemidirect_of_lengthThree hfull)

end IsCriticalSubgroup

/-- If T1 holds, then all but an `O(2^{-cn})` fraction of the subgroups of `S_n` are 2-groups or
semidirect products `A ⋊ P` of a normal subgroup `A` of order 3 and a 2-group `P`, in which some
element of `P` inverts `A`. -/
theorem card_not_isPGroup_two_or_isInversionSemidirect_le_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          ¬ (IsPGroup 2 H ∨ IsInversionSemidirect H)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  card_not_le_of_T1 hT1 (fun n H => IsPGroup 2 H ∨ IsInversionSemidirect H)
    (fun n H hH => hH.isPGroup_two_or_isInversionSemidirect)

end SymmetricSubgroupAsymptotics
