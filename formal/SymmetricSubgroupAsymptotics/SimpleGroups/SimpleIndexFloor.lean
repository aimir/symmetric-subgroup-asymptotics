import SymmetricSubgroupAsymptotics.Primitive.PrimitivePrimeCycleCardinalityDivisibility
import SymmetricSubgroupAsymptotics.GroupTheory.SimpleLeastIndexCompositionChart
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankTwoCardTwo

/-! Lower bounds for the proper indices of a finite simple group from its order alone. A primitive action of
degree `n` with `p < n < 2 * p` and `p ∣ |S|` contains a `p`-cycle, so it is `(n - p + 1)`-fold transitive and
`n (n - 1) ⋯ p` divides `|S|`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SimpleIndexFloor

/-- Every proper subgroup has index at least `b`. -/
def Floor (S : Type) [Group S] (b : ℕ) : Prop := ∀ K : Subgroup S, K ≠ ⊤ → b ≤ K.index

variable {S : Type} [Group S] [Finite S] [IsSimpleGroup S]

theorem Floor.mono {T : Type} [Group T] {a b : ℕ} (h : Floor T b) (hab : a ≤ b) : Floor T a :=
  fun K hK => hab.trans (h K hK)

/-- It is enough to look at maximal subgroups. -/
theorem floor_of_coatom {b : ℕ} (h : ∀ K : Subgroup S, IsCoatom K → b ≤ K.index) : Floor S b := by
  intro K hK
  obtain ⟨L, hL, hKL⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK
  exact (h L hL).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le hKL))

theorem floor_prime {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card S) : Floor S p :=
  fun K hK => CFSGTypeARankTwoCardTwo.prime_le_proper_index p hp hd K hK

theorem descFactorial_dvd {p : ℕ} (hp : p.Prime) (hprime : p ∣ Nat.card S) (K : Subgroup S) (hK : IsCoatom K)
    (hlarge : p < K.index) (hsmall : K.index < 2 * p) :
    K.index.descFactorial (K.index - p + 1) ∣ Nat.card S := by
  classical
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
  have hq : Function.Bijective q :=
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hcard : Nat.card P = Nat.card S := (Nat.card_congr (Equiv.ofBijective q hq)).symm
  have hpP : p ∣ Nat.card P := by rw [hcard]; exact hprime
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := P) p hpP
  have ha' : orderOf (a : Equiv.Perm (S ⧸ K)) = p :=
    (orderOf_injective P.subtype Subtype.val_injective a).trans ha
  have hd := PrimitivePrimeCycleCardinalityDivisibility.descFactorial_dvd_card_of_prime_order
    P hP p hp a.val a.property ha'
    (by simpa only [← K.index_eq_card] using! hlarge)
    (by simpa only [← K.index_eq_card] using! hsmall)
  rwa [hcard, ← K.index_eq_card] at hd

theorem dvd_descFactorial {n p q : ℕ} (hpq : p ≤ q) (hqn : q ≤ n) : q ∣ n.descFactorial (n - p + 1) := by
  have h1 : n.descFactorial (n - q + 1) = q * n.descFactorial (n - q) := by
    rw [Nat.descFactorial_succ]
    congr 1
    omega
  refine (Dvd.intro _ h1.symm).trans ?_
  have h2 : ∀ a b : ℕ, a ≤ b → n.descFactorial a ∣ n.descFactorial b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact dvd_rfl
    | succ c _ ih => exact ih.trans (by rw [Nat.descFactorial_succ]; exact dvd_mul_left _ _)
  exact h2 _ _ (by omega)

/-- If the indices are at least `q`, and `p ∣ |S|` but `q ∤ |S|` with `p ≤ q`, they are at least `2 * p`. -/
theorem Floor.double {p q : ℕ} (h : Floor S q) (hp : p.Prime) (hd : p ∣ Nat.card S) (hpq : p ≤ q)
    (hq : ¬q ∣ Nat.card S) : Floor S (2 * p) := by
  refine floor_of_coatom fun K hK => ?_
  by_contra hlt
  have hqK := h K hK.1
  have hne : p ≠ q := by rintro rfl; exact hq hd
  exact hq ((dvd_descFactorial hpq hqK).trans
    (descFactorial_dvd hp hd K hK (by omega) (not_le.mp hlt)))

/-- The index of a proper subgroup divides the order, so a floor that does not divide can be raised. -/
theorem Floor.succ {b : ℕ} (h : Floor S b) (hb : ¬b ∣ Nat.card S) : Floor S (b + 1) := by
  intro K hK
  rcases (h K hK).eq_or_lt with h1 | h1
  · exact absurd (h1 ▸ K.index_dvd_card) hb
  · exact h1

end SymmetricSubgroupAsymptotics.SimpleIndexFloor
