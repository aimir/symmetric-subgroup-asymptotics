import SymmetricSubgroupAsymptotics.Primitive.PrimitiveBudgetNumerics
import SymmetricSubgroupAsymptotics.Primitive.SmallFibreComponentClassWreathGapNumerics
import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.AlternatingConjugacyPartitionBound
import SymmetricSubgroupAsymptotics.Primitive.SymmetricConjugacyPartitionBound
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleSubnormalClassBound
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
import SymmetricSubgroupAsymptotics.GroupTheory.NonabelianSimpleProperIndex

/-! Primitive groups with nonabelian socle: the budget follows from a bound for `k(S)·|Out S|` at every
proper index of the simple factor `S`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveNonaffineBudget
open StrongClassBoundPrimitiveReduction PrimitiveBudgetNumerics PrimitiveSocleRawStructure CFSGReduction

/-- `k(S)·|Out S|`. -/
def component (S : Type) [Group S] : ℕ := Nat.card (ConjClasses S) * Nat.card (Outer S)

/-- What is needed from a simple group. The last alternative is the natural action of `A_m`. -/
structure SimpleData (S : Type) [Group S] : Prop where
  cube : ∀ K : Subgroup S, K ≠ ⊤ → component S ^ 3 ≤ 5 ^ (K.index + 1)
  budget : ∀ K : Subgroup S, K ≠ ⊤ → Budget K.index (component S) ∨ K.index.factorial ≤ 2 * Nat.card S
  square : ∀ ell : ℕ, LeastProperIndex S ell → ell ^ 2 < Nat.card S

theorem classCard_congr {S T : Type} [Group S] [Group T] [Finite S] (e : S ≃* T) :
    Nat.card (ConjClasses S) = Nat.card (ConjClasses T) := by
  have : Finite T := Finite.of_equiv S e.toEquiv
  exact Nat.le_antisymm
    (Nat.card_le_card_of_surjective (ConjClasses.map e.symm.toMonoidHom)
      (ConjClasses.map_surjective e.symm.surjective))
    (Nat.card_le_card_of_surjective (ConjClasses.map e.toMonoidHom) (ConjClasses.map_surjective e.surjective))

theorem component_congr {S T : Type} [Group S] [Group T] [Finite S] (e : S ≃* T) :
    component S = component T := by
  unfold component
  rw [classCard_congr e, outer_card_congr e]

theorem SimpleData.congr {S T : Type} [Group S] [Group T] [Finite S] (e : S ≃* T) (h : SimpleData T) :
    SimpleData S := by
  have hmap : ∀ K : Subgroup S, K ≠ ⊤ → K.map e.toMonoidHom ≠ ⊤ := by
    intro K hK ht
    apply hK
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    exact ht.trans (Subgroup.map_top_of_surjective e.toMonoidHom e.surjective).symm
  have hidx : ∀ K : Subgroup S, (K.map e.toMonoidHom).index = K.index := fun K => K.index_map_equiv e
  refine ⟨fun K hK => ?_, fun K hK => ?_, fun ell hell => ?_⟩
  · have h1 := h.cube _ (hmap K hK)
    rwa [hidx, ← component_congr e] at h1
  · have h1 := h.budget _ (hmap K hK)
    rwa [hidx, ← component_congr e, ← Nat.card_congr e.toEquiv] at h1
  · rw [Nat.card_congr e.toEquiv]
    exact h.square ell (leastProperIndex_of_mulEquiv e ell hell)

/-- The scaled packets of the Lie-type families. -/
theorem simpleData_of_packet {S : Type} [Group S] [Finite S]
    (hp : ∀ K : Subgroup S, K ≠ ⊤ → 25 * (Nat.card (ConjClasses S) * Nat.card (Outer S)) ^ 3 ≤ 3 ^ K.index)
    (hs : ∀ ell : ℕ, LeastProperIndex S ell → ell ^ 2 < Nat.card S) : SimpleData S where
  cube K hK := cube_le_of_packet (hp K hK)
  budget K hK := Or.inl (budget_of_packet
    (Nat.mul_pos Nat.card_pos (by
      have : Finite (Outer S) := inferInstance
      exact Nat.card_pos)) (hp K hK))
  square := hs

/-- A bound for `k(S)·|Out S|` that satisfies the budget at the least index. -/
theorem simpleData_of_bound {S : Type} [Group S] [Finite S] (B b : ℕ) (hB : component S ≤ B) (hb : 5 ≤ b)
    (hindex : ∀ K : Subgroup S, K ≠ ⊤ → b ≤ K.index) (hbudget : Budget b B)
    (hs : ∀ ell : ℕ, LeastProperIndex S ell → ell ^ 2 < Nat.card S) : SimpleData S where
  cube K hK := by
    have h1 := strong_of_budget (budget_of_le (hindex K hK) hb (budget_mono hB hbudget))
    have h2 := Nat.pow_le_pow_right (show 0 < 5 by decide) (Nat.le_succ K.index)
    simp only [Nat.succ_eq_add_one] at h2
    omega
  budget K hK := Or.inl (budget_of_le (hindex K hK) hb (budget_mono hB hbudget))
  square := hs

theorem exists_leastProperIndex (S : Type) [Group S] [Finite S] [Nontrivial S] :
    ∃ ell, LeastProperIndex S ell := by
  have hex : ∃ m : ℕ, ∃ K : Subgroup S, K ≠ ⊤ ∧ K.index = m := ⟨_, ⊥, bot_ne_top, rfl⟩
  obtain ⟨K, hK, hi⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, ⟨K, hK, hi⟩, fun H hH => Nat.find_min' hex ⟨H, hH, rfl⟩⟩

/-- A permutation group of order at least `m!/2` has at most `p(m)` classes. -/
theorem class_card_le_partition {X : Type} [Fintype X] (hX : 2 ≤ Fintype.card X)
    (P : Subgroup (Equiv.Perm X)) (hP : (Fintype.card X).factorial ≤ 2 * Nat.card P) :
    Nat.card (ConjClasses P) ≤ Nat.card (Nat.Partition (Fintype.card X)) := by
  have hcard := P.card_mul_index
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := X)] at hcard
  have hidx : P.index ≤ 2 := by
    have h0 : 0 < Nat.card P := Nat.card_pos
    rw [← hcard, mul_comm 2] at hP
    exact Nat.le_of_mul_le_mul_left hP h0
  have h1 : P.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have : P.index = 1 ∨ P.index = 2 := by omega
  rcases this with h | h
  · have ht := Subgroup.index_eq_one.mp h
    subst ht
    rw [classCard_congr (Subgroup.topEquiv : (⊤ : Subgroup (Equiv.Perm X)) ≃* Equiv.Perm X)]
    exact SymmetricConjugacyPartitionBound.class_card_le_partitions
  · have ht : P = alternatingGroup X := Equiv.Perm.eq_alternatingGroup_of_index_eq_two h
    subst ht
    exact AlternatingConjugacyPartitionBound.class_card_le_partitions hX

/-- A class bound that satisfies the budget at a lower bound `b` for all proper indices. Here `b` need not be
attained, so that no least index has to be known. -/
def BoundedData (S : Type) [Group S] : Prop :=
  ∃ b B : ℕ, 5 ≤ b ∧ (∀ K : Subgroup S, K ≠ ⊤ → b ≤ K.index) ∧ component S ≤ B ∧ Budget b B ∧
    b ^ 2 < Nat.card S

/-- The budget for a primitive group with nonabelian socle, from a lower bound `ell` for the proper indices. -/
theorem nonaffine_core {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (D : NonaffineData G X) (hn : 5 ≤ Nat.card X) (ell : ℕ) (hell5 : 5 ≤ ell)
    (hell : ∀ K : Subgroup D.Simple, K ≠ ⊤ → ell ≤ K.index)
    (hcube : component D.Simple ^ 3 ≤ 5 ^ (ell + 1)) (hsq : ell ^ 2 < Nat.card D.Simple)
    (hbudget : ∀ K : Subgroup D.Simple, K ≠ ⊤ →
      Budget K.index (component D.Simple) ∨ K.index.factorial ≤ 2 * Nat.card D.Simple) :
    Budget (Nat.card X) (Nat.card (ConjClasses G)) := by
  have hk1 : 1 ≤ Nat.card (ConjClasses G) := Nat.card_pos
  have htop : Nat.card (ConjClasses G) ≤ component D.Simple ^ D.factorCount * D.factorCount.factorial := by
    have h1 := D.subnormal_class_card_le_outer_wreath ⊤ (Subgroup.Normal.isSubnormal inferInstance)
    rwa [classCard_congr (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G)] at h1
  have fin2 : 9 ≤ Nat.card X → (2 ^ Nat.card X * (component D.Simple ^ D.factorCount *
      D.factorCount.factorial)) ^ 3 ≤ 5 ^ (2 * Nat.card X - 2) → Budget (Nat.card X) (Nat.card (ConjClasses G)) :=
    fun h9 h1 => budget_of_gap_two h9 hk1
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ htop) 3).trans h1)
  have hmono : ∀ c : ℕ, 1 ≤ c → ell ^ 2 ≤ (Nat.card D.Simple) ^ c := fun c hc =>
    hsq.le.trans (Nat.le_self_pow (by omega) _)
  by_cases hr : 2 ≤ D.factorCount
  · have hpow : ell ^ D.factorCount ≤ Nat.card X := by
      rcases D.indexForm with ⟨K, hK, hd⟩ | ⟨a, hka, hd⟩
      · rw [hd]; exact Nat.pow_le_pow_left (hell K hK) _
      · rw [hd]
        calc ell ^ D.factorCount ≤ ell ^ (2 * a) := Nat.pow_le_pow_right (by omega) hka
          _ = (ell ^ 2) ^ a := pow_mul _ _ _
          _ ≤ (Nat.card D.Simple) ^ a := Nat.pow_le_pow_left hsq.le a
    have h25 : 5 ^ 2 ≤ Nat.card X :=
      ((Nat.pow_le_pow_left hell5 2).trans (Nat.pow_le_pow_right (by omega) hr)).trans hpow
    exact fin2 (by omega) (SmallFibreComponentClassWreathGapNumerics.binary_multi_product_cube_gap
      _ ell _ _ hell5 hr hcube hpow)
  · have hr1 : D.factorCount = 1 := by have := D.factorCount_pos; omega
    rw [hr1, pow_one, Nat.factorial_one, mul_one] at htop
    rcases D.indexForm with ⟨K, hK, hd⟩ | ⟨a, hka, hd⟩
    · rw [hr1, pow_one] at hd
      rcases hbudget K hK with hb | hb
      · rw [hd]; exact budget_mono htop hb
      · let _ : Fintype X := Fintype.ofFinite X
        have hinj : Function.Injective (MulAction.toPermHom G X) := MulAction.toPerm_injective
        let P := (MulAction.toPermHom G X).range
        let e : G ≃* P := MonoidHom.ofInjective hinj
        have hSG : Nat.card D.Simple ≤ Nat.card G := by
          have h1 : Nat.card (finiteGroupSocle G) = Nat.card D.Simple := by
            rw [Nat.card_congr D.socleEquiv.toEquiv, Nat.card_fun, Nat.card_fin, hr1, pow_one]
          rw [← h1]
          exact Nat.card_le_card_of_injective _ (finiteGroupSocle G).subtype_injective
        have hP : (Fintype.card X).factorial ≤ 2 * Nat.card P := by
          rw [← Nat.card_eq_fintype_card, hd, ← Nat.card_congr e.toEquiv]
          exact hb.trans (Nat.mul_le_mul_left 2 hSG)
        have h1 := class_card_le_partition (by rw [← Nat.card_eq_fintype_card]; omega) P hP
        rw [← classCard_congr e, ← Nat.card_eq_fintype_card] at h1
        exact budget_mono h1 (natural_budget hn)
    · have ha : 1 ≤ a := by omega
      have h1 : ell ^ 2 ≤ Nat.card X := by rw [hd]; exact hmono a ha
      have h2 : 2 * ell + 2 ≤ Nat.card X := by nlinarith
      refine budget_of_gap_two (by omega) hk1 ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ htop) 3).trans ?_)
      exact SmallFibreComponentClassWreathGapNumerics.binary_far_product_cube_gap _ ell _ hell5 hcube h2

/-- The budget for a primitive group with nonabelian socle. -/
theorem nonaffine_budget {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (D : NonaffineData G X) (h : SimpleData D.Simple) (hn : 5 ≤ Nat.card X) :
    Budget (Nat.card X) (Nat.card (ConjClasses G)) := by
  obtain ⟨ell, hell⟩ := exists_leastProperIndex D.Simple
  obtain ⟨K₀, hK₀, hi₀⟩ := hell.1
  have hell5 : 5 ≤ ell := by
    rw [← hi₀]
    exact nonabelianSimple_proper_index_five_le
      (fun hc => D.noncommutative (isMulCommutative_iff.mpr hc)) K₀ hK₀
  exact nonaffine_core D hn ell hell5 hell.2 (by rw [← hi₀]; exact h.cube K₀ hK₀) (h.square ell hell) h.budget

theorem nonaffine_budget_of_bounded {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] (D : NonaffineData G X) (h : BoundedData D.Simple) (hn : 5 ≤ Nat.card X) :
    Budget (Nat.card X) (Nat.card (ConjClasses G)) := by
  obtain ⟨b, B, hb5, hindex, hB, hbudget, hsq⟩ := h
  refine nonaffine_core D hn b hb5 hindex ?_ hsq fun K hK =>
    Or.inl (budget_of_le (hindex K hK) hb5 (budget_mono hB hbudget))
  have h1 := strong_of_budget (budget_mono hB hbudget)
  have h2 := Nat.pow_le_pow_right (show 0 < 5 by decide) (Nat.le_succ b)
  simp only [Nat.succ_eq_add_one] at h2
  omega

theorem BoundedData.congr {S T : Type} [Group S] [Group T] [Finite S] (e : S ≃* T) (h : BoundedData T) :
    BoundedData S := by
  obtain ⟨b, B, hb5, hindex, hB, hbudget, hsq⟩ := h
  refine ⟨b, B, hb5, fun K hK => ?_, (component_congr e).trans_le hB, hbudget,
    hsq.trans_eq (Nat.card_congr e.toEquiv).symm⟩
  have hm : K.map e.toMonoidHom ≠ ⊤ := by
    intro ht
    apply hK
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    exact ht.trans (Subgroup.map_top_of_surjective e.toMonoidHom e.surjective).symm
  exact (hindex _ hm).trans_eq (K.index_map_equiv e)

end SymmetricSubgroupAsymptotics.PrimitiveNonaffineBudget
