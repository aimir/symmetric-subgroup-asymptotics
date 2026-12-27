module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.RigiditySum
public import SymmetricSubgroupAsymptotics.Counting.CriticalOccurrenceQuotients

@[expose] public section

/-!
# The local quotients of the four critical actions

The binary quotients of the critical actions C2, V4, D8 and E8 have ranks 1, 2, 2 and 4. Their
kernels are trivial for C2 and V4, and the central flip for D8 and E8, which every normalizing
permutation centralizes. So the normalizers preserve the kernels (`criticalBinaryQuotients`).

A normalizing permutation acts trivially on the local quotient exactly when it lies in the local
group (`criticalLocalKernel_card`). For C2 and D8 the normalizer is the group itself. For V4 a
permutation commuting with all translations of the plane is a translation. For E8 a paired
permutation acting trivially on the quotient is a translation of the base on the first
coordinate, and its flip function has constant differences, hence is affine. So the index of the
local kernel in the normalizer is 1, 6, 1 and 12, at most 12 (`criticalNormalizer_card_le`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance criticalSymmetriesPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The central elements of the Heisenberg actions commute with every normalizing permutation. -/
theorem heisenberg_central_conj {m : ℕ} (hm : 0 < m) (g : BinaryHeisenberg m) (ha : g.a = 0)
    (hb : g.b = 0)
    (n : Subgroup.normalizer
      (heisenbergPermutationGroup m : Set (Equiv.Perm ((Fin m → ZMod 2) × ZMod 2)))) :
    (n : Equiv.Perm ((Fin m → ZMod 2) × ZMod 2)) * BinaryHeisenberg.action m g *
        (n : Equiv.Perm ((Fin m → ZMod 2) × ZMod 2))⁻¹ = BinaryHeisenberg.action m g := by
  have hn := heisenberg_normalizer_le_pairedCentralizer hm n.2
  have hc := Subgroup.mem_centralizer_singleton_iff.mp hn
  have hg : g = BinaryHeisenberg.central m (Multiplicative.ofAdd g.c) := by
    ext <;> simp [BinaryHeisenberg.central, ha, hb]
  have hz : g.c = 0 ∨ g.c = 1 := by
    have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact h _
  rcases hz with hz | hz
  · have h1 : BinaryHeisenberg.central m (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := map_one _
    rw [hg, hz, h1, map_one, mul_one, mul_inv_cancel]
  · rw [hg, hz, heisenberg_action_central_one, mul_inv_eq_iff_eq_mul]
    exact hc

/-- The local permutation of a critical coordinate. -/
theorem criticalLocalEquiv_d8_coe (g : BinaryHeisenberg 1) :
    ((criticalLocalEquiv .d8 g).1 : Equiv.Perm ((Fin 1 → ZMod 2) × ZMod 2)) =
      BinaryHeisenberg.action 1 g := rfl

theorem criticalLocalEquiv_e8_coe (g : BinaryHeisenberg 2) :
    ((criticalLocalEquiv .e8 g).1 : Equiv.Perm ((Fin 2 → ZMod 2) × ZMod 2)) =
      BinaryHeisenberg.action 2 g := rfl

theorem criticalLocalEquiv_v4_coe (g : Multiplicative (Fin 2 → ZMod 2)) :
    ((criticalLocalEquiv .v4 g).1 : Equiv.Perm (Fin 2 → ZMod 2)) = regularBinaryAction 2 g := rfl

/-- The binary quotients of the four critical actions. -/
def criticalBinaryQuotients : LocalBinaryQuotients criticalActionSubgroup where
  rank := criticalLocalRank
  quotient i := (criticalLocalQuotient i).comp (criticalLocalEquiv i).symm.toMonoidHom
  surjective i := (criticalLocalQuotient_surjective i).comp (criticalLocalEquiv i).symm.surjective
  ker_invariant := by
    intro i n u hu
    cases i with
    | c2 =>
      have hu' : (criticalLocalEquiv .c2).symm u = 1 := hu
      have h1 : u = 1 := by
        rw [← (criticalLocalEquiv .c2).apply_symm_apply u, hu', map_one]
      rw [h1, map_one, map_one]
    | v4 =>
      have hu' : (criticalLocalEquiv .v4).symm u = 1 := hu
      have h1 : u = 1 := by
        rw [← (criticalLocalEquiv .v4).apply_symm_apply u, hu', map_one]
      rw [h1, map_one, map_one]
    | d8 =>
      obtain ⟨ha, hb⟩ := (criticalLocalQuotient_d8_eq_one _).mp hu
      have hfix : normalizerConj CriticalActionKind.d8 n u = u := by
        apply Subtype.ext
        rw [normalizerConj_apply_coe]
        have hcoe : (u.1 : Equiv.Perm ((Fin 1 → ZMod 2) × ZMod 2)) =
            BinaryHeisenberg.action 1 ((criticalLocalEquiv .d8).symm u) :=
          (congrArg Subtype.val ((criticalLocalEquiv .d8).apply_symm_apply u)).symm
        rw [hcoe]
        exact heisenberg_central_conj (by norm_num) _ ha hb n
      rw [hfix]
      exact hu
    | e8 =>
      obtain ⟨ha, hb⟩ := (criticalLocalQuotient_e8_eq_one _).mp hu
      have hfix : normalizerConj CriticalActionKind.e8 n u = u := by
        apply Subtype.ext
        rw [normalizerConj_apply_coe]
        have hcoe : (u.1 : Equiv.Perm ((Fin 2 → ZMod 2) × ZMod 2)) =
            BinaryHeisenberg.action 2 ((criticalLocalEquiv .e8).symm u) :=
          (congrArg Subtype.val ((criticalLocalEquiv .e8).apply_symm_apply u)).symm
        rw [hcoe]
        exact heisenberg_central_conj (by norm_num) _ ha hb n
      rw [hfix]
      exact hu

theorem criticalBinaryQuotients_rank_pos (i : CriticalActionKind) :
    1 ≤ criticalBinaryQuotients.rank i := by
  cases i <;> decide

/-- The local quotient map of a critical action is injective on the conjugates of `u` when it
acts trivially: the conjugate has the same image. -/
theorem criticalQuotient_conj_eq {i : CriticalActionKind}
    {n : Subgroup.normalizer (criticalActionSubgroup i : Set (Equiv.Perm (criticalActionPoints i)))}
    (hn : localConjLinear criticalBinaryQuotients i n = LinearMap.id) (u : criticalActionSubgroup i) :
    criticalBinaryQuotients.quotient i (normalizerConj i n u) =
      criticalBinaryQuotients.quotient i u := by
  have h := localConjLinear_apply criticalBinaryQuotients i n u
  rw [hn, LinearMap.id_apply] at h
  exact Multiplicative.toAdd.injective h.symm

section Faithful

/-- A permutation of the plane commuting with all translations is a translation. -/
theorem mem_regular_of_commute {m : ℕ} (n : Equiv.Perm (Fin m → ZMod 2))
    (h : ∀ a, n * regularBinaryAction m a = regularBinaryAction m a * n) :
    n ∈ regularBinaryPermutationGroup m := by
  refine ⟨Multiplicative.ofAdd (n 0), ?_⟩
  apply Equiv.ext
  intro x
  have hx := Equiv.congr_fun (h (Multiplicative.ofAdd x)) 0
  change n (0 + x) = n 0 + x at hx
  rw [zero_add] at hx
  change x + n 0 = n x
  rw [hx, add_comm]

theorem v4_mem_of_localKernel
    {n : Subgroup.normalizer (criticalActionSubgroup .v4 : Set (Equiv.Perm (criticalActionPoints .v4)))}
    (hn : localConjLinear criticalBinaryQuotients .v4 n = LinearMap.id) :
    (n : Equiv.Perm (criticalActionPoints .v4)) ∈ criticalActionSubgroup .v4 := by
  apply mem_regular_of_commute
  intro a
  have h := criticalQuotient_conj_eq hn (criticalLocalEquiv .v4 a)
  have h' : normalizerConj CriticalActionKind.v4 n (criticalLocalEquiv .v4 a) =
      criticalLocalEquiv .v4 a := by
    have hinj : Function.Injective (criticalBinaryQuotients.quotient .v4) :=
      (criticalLocalEquiv .v4).symm.injective
    exact hinj h
  have hc := congrArg Subtype.val h'
  rw [normalizerConj_apply_coe, criticalLocalEquiv_v4_coe] at hc
  exact mul_inv_eq_iff_eq_mul.mp hc

/-- A normalizing permutation of the E8 action that acts trivially on the quotient conjugates each
group element to one with the same quotient coordinates. -/
theorem e8_conj_form
    {n : Subgroup.normalizer (criticalActionSubgroup .e8 : Set (Equiv.Perm (criticalActionPoints .e8)))}
    (hn : localConjLinear criticalBinaryQuotients .e8 n = LinearMap.id) (g : BinaryHeisenberg 2) :
    ∃ c' : ZMod 2, n.1 * (criticalLocalEquiv .e8 g).1 =
      (criticalLocalEquiv .e8 ⟨g.a, g.b, c'⟩).1 * n.1 := by
  obtain ⟨g', hg'⟩ : ∃ g' : BinaryHeisenberg 2, criticalLocalEquiv .e8 g' =
      normalizerConj CriticalActionKind.e8 n (criticalLocalEquiv .e8 g) :=
    (criticalLocalEquiv .e8).surjective _
  have h := criticalQuotient_conj_eq hn (criticalLocalEquiv .e8 g)
  rw [← hg'] at h
  change criticalLocalQuotient .e8 ((criticalLocalEquiv .e8).symm (criticalLocalEquiv .e8 g')) =
    criticalLocalQuotient .e8 ((criticalLocalEquiv .e8).symm (criticalLocalEquiv .e8 g)) at h
  rw [(criticalLocalEquiv .e8).symm_apply_apply g', (criticalLocalEquiv .e8).symm_apply_apply g] at h
  change Multiplicative.ofAdd (e8QuotientChart (g'.a, g'.b)) =
    Multiplicative.ofAdd (e8QuotientChart (g.a, g.b)) at h
  have hab := e8QuotientChart.injective (Multiplicative.ofAdd.injective h)
  have hg'' : g' = ⟨g.a, g.b, g'.c⟩ := by
    obtain ⟨a', b', c'⟩ := g'
    simp only [Prod.mk.injEq] at hab
    rw [hab.1, hab.2]
  refine ⟨g'.c, ?_⟩
  rw [← hg'', hg', normalizerConj_apply_coe, Subgroup.coe_inv, inv_mul_cancel_right]

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact h z

/-- An additive function on the binary plane is a dot product. -/
theorem additive_eq_binaryDot (L : (Fin 2 → ZMod 2) → ZMod 2)
    (hL : ∀ x y, L (x + y) = L x + L y) (x : Fin 2 → ZMod 2) :
    L x = binaryDot (fun i ↦ L (Pi.single i 1)) x := by
  let φ : (Fin 2 → ZMod 2) →+ ZMod 2 :=
    { toFun := L
      map_zero' := by
        have h := hL 0 0
        rw [add_zero] at h
        have h' : L 0 + L 0 = 0 := by
          have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
          exact h2 _
        rw [← h] at h'
        exact h'
      map_add' := hL }
  have hx : x = ∑ i, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  have hsingle : ∀ i, φ (Pi.single i (x i)) = L (Pi.single i 1) * x i := by
    intro i
    rcases zmod2_cases (x i) with h | h
    · rw [h, Pi.single_zero, map_zero, mul_zero]
    · rw [h, mul_one]
      rfl
  calc
    L x = φ x := rfl
    _ = ∑ i, φ (Pi.single i (x i)) := by rw [← map_sum, ← hx]
    _ = ∑ i, L (Pi.single i 1) * x i := Finset.sum_congr rfl fun i _ ↦ hsingle i
    _ = _ := rfl

theorem e8_mem_of_localKernel
    {n : Subgroup.normalizer (criticalActionSubgroup .e8 : Set (Equiv.Perm (criticalActionPoints .e8)))}
    (hn : localConjLinear criticalBinaryQuotients .e8 n = LinearMap.id) :
    (n : Equiv.Perm (criticalActionPoints .e8)) ∈ criticalActionSubgroup .e8 := by
  have hpair := heisenberg_normalizer_le_pairedCentralizer (m := 2) (by norm_num) n.2
  let N : Equiv.Perm ((Fin 2 → ZMod 2) × ZMod 2) := n.1
  let F : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) × ZMod 2 := fun x ↦ N (x, 0)
  -- Conjugating a translation gives a translation by the same vector, up to the flip.
  have htrans : ∀ a, ∃ c' : ZMod 2, ∀ x, F (x + a) = ((F x).1 + a, (F x).2 + c') := by
    intro a
    obtain ⟨c', hc⟩ := e8_conj_form hn ⟨a, 0, 0⟩
    refine ⟨c', fun x ↦ ?_⟩
    have he := Equiv.congr_fun hc ((x, 0) : (Fin 2 → ZMod 2) × ZMod 2)
    simp only [Equiv.Perm.mul_apply] at he
    change N (x + a, 0 + binaryDot 0 x + 0) =
      ((N (x, 0)).1 + a, (N (x, 0)).2 + binaryDot 0 (N (x, 0)).1 + c') at he
    simpa using he
  have hfst : ∀ x, (F x).1 = x + (F 0).1 := by
    intro x
    obtain ⟨c', hc⟩ := htrans x
    have h := congrArg Prod.fst (hc 0)
    rw [zero_add] at h
    rw [h, add_comm]
  let L : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ (F x).2 + (F 0).2
  have hL : ∀ x y, L (x + y) = L x + L y := by
    intro x y
    obtain ⟨c', hc⟩ := htrans y
    have h1 := congrArg Prod.snd (hc x)
    have h2 := congrArg Prod.snd (hc 0)
    rw [zero_add] at h2
    change (F (x + y)).2 + (F 0).2 = ((F x).2 + (F 0).2) + ((F y).2 + (F 0).2)
    rw [h1, h2]
    have key : ∀ p q c : ZMod 2, p + c + q = p + q + (q + c + q) := by decide
    exact key _ _ _
  have hsnd : ∀ x, (F x).2 = binaryDot (fun i ↦ L (Pi.single i 1)) x + (F 0).2 := by
    intro x
    rw [← additive_eq_binaryDot L hL x]
    change (F x).2 = ((F x).2 + (F 0).2) + (F 0).2
    rw [add_assoc, binary_add_self, add_zero]
  refine ⟨⟨(F 0).1, fun i ↦ L (Pi.single i 1), (F 0).2⟩, ?_⟩
  apply Equiv.ext
  rintro ⟨x, z⟩
  have hp := pairedCentralizer_apply ⟨N, hpair⟩ x z
  change ((x + (F 0).1, z + binaryDot (fun i ↦ L (Pi.single i 1)) x + (F 0).2) :
    (Fin 2 → ZMod 2) × ZMod 2) = N (x, z)
  rw [hp]
  change _ = ((F x).1, z + (F x).2)
  rw [hfst x, hsnd x, add_assoc]

/-- A normalizing permutation acts trivially on the local quotient exactly when it lies in the
local group. -/
theorem mem_of_localKernel (i : CriticalActionKind)
    {n : Subgroup.normalizer (criticalActionSubgroup i : Set (Equiv.Perm (criticalActionPoints i)))}
    (hn : localConjLinear criticalBinaryQuotients i n = LinearMap.id) :
    (n : Equiv.Perm (criticalActionPoints i)) ∈ criticalActionSubgroup i := by
  have hsmall : ∀ j : CriticalActionKind, criticalActionNormalizerOrder j = criticalActionOrder j →
      ∀ k : Subgroup.normalizer
        (criticalActionSubgroup j : Set (Equiv.Perm (criticalActionPoints j))),
        (k : Equiv.Perm (criticalActionPoints j)) ∈ criticalActionSubgroup j := by
    intro j hj k
    have heq : criticalActionSubgroup j = Subgroup.normalizer
        (criticalActionSubgroup j : Set (Equiv.Perm (criticalActionPoints j))) := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.le_normalizer)
      exact le_of_eq (by rw [criticalAction_normalizer_card, criticalAction_group_card, hj])
    exact heq.ge k.2
  cases i with
  | c2 => exact hsmall .c2 rfl n
  | v4 => exact v4_mem_of_localKernel hn
  | d8 => exact hsmall .d8 rfl n
  | e8 => exact e8_mem_of_localKernel hn

/-- The local kernel of each critical action is the local group. -/
theorem criticalLocalKernel_card (i : CriticalActionKind) :
    Nat.card (LocalKernel criticalBinaryQuotients i) = criticalActionOrder i := by
  apply le_antisymm
  · rw [← criticalAction_group_card i]
    exact Nat.card_le_card_of_injective
      (fun k ↦ ⟨k.1, mem_of_localKernel i k.2⟩)
      fun k k' h ↦ by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h')
  · rw [← criticalAction_group_card i]
    exact card_local_le_localKernel criticalBinaryQuotients i

/-- Every critical normalizer has at most twelve times as many elements as its local kernel. -/
theorem criticalNormalizer_card_le (i : CriticalActionKind) :
    Nat.card (Subgroup.normalizer
      (criticalActionSubgroup i : Set (Equiv.Perm (criticalActionPoints i)))) ≤
      12 * Nat.card (LocalKernel criticalBinaryQuotients i) := by
  rw [criticalAction_normalizer_card, criticalLocalKernel_card]
  cases i <;> decide

end Faithful

end SymmetricSubgroupAsymptotics
