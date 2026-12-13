import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNonaffineBudget
import SymmetricSubgroupAsymptotics.Analysis.NumericalOuterTwoTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGConjugacyMinimumIndexBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.HeisLocalDegreeBound

/-! `BoundedData` of a simple group `G` from facts about an isomorphic group `H`: its order, a bound for its
outer automorphism group, and a lower bound for the proper indices. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SporadicBoundedData
open PrimitiveSocleRawStructure PrimitiveNonaffineBudget StrongClassBoundPrimitiveReduction

theorem center_eq_bot {G : Type} [Group G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G) :
    Subgroup.center G = ⊥ := by
  rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exact absurd ⟨⟨fun a b => (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b : b ∈ Subgroup.center G) a)⟩⟩ hn

theorem index_transport {G H : Type} [Group G] [Group H] (e : G ≃* H) {b : ℕ}
    (h : ∀ K : Subgroup H, K ≠ ⊤ → b ≤ K.index) (K : Subgroup G) (hK : K ≠ ⊤) : b ≤ K.index := by
  have hm : K.map e.toMonoidHom ≠ ⊤ := by
    intro ht
    apply hK
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [ht, Subgroup.map_top_of_surjective _ e.surjective]
  have h1 := h _ hm
  exact h1.trans_eq (Subgroup.index_map_equiv K e)

/-- The class number is bounded by the order divided by the least index. -/
theorem of_index {G H : Type} [Group G] [Group H] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* H) (N o b : ℕ) (hcard : Nat.card H = N)
    (hout : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer H) ≤ o)
    (hindex : ∀ K : Subgroup G, K ≠ ⊤ → b ≤ K.index) (hb : 5 ≤ b) (hbudget : Budget b ((N / b + 1) * o))
    (hsq : b ^ 2 < N) : BoundedData G := by
  have hG : Nat.card G = N := (Nat.card_congr e.toEquiv).trans hcard
  refine ⟨b, (N / b + 1) * o, hb, hindex, ?_, hbudget, hG ▸ hsq⟩
  refine Nat.mul_le_mul ?_ (NumericalOuterTwoTransport.outer_card_le_of_actual_equiv e hout)
  exact hG ▸ CFSGConjugacyMinimumIndexBound.class_card_le_div_add_one b (by omega) (center_eq_bot hn) hindex

open CFSG.AGLEmbeddingD2 in
theorem index_of_heisLocal {G H : Type} [Group G] [Group H] [Finite G] [IsSimpleGroup G] (e : G ≃* H) {p : ℕ}
    (hp : p.Prime) {R : Subgroup H} (h : HeisLocal p R) (K : Subgroup G) (hK : K ≠ ⊤) :
    min (2 * p ^ 2) (p ^ 3) ≤ K.index := by
  have : Finite H := Finite.of_equiv G e.toEquiv
  obtain ⟨hcard, -, -, hZ, hcomm, hexp, -, t, ht, m, -, -, hm, -, -, -, -, hline⟩ := h.map e.symm
  refine le_trans ?_ (HeisLocalDegreeBound.le_index_of_order_cube hp hcard hZ hcomm hexp ht hline K hK)
  exact min_le_min_right _ (Nat.mul_le_mul_right _ hm)

open CFSG.AGLEmbeddingD2 in
theorem index_of_heisLocalEq {G H : Type} [Group G] [Group H] [Finite G] [IsSimpleGroup G] (e : G ≃* H) {p : ℕ}
    (hp : p.Prime) {R : Subgroup H} (h : HeisLocalEq p R) (K : Subgroup G) (hK : K ≠ ⊤) :
    min (2 * p ^ 2) (p ^ 3) ≤ K.index := by
  have : Finite H := Finite.of_equiv G e.toEquiv
  obtain ⟨hcard, -, hZ, hcomm, hexp, -, t, ht, m, -, -, hm, -, -, -, -, hline⟩ := h.map e.symm
  refine le_trans ?_ (HeisLocalDegreeBound.le_index_of_order_cube hp hcard hZ hcomm hexp ht hline K hK)
  exact min_le_min_right _ (Nat.mul_le_mul_right _ hm)

open CFSG.AGLEmbeddingD2 in
/-- The form for AxiomMath's native groups: instances of `H` are never searched for. -/
theorem index_of_heisLocal_sylow {G H : Type} [Group G] [Group H] [Finite G] [IsSimpleGroup G] (e : G ≃* H)
    {p : ℕ} (hp : p.Prime) (h : ∀ P : Sylow p H, HeisLocal p (P : Subgroup H)) (K : Subgroup G) (hK : K ≠ ⊤) :
    min (2 * p ^ 2) (p ^ 3) ≤ K.index := by
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  exact index_of_heisLocal e hp (h P) K hK

open CFSG.AGLEmbeddingD2 in
theorem index_of_heisLocalEq_sylow {G H : Type} [Group G] [Group H] [Finite G] [IsSimpleGroup G] (e : G ≃* H)
    {p : ℕ} (hp : p.Prime) (h : ∀ P : Sylow p H, HeisLocalEq p (P : Subgroup H)) (K : Subgroup G) (hK : K ≠ ⊤) :
    min (2 * p ^ 2) (p ^ 3) ≤ K.index := by
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  exact index_of_heisLocalEq e hp (h P) K hK

end SymmetricSubgroupAsymptotics.SporadicBoundedData
