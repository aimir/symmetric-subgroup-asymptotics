import SymmetricSubgroupAsymptotics.SimpleGroups.SectionIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData

/-! Index bounds passed from a section to the whole group, for groups given up to isomorphism, and the resulting
class bound when the outer automorphism group is bounded directly. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SporadicSectionFloor
open SimpleIndexFloor SectionIndexFloor PrimitiveSocleRawStructure PrimitiveNonaffineBudget
open StrongClassBoundPrimitiveReduction

variable {G H T : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] [Group T]

/-- A subgroup of `H ≃* G` modulo its centre. -/
theorem of_central_quotient {m : ℕ} (hN : Nontrivial T) (hT : Floor T m) (e : H ≃* G) (C : Subgroup H)
    (f : (C ⧸ Subgroup.center C) ≃* T) : Floor G m := by
  refine floor_of_section hT (e.toMonoidHom.comp C.subtype)
    (f.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center C)))
    (f.surjective.comp (QuotientGroup.mk'_surjective _)) ?_
  rw [(MonoidHom.ker_eq_bot_iff _).mpr (e.injective.comp C.subtype_injective)]
  exact bot_le

/-- A subgroup of `H ≃* G` that maps onto `T`. -/
theorem of_surjective {m : ℕ} (hN : Nontrivial T) (hT : Floor T m) (e : H ≃* G) (C : Subgroup H)
    (f : C →* T) (hf : Function.Surjective f) : Floor G m := by
  refine floor_of_section hT (e.toMonoidHom.comp C.subtype) f hf ?_
  rw [(MonoidHom.ker_eq_bot_iff _).mpr (e.injective.comp C.subtype_injective)]
  exact bot_le

/-- A subgroup of `H ≃* G` isomorphic to `T`. -/
theorem of_subgroup {m : ℕ} (hN : Nontrivial T) (hT : Floor T m) (e : H ≃* G) (C : Subgroup H)
    (f : C ≃* T) : Floor G m :=
  of_surjective hN hT e C f.toMonoidHom f.surjective

omit [Finite G] in
theorem transport {m : ℕ} (e : G ≃* H) (h : Floor G m) : Floor H m :=
  fun K hK => SporadicBoundedData.index_transport e.symm h K hK

theorem nontrivial_of_equiv (e : G ≃* H) : Nontrivial H :=
  e.symm.toEquiv.nontrivial

/-- The class number is bounded by the order divided by the least index. -/
theorem boundedData (hn : ¬IsMulCommutative G) (N o b : ℕ) (hcard : Nat.card G = N)
    (hout : Nat.card (Outer G) ≤ o) (hindex : Floor G b) (hb : 5 ≤ b) (hbudget : Budget b ((N / b + 1) * o))
    (hsq : b ^ 2 < N) : BoundedData G := by
  refine ⟨b, (N / b + 1) * o, hb, hindex, Nat.mul_le_mul ?_ hout, hbudget, hcard ▸ hsq⟩
  exact hcard ▸ CFSGConjugacyMinimumIndexBound.class_card_le_div_add_one b (by omega)
    (SporadicBoundedData.center_eq_bot hn) hindex

end SymmetricSubgroupAsymptotics.SporadicSectionFloor
