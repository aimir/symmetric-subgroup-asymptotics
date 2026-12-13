import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNThreeLocalTables
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.ExtraspecialKernelFloor

/-! A simple group that contains a copy of the presented group `hn3Cover` of order 58320 has no proper subgroup of
index below 135. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HNThreeLocalFloor
open Subgroup SimpleIndexFloor HNThreeLocalTables CFSG.CosetTable CFSG.Sporadic.Recognition.HNMult3
  CFSG.Sporadic.Recognition.CoverRecipe

/-- The homomorphism from the presented group given by three elements that satisfy the relations. -/
def hom {X : Type*} [Group X] (g : Fin 3 → X) (hR : ∀ r ∈ hn3Rels, FreeGroup.lift g (FreeGroup.mk r) = 1)
    (hw : ∀ i, FreeGroup.lift g (FreeGroup.mk (hn3Cw i)) = g i) (hp : ∀ i, hn3Ord i ≠ 0 → g i ^ hn3Ord i = 1) :
    PG 3 hn3Cover →* X :=
  PresentedGroup.toGroup (f := g) fun r hr => by
    obtain ⟨w, hwm, rfl⟩ := List.mem_map.1 hr
    exact lift_cover₃_eq_one hR hw hp w hwm

theorem hom_mk {X : Type*} [Group X] {g : Fin 3 → X} {hR hw hp} (w : FreeGroup (Fin 3)) :
    hom g hR hw hp (PresentedGroup.mk _ w) = FreeGroup.lift g w := rfl

theorem floor {S A : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group A] (j : S →* A) (hj : Function.Injective j)
    (a : Fin 3 → A) (ha : ∀ i, a i ∈ j.range) (hR : ∀ r ∈ hn3Rels, FreeGroup.lift a (FreeGroup.mk r) = 1)
    (hw : ∀ i, FreeGroup.lift a (FreeGroup.mk (hn3Cw i)) = a i) (hp : ∀ i, hn3Ord i ≠ 0 → a i ^ hn3Ord i = 1)
    (hcard : 58320 ≤ Nat.card (closure (Set.range a))) (hfin : Finite (PG 3 hn3Cover))
    (hle : Nat.card (PG 3 hn3Cover) ≤ 58320) : Floor S 135 := by
  choose s hs using ha
  have hlift : ∀ w, j (FreeGroup.lift s w) = FreeGroup.lift a w := fun w => by
    have : j.comp (FreeGroup.lift s) = FreeGroup.lift a := FreeGroup.ext_hom _ _ fun i => by simp [hs]
    exact DFunLike.congr_fun this w
  let ι : PG 3 hn3Cover →* S := hom s (fun r hr => hj (by rw [hlift, hR r hr, map_one]))
    (fun i => hj (by rw [hlift, hw i, hs])) (fun i hi => hj (by rw [map_pow, hs, hp i hi, map_one]))
  have hcl : closure (Set.range a) ≤ (j.comp ι).range := by
    rw [closure_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨PresentedGroup.mk _ (FreeGroup.of i), ?_⟩
    change j (FreeGroup.lift s (FreeGroup.of i)) = a i
    rw [hlift, FreeGroup.lift_apply_of]
  have hfr : Finite (j.comp ι).range := Finite.of_surjective _ (j.comp ι).rangeRestrict_surjective
  have hrange : Nat.card (PG 3 hn3Cover) ≤ Nat.card (j.comp ι).range :=
    (hle.trans hcard).trans (Nat.card_le_card_of_injective _ (inclusion_injective hcl))
  have hinj : Function.Injective (j.comp ι) := by
    have hb : Function.Bijective (j.comp ι).rangeRestrict :=
      (Nat.bijective_iff_surjective_and_card _).mpr ⟨(j.comp ι).rangeRestrict_surjective,
        le_antisymm hrange (Nat.card_le_card_of_surjective _ (j.comp ι).rangeRestrict_surjective)⟩
    intro x y h
    exact hb.1 (Subtype.ext h)
  have hι : Function.Injective ι := fun x y h => hinj (congrArg j h)
  have hN : Nat.card (PG 3 hn3Cover) = 58320 :=
    le_antisymm hle (hcard.trans ((Nat.card_le_card_of_injective _ (inclusion_injective hcl)).trans
      (Nat.card_le_card_of_surjective _ (j.comp ι).rangeRestrict_surjective)))
  let ψ := hom psi psi_rels psi_comm psi_pow
  let φ := hom phi phi_rels phi_comm phi_pow
  let el : List ℕ → PG 3 hn3Cover := fun c => PresentedGroup.mk _ (FreeGroup.mk (ofCodes3 c))
  have hker : ∀ c ∈ kernelCodes, ψ (el c) = 1 := psi_kernel
  have hK : Nat.card ψ.ker = 3 ^ (2 * 2 + 1) := by
    refine ExtraspecialKernelFloor.card_ker (a := 240) (b := 243) ψ φ (hN.trans_le (by decide)) (fun i hi => ?_)
      (fun i hi => ?_)
    · obtain ⟨k, h | h⟩ := psi_descent i hi
      · refine ⟨PresentedGroup.mk _ (FreeGroup.of k), ?_⟩
        rw [show ψ (PresentedGroup.mk _ (FreeGroup.of k)) = psi k from FreeGroup.lift_apply_of]
        exact h
      · refine ⟨(PresentedGroup.mk _ (FreeGroup.of k))⁻¹, ?_⟩
        rw [map_inv, show ψ (PresentedGroup.mk _ (FreeGroup.of k)) = psi k from FreeGroup.lift_apply_of]
        exact h
    · obtain ⟨c, hc, h | h⟩ := phi_descent i hi
      · exact ⟨el c, hker c hc, h⟩
      · exact ⟨(el c)⁻¹, ψ.ker.inv_mem (hker c hc), by rw [map_inv]; exact h⟩
  have ht : φ ((PresentedGroup.mk _ (FreeGroup.of 1) : PG 3 hn3Cover) ^ 11664) =
      FreeGroup.lift phi (FreeGroup.mk (ofCodes3 [2, 2, 2, 2])) := by
    rw [map_pow, show φ (PresentedGroup.mk _ (FreeGroup.of 1)) = phi 1 from FreeGroup.lift_apply_of,
      show 11664 = 10 * 1166 + 4 from rfl, pow_add, pow_mul, phi_one_pow, one_pow, one_mul]
    exact Equiv.ext fun x => (lift_apply phi (ofCodes3 [2, 2, 2, 2]) x).symm
  refine ExtraspecialKernelFloor.floor ι hι ψ φ (t := (PresentedGroup.mk _ (FreeGroup.of 1)) ^ 11664)
    (u := el [0, 2, 4, 0, 2, 4]) (v := el [0, 2, 2, 2, 0, 3, 3]) (p := 3) (n := 2) (r := 5) (k := 1) Nat.prime_three
    Nat.prime_five (by decide) CoprimeExtraspecialFloor.order_three_five ?_ hK (hker _ (by decide)) (hker _ (by decide))
    ?_ noncomm_v (by decide) (by decide)
  · rw [← pow_mul, show 11664 * 5 ^ 1 = 58320 by norm_num, ← hN]
    exact pow_card_eq_one'
  · rw [ht]
    exact noncomm_t

end SymmetricSubgroupAsymptotics.HNThreeLocalFloor
