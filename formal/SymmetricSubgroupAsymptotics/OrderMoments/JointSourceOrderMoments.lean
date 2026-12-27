module

public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderWidth
public import SymmetricSubgroupAsymptotics.Capacity.FusionCentralPrefix

@[expose] public section

/-!
# Shared-source graph moments weighted by order

The shared-source graph of a tuple of maps on `J` projects onto `J`, so its order is at
least `|J|`. The graph injections of `JointSourceGraphs` therefore bound the moments weighted
by `|J|^s` by the order moments (`jointSourceHom_orderMoment_le` and its marked forms).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- A subgroup has order at least that of each of its images. -/
theorem card_le_card_of_map_eq {G G' : Type*} [Group G] [Group G'] {H : Subgroup G'}
    [Finite H] (f : G' →* G) {J : Subgroup G} (h : H.map f = J) :
    Nat.card J ≤ Nat.card H := by
  have hs := Nat.card_le_card_of_surjective _ (f.subgroupMap_surjective H)
  rwa [h] at hs

/-- A sum over a sigma type of a weight of the first coordinate. -/
theorem finsum_sigma_fst {A : Type*} [Fintype A] {B : A → Type*} [∀ a, Finite (B a)]
    (w : A → ℝ) : ∑ᶠ d : (Σ a, B a), w d.1 = ∑ a, w a * Nat.card (B a) := by
  rw [finsum_sigma_eq, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro a _
  letI := Fintype.ofFinite (B a)
  rw [finsum_eq_sum_of_fintype]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]

/-- A family of data on sources `J ≤ S_b`, injected into subgroups of `S_m` of order at least
`|J|`, has total weight at most the order moment of `S_m`. -/
theorem orderMoment_ge_of_injective {D : Type*} {m' : ℕ} (s m : ℕ)
    (src : D → Subgroup (Equiv.Perm (Fin m'))) (enc : D → Subgroup (Equiv.Perm (Fin m)))
    (henc : Function.Injective enc) (hcard : ∀ d, Nat.card (src d) ≤ Nat.card (enc d)) :
    ∑ᶠ d, (Nat.card (src d) : ℝ) ^ s ≤ orderMoment s m :=
  finsum_le_of_injective henc (fun _ => by positivity)
    (fun d => pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard d) s)

variable {A B : Type*} [Group A] [Group B]

theorem jointSourcePermutationGraph_card_ge {u : ℕ} (ρ : A →* Equiv.Perm (Fin u))
    (hρ : Function.Injective ρ) (π : A →* B) (hπ : Function.Surjective π) (b q : ℕ)
    (d : JointSourceMaps (Equiv.Perm (Fin b)) B q) :
    Nat.card d.1 ≤ Nat.card (jointSourcePermutationGraph ρ π b q d) := by
  letI : Finite A := Finite.of_injective ρ hρ
  have h1 : Nat.card (jointSourcePermutationGraph ρ π b q d) =
      Nat.card (jointSourceGraph π d) :=
    Subgroup.card_map_of_injective (jointDisjointFiniteAction_injective ρ hρ b q)
  rw [h1]
  exact card_le_card_of_map_eq _ (jointSourceGraph_source π hπ d)

/-- The weighted form of `jointSourceHom_moment_le`. -/
theorem jointSourceHom_orderMoment_le [Finite B] {u : ℕ}
    (ρ : A →* Equiv.Perm (Fin u)) (hρ : Function.Injective ρ)
    (π : A →* B) (hπ : Function.Surjective π) (s b q : ℕ) :
    ∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * (Nat.card (J →* B) : ℝ) ^ q ≤ orderMoment s (b + q * u) := by
  letI (J : Subgroup (Equiv.Perm (Fin b))) : Finite (J →* B) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have h := orderMoment_ge_of_injective s (b + q * u)
    (fun d : JointSourceMaps (Equiv.Perm (Fin b)) B q => d.1)
    (jointSourcePermutationGraph ρ π b q)
    (jointSourcePermutationGraph_injective ρ hρ π hπ b q)
    (jointSourcePermutationGraph_card_ge ρ hρ π hπ b q)
  refine le_of_eq_of_le ?_ h
  rw [finsum_sigma_fst (B := fun J : Subgroup (Equiv.Perm (Fin b)) => Fin q → (J →* B))
    (fun J => (Nat.card J : ℝ) ^ s)]
  apply Finset.sum_congr rfl
  intro J _
  rw [Nat.card_fun, Nat.card_fin]
  push_cast
  ring

/-- The weighted form of `jointSourceMarked_moment_le`. -/
theorem jointSourceMarked_orderMoment_le {M : Type*} [Group M] {u t : ℕ}
    (ρ : A →* Equiv.Perm (Fin u)) (hρ : Function.Injective ρ)
    (μ : M →* Equiv.Perm (Fin t)) (hμ : Function.Injective μ)
    (π : A →* B) (hπ : Function.Surjective π) (s b q : ℕ) :
    ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
      ((Nat.card (GroupEpimorphism J B) : ℝ) * Nat.card (J →* M)) ^ q
      ≤ orderMoment s (b + q * (u + t)) := by
  letI : Finite A := Finite.of_injective ρ hρ
  letI : Finite B := Finite.of_surjective π hπ
  letI : Finite M := Finite.of_injective μ hμ
  letI (J : Subgroup (Equiv.Perm (Fin b))) : Finite (J →* B) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI (J : Subgroup (Equiv.Perm (Fin b))) : Finite (J →* M) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hπ' : Function.Surjective (π.prodMap (MonoidHom.id M)) := by
    rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := hπ x
    exact ⟨(a, y), Prod.ext ha rfl⟩
  have h := orderMoment_ge_of_injective s (b + q * (u + t))
    (fun d : JointMarkedSourceMaps (Equiv.Perm (Fin b)) B M q => d.1)
    (jointMarkedPermutationGraph ρ μ π b q)
    (jointMarkedPermutationGraph_injective ρ hρ μ hμ π hπ b q)
    (fun d => jointSourcePermutationGraph_card_ge (jointAuxiliaryAction ρ μ)
      (jointAuxiliaryAction_injective ρ hρ μ hμ) (π.prodMap (MonoidHom.id M)) hπ' b q
      (jointMarkedSourceToMaps q d))
  refine le_of_eq_of_le ?_ h
  rw [finsum_sigma_fst
    (B := fun J : Subgroup (Equiv.Perm (Fin b)) => Fin q → (GroupEpimorphism J B × (J →* M)))
    (fun J => (Nat.card J : ℝ) ^ s)]
  apply Finset.sum_congr rfl
  intro J _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_prod]
  push_cast
  ring

/-- The weighted form of `jointSourceEpimorphism_binaryRank_moment_le`. -/
theorem jointSourceEpimorphism_binaryRank_orderMoment_le {u : ℕ}
    (ρ : A →* Equiv.Perm (Fin u)) (hρ : Function.Injective ρ)
    (π : A →* B) (hπ : Function.Surjective π) (s b c q : ℕ) :
    ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
      ((Nat.card (GroupEpimorphism J B) : ℝ) * 2 ^ (c * binaryCharacterRank J)) ^ q
      ≤ orderMoment s (b + q * (u + 2 * c)) := by
  have h := jointSourceMarked_orderMoment_le ρ hρ (binaryMarkerFiniteAction c)
    (binaryMarkerFiniteAction_injective c) π hπ s b q
  simpa only [binaryAbelianizationGroupHom_card, Module.finrank_pi,
    Fintype.card_fin, Nat.mul_comm, Nat.cast_pow, Nat.cast_ofNat] using h

/-- The weighted form of `fusionCentralPrefixWeight_moment_le`. -/
theorem fusionCentralPrefixWeight_orderMoment_le {u : ℕ}
    (ρ : A →* Equiv.Perm (Fin u)) (hρ : Function.Injective ρ)
    (π : A →* B) (hπ : Function.Surjective π) (s b c q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCentralPrefixWeight c J B ^ q) ≤
      orderMoment s (b + q * (u + 2 * c)) := by
  have h := jointSourceEpimorphism_binaryRank_orderMoment_le ρ hρ π hπ s b c q
  unfold fusionCentralPrefixWeight
  exact h

end SymmetricSubgroupAsymptotics.OrderMoments

end
