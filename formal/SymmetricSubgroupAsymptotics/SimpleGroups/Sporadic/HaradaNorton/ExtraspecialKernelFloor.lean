import SymmetricSubgroupAsymptotics.SimpleGroups.CoprimeExtraspecialFloor

/-! `CoprimeExtraspecialFloor.floor` for a subgroup given as the kernel of a homomorphism on a group `N` inside the
simple group. Two actions of `N` and the order of `N` give the order of the kernel: if the image of `ψ` is
transitive on `a` points and the kernel on `b` points, and `N` has at most `b * a` elements, then the kernel has
exactly `b` elements. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ExtraspecialKernelFloor
open Subgroup SimpleIndexFloor

/-- In an action on `Fin n`, a subgroup whose elements move every nonzero point to a smaller one has at least `n`
elements. -/
theorem le_card_of_descent {N : Type*} [Group N] {n : ℕ} [NeZero n] (φ : N →* Equiv.Perm (Fin n)) (V : Subgroup N) [Finite V]
    (h : ∀ i : Fin n, i ≠ 0 → ∃ g ∈ V, φ g i < i) : n ≤ Nat.card V := by
  have hall : ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) = m → ∃ g ∈ V, φ g i = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases h0 : i = 0
      · exact ⟨1, V.one_mem, by rw [map_one, h0]; rfl⟩
      · obtain ⟨g, hg, hlt⟩ := h i h0
        obtain ⟨g', hg', h'⟩ := ih (φ g i : ℕ) (hi ▸ hlt) (φ g i) rfl
        exact ⟨g' * g, V.mul_mem hg' hg, by rw [map_mul, Equiv.Perm.mul_apply, h']⟩
  have hsurj : Function.Surjective fun g : V => φ (g : N) 0 := by
    intro i
    obtain ⟨g, hg, h'⟩ := hall i i rfl
    refine ⟨⟨g⁻¹, V.inv_mem hg⟩, ?_⟩
    change φ g⁻¹ 0 = i
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, h']
  have := Nat.card_le_card_of_surjective _ hsurj
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this

theorem card_ker {N : Type*} [Group N] [Finite N] {a b : ℕ} [NeZero a] [NeZero b] (ψ : N →* Equiv.Perm (Fin a))
    (φ : N →* Equiv.Perm (Fin b)) (hN : Nat.card N ≤ b * a) (hψ : ∀ i : Fin a, i ≠ 0 → ∃ g, ψ g i < i)
    (hφ : ∀ i : Fin b, i ≠ 0 → ∃ g ∈ ψ.ker, φ g i < i) : Nat.card ψ.ker = b := by
  have h1 : b ≤ Nat.card ψ.ker := le_card_of_descent φ ψ.ker hφ
  have h2 : a ≤ Nat.card ψ.range := by
    refine le_card_of_descent ψ.range.subtype ⊤ (fun i hi => ?_) |>.trans_eq (Nat.card_congr topEquiv.toEquiv)
    obtain ⟨g, hg⟩ := hψ i hi
    exact ⟨⟨ψ g, g, rfl⟩, mem_top _, hg⟩
  have h3 : Nat.card ψ.ker * Nat.card ψ.range = Nat.card N := by
    rw [← index_ker, card_mul_index]
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  refine le_antisymm ?_ h1
  by_contra hlt
  push Not at hlt
  have : b * a < Nat.card ψ.ker * Nat.card ψ.range :=
    (Nat.mul_lt_mul_of_pos_right hlt ha).trans_le (Nat.mul_le_mul_left _ h2)
  omega

theorem floor {S N H K : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group N] [Group H] [Group K]
    (ι : N →* S) (hι : Function.Injective ι) (ψ : N →* H) (φ : N →* K) {t u v : N} {p n r k b : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : r.Coprime p) (ho : CoprimeExtraspecialFloor.Order p n r) (ht : t ^ r ^ k = 1)
    (hcard : Nat.card ψ.ker = p ^ (2 * n + 1)) (hu : ψ u = 1) (hv : ψ v = 1) (hut : φ u * φ t ≠ φ t * φ u)
    (huv : φ u * φ v ≠ φ v * φ u) (h1 : b ≤ r * p ^ (n + 1)) (h2 : b ≤ p ^ (2 * n + 1)) : Floor S b := by
  have hne : ∀ x y : N, φ x * φ y ≠ φ y * φ x → ι x * ι y ≠ ι y * ι x := by
    intro x y h h'
    rw [← map_mul, ← map_mul] at h'
    exact h (by rw [← map_mul, ← map_mul, hι h'])
  refine CoprimeExtraspecialFloor.floor (ψ.ker.map ι) (t := ι t) (k := k) hp hr hpr ho ?_ ?_ ?_ ?_ ?_ h1 h2
  · rw [← map_pow, ht, map_one]
  · rw [← hcard, Nat.card_congr (ψ.ker.equivMapOfInjective ι hι).toEquiv]
  · rw [mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨t * y * t⁻¹, ψ.normal_ker.conj_mem y hy t, by simp⟩
    · rintro ⟨y, hy, hxy⟩
      refine ⟨t⁻¹ * y * t, by simpa using ψ.normal_ker.conj_mem y hy t⁻¹, ?_⟩
      rw [map_mul, map_mul, hxy, map_inv]
      group
  · exact ⟨ι u, mem_map_of_mem ι hu, hne u t hut⟩
  · exact ⟨ι u, mem_map_of_mem ι hu, ι v, mem_map_of_mem ι hv, hne u v huv⟩

end SymmetricSubgroupAsymptotics.ExtraspecialKernelFloor
