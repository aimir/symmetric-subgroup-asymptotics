module

public import SymmetricSubgroupAsymptotics.GroupTheory.SemisimpleNormalChart
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Push

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics

section Subproduct

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, Group (S i)]

/-- A normal subgroup with a nontrivial coordinate contains that whole
factor. -/
theorem pi_mulSingle_mem_of_coordinate (hsimple : ∀ i, IsSimpleGroup (S i))
    (hZ : ∀ i, IsCenterless (S i)) (N : Subgroup (∀ i, S i)) (hN : N.Normal)
    {i : ι} (hi : ∃ y ∈ N, y i ≠ 1) (s : S i) : Pi.mulSingle i s ∈ N := by
  obtain ⟨y, hyN, hyi⟩ := hi
  obtain ⟨t, ht⟩ : ∃ t : S i, y i * t ≠ t * y i := by
    by_contra hall
    push Not at hall
    exact hyi (hZ i (y i) hall)
  let A : Subgroup (S i) := N.comap (MonoidHom.mulSingle S i)
  have hA : A.Normal := ⟨fun a ha g => by
    change Pi.mulSingle i (g * a * g⁻¹) ∈ N
    have : Pi.mulSingle i (g * a * g⁻¹) =
        Pi.mulSingle i g * Pi.mulSingle i a * (Pi.mulSingle i g)⁻¹ := by
      rw [Pi.mulSingle_mul, Pi.mulSingle_mul, Pi.mulSingle_inv]
    rw [this]
    exact hN.conj_mem _ ha _⟩
  let c : S i := y i * t * (y i)⁻¹ * t⁻¹
  have hc : c ∈ A := by
    change Pi.mulSingle i c ∈ N
    have heq : Pi.mulSingle i c =
        y * (Pi.mulSingle i t * y⁻¹ * (Pi.mulSingle i t)⁻¹) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [c, mul_assoc]
      · simp [Pi.mulSingle_eq_of_ne hj]
    rw [heq]
    exact N.mul_mem hyN (hN.conj_mem _ (N.inv_mem hyN) _)
  have hc1 : c ≠ 1 := by
    intro h1
    apply ht
    have : y i * t * (y i)⁻¹ * t⁻¹ = 1 := h1
    calc y i * t = (y i * t * (y i)⁻¹ * t⁻¹) * (t * y i) := by group
      _ = t * y i := by rw [this, one_mul]
  letI : A.Normal := hA
  rcases (hsimple i).eq_bot_or_eq_top_of_normal A with hbot | htop
  · exact absurd (hbot ▸ hc : c ∈ (⊥ : Subgroup (S i))) (by
      rw [Subgroup.mem_bot]
      exact hc1)
  · have : s ∈ A := htop ▸ Subgroup.mem_top s
    exact this

variable [Fintype ι]

/-- Normal subgroups of a finite product of centerless simple groups are
subproducts: membership is decided by the coordinates in the support. -/
theorem pi_normal_mem_iff (hsimple : ∀ i, IsSimpleGroup (S i))
    (hZ : ∀ i, IsCenterless (S i)) (N : Subgroup (∀ i, S i)) (hN : N.Normal)
    (x : ∀ i, S i) :
    x ∈ N ↔ ∀ i, (∀ y ∈ N, y i = 1) → x i = 1 := by
  constructor
  · intro hx i hi
    exact hi x hx
  · intro hx
    have key : ∀ s : Finset ι, ∀ x : ∀ i, S i, (∀ i ∉ s, x i = 1) →
        (∀ i, (∀ y ∈ N, y i = 1) → x i = 1) → x ∈ N := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro x hout _
        have : x = 1 := funext fun i => hout i (Finset.notMem_empty i)
        rw [this]
        exact N.one_mem
      | insert j t hjt ih =>
        intro x hout hsupp
        let x' : ∀ i, S i := x * (Pi.mulSingle j (x j))⁻¹
        have hx' : x = x' * Pi.mulSingle j (x j) := by simp [x']
        rw [hx']
        refine N.mul_mem (ih x' ?_ ?_) ?_
        · intro i hi
          by_cases hij : i = j
          · subst hij
            simp [x']
          · have := hout i (by simp [hij, hi])
            simp [x', Pi.mulSingle_eq_of_ne hij, this]
        · intro i hi
          by_cases hij : i = j
          · subst hij
            simp [x']
          · simp [x', Pi.mulSingle_eq_of_ne hij, hsupp i hi]
        · by_cases hxj : x j = 1
          · rw [hxj, Pi.mulSingle_one]
            exact N.one_mem
          · apply pi_mulSingle_mem_of_coordinate hsimple hZ N hN
            by_contra hall
            push Not at hall
            exact hxj (hsupp j hall)
    exact key Finset.univ x (fun i hi => absurd (Finset.mem_univ i) hi) hx

/-- Modulo a normal subgroup, an element commuting with everything lies in
the subgroup. -/
theorem pi_mem_of_commutators_mem (hsimple : ∀ i, IsSimpleGroup (S i))
    (hZ : ∀ i, IsCenterless (S i)) (N : Subgroup (∀ i, S i)) (hN : N.Normal)
    (x : ∀ i, S i) (hx : ∀ y : ∀ i, S i, x * y * x⁻¹ * y⁻¹ ∈ N) : x ∈ N := by
  rw [pi_normal_mem_iff hsimple hZ N hN]
  intro i hi
  apply hZ i
  intro t
  have h := hi _ (hx (Pi.mulSingle i t))
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same] at h
  calc x i * t = (x i * t * (x i)⁻¹ * t⁻¹) * (t * x i) := by group
    _ = t * x i := by rw [h, one_mul]

end Subproduct

/-! ## Distinct simple-quotient kernels are independent -/

/-- A proper normal subgroup of a finite product of centerless simple groups
is trivial on some coordinate. -/
theorem pi_normal_exists_trivial_coordinate {ι : Type*} [DecidableEq ι] [Fintype ι]
    (S : ι → Type*) [∀ i, Group (S i)] (hsimple : ∀ i, IsSimpleGroup (S i))
    (hZ : ∀ i, IsCenterless (S i)) (N : Subgroup (∀ i, S i)) (hN : N.Normal)
    (hne : N ≠ ⊤) : ∃ i, ∀ y ∈ N, y i = 1 := by
  by_contra hall
  push Not at hall
  apply hne
  rw [eq_top_iff]
  intro y _
  rw [pi_normal_mem_iff hsimple hZ N hN]
  intro i hi
  obtain ⟨z, hz, hzi⟩ := hall i
  exact absurd (hi z hz) hzi


end SymmetricSubgroupAsymptotics
