import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-! Counting commuting pairs coset by coset. For a homomorphism `π : G →* T` with kernel `N`, the
number of commuting pairs of `G` over a pair `(s,t)` is at most `|N|` times a bound for the cosets
over `s`, and at most `|N|` times a bound for the cosets over `t`. This gives bounds for the class
number of `G` from the commuting pairs of `T`. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.CommutingCosetCount

variable {G : Type*} [Group G] [Fintype G]

/-- The number of elements of `N` that commute with `y`. -/
def cent (N : Subgroup G) (y : G) : ℕ :=
  (Finset.univ.filter fun n : G => n ∈ N ∧ Commute y n).card

/-- The left coset `xN` as a finset. -/
def coset (N : Subgroup G) (x : G) : Finset G := Finset.univ.filter fun y : G => x⁻¹ * y ∈ N

theorem mem_coset {N : Subgroup G} {x y : G} : y ∈ coset N x ↔ x⁻¹ * y ∈ N := by
  simp [coset]

/-- The number of `N`-classes in `xN` is at most `c`, written as a sum over the coset. -/
def CosetBound (N : Subgroup G) (x : G) (c : ℕ) : Prop :=
  ∑ y ∈ coset N x, cent N y ≤ c * Nat.card N

theorem CosetBound.mono {N : Subgroup G} {x : G} {c d : ℕ} (h : CosetBound N x c) (hcd : c ≤ d) :
    CosetBound N x d := le_trans h (Nat.mul_le_mul_right _ hcd)

theorem card_filter_mem (N : Subgroup G) :
    (Finset.univ.filter fun n : G => n ∈ N).card = Nat.card N := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_coset (N : Subgroup G) (x : G) : (coset N x).card = Nat.card N := by
  rw [← card_filter_mem N]
  refine Finset.card_bij' (fun y _ => x⁻¹ * y) (fun n _ => x * n) ?_ ?_ ?_ ?_
  · intro y hy; simpa using mem_coset.mp hy
  · intro n hn; exact mem_coset.mpr (by simpa using hn)
  · intro y _; simp
  · intro n _; simp

theorem cosetBound_of_forall_cent_le {N : Subgroup G} {x : G} {c : ℕ}
    (h : ∀ y ∈ coset N x, cent N y ≤ c) : CosetBound N x c := by
  refine (Finset.sum_le_card_nsmul _ _ c h).trans ?_
  rw [card_coset, smul_eq_mul, Nat.mul_comm]

/-- The elements of one coset of `N` that commute with `x` are at most as many as those of `N`. -/
theorem card_coset_commute_le (N : Subgroup G) (S : Finset G) (x : G)
    (hS : ∀ y ∈ S, ∀ z ∈ S, y⁻¹ * z ∈ N) :
    (S.filter fun y => Commute x y).card ≤ cent N x := by
  rcases (S.filter fun y => Commute x y).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  · rw [Finset.mem_filter] at hz
    refine Finset.card_le_card_of_injOn (fun y => z⁻¹ * y) ?_ ?_
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨hS z hz.1 y hy'.1, Commute.mul_right (Commute.inv_right hz.2) hy'.2⟩
    · intro y _ w _ h
      exact mul_left_cancel h

section Kernel
variable {T : Type*} [Group T] [Fintype T] (π : G →* T)

theorem card_fibre_le (F : T → ℕ) (hF : ∀ x, CosetBound π.ker x (F (π x))) (s t : T) :
    (Finset.univ.filter fun p : G × G => Commute p.1 p.2 ∧ π p.1 = s ∧ π p.2 = t).card ≤
      F s * Nat.card π.ker := by
  set P := Finset.univ.filter fun p : G × G => Commute p.1 p.2 ∧ π p.1 = s ∧ π p.2 = t
  by_cases hs : ∃ x, π x = s
  · obtain ⟨x, rfl⟩ := hs
    refine le_trans ?_ (hF x)
    have hmap : ∀ p ∈ P, p.1 ∈ coset π.ker x := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact mem_coset.mpr (by rw [MonoidHom.mem_ker, map_mul, map_inv, hp'.2.1, inv_mul_cancel])
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_le_sum fun y _ => ?_
    refine le_trans ?_ (card_coset_commute_le π.ker (Finset.univ.filter fun z => π z = t) y ?_)
    · refine Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hP := (Finset.mem_filter.mp hp'.1).2
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨hP.2.2, hp'.2 ▸ hP.1⟩
      · intro p hp q hq h
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        exact Prod.ext (hp'.trans hq'.symm) h
    · intro a ha b hb
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      rw [MonoidHom.mem_ker, map_mul, map_inv, ha', hb', inv_mul_cancel]
  · have : P = ∅ := Finset.filter_eq_empty_iff.mpr fun p _ hp => hs ⟨p.1, hp.2.1⟩
    rw [this, Finset.card_empty]; exact Nat.zero_le _

/-- Commuting pairs of `G`, counted over the commuting pairs of `T`. -/
theorem class_card_mul_card_le (F : T → ℕ) (hF : ∀ x, CosetBound π.ker x (F (π x))) :
    Nat.card (ConjClasses G) * Nat.card G ≤
      (∑ p ∈ Finset.univ.filter (fun p : T × T => Commute p.1 p.2), min (F p.1) (F p.2)) *
        Nat.card π.ker := by
  rw [← card_comm_eq_card_conjClasses_mul_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmap : ∀ p ∈ Finset.univ.filter (fun p : G × G => Commute p.1 p.2),
      (π p.1, π p.2) ∈ Finset.univ.filter (fun p : T × T => Commute p.1 p.2) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.map π⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  have key : ∀ m a b : ℕ, m ≤ a * Nat.card π.ker → m ≤ b * Nat.card π.ker →
      m ≤ min a b * Nat.card π.ker := by
    intro m a b ha hb
    rcases le_total a b with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  refine key _ _ _ ?_ ?_
  · refine le_trans (Finset.card_le_card ?_) (card_fibre_le π F hF q.1 q.2)
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hq := Prod.ext_iff.mp hp'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp'.1).2, hq.1, hq.2⟩
  · refine le_trans ?_ (card_fibre_le π F hF q.2 q.1)
    refine Finset.card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hq := Prod.ext_iff.mp hp'.2
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨(Finset.mem_filter.mp hp'.1).2.symm, hq.2, hq.1⟩

theorem card_eq_ker_mul (hπ : Function.Surjective π) :
    Nat.card G = Nat.card T * Nat.card π.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv]

theorem class_card_mul_top_le (hπ : Function.Surjective π) (F : T → ℕ)
    (hF : ∀ x, CosetBound π.ker x (F (π x))) :
    Nat.card (ConjClasses G) * Nat.card T ≤
      ∑ p ∈ Finset.univ.filter (fun p : T × T => Commute p.1 p.2), min (F p.1) (F p.2) := by
  have h := class_card_mul_card_le π F hF
  rw [card_eq_ker_mul π hπ, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h Nat.card_pos

/-- Two levels: `a` over the identity and `b` elsewhere. -/
theorem class_card_mul_top_le_two_levels (hπ : Function.Surjective π) (a b : ℕ)
    (h1 : ∀ x, π x = 1 → CosetBound π.ker x a) (h2 : ∀ x, π x ≠ 1 → CosetBound π.ker x b) :
    Nat.card (ConjClasses G) * Nat.card T ≤
      a + (Nat.card (ConjClasses T) * Nat.card T - 1) * b := by
  refine (class_card_mul_top_le π hπ (fun t => if t = 1 then a else b) ?_).trans ?_
  · intro x
    by_cases hx : π x = 1
    · simpa only [hx, if_true] using h1 x hx
    · simpa only [if_neg hx] using h2 x hx
  · have hmem : ((1, 1) : T × T) ∈ Finset.univ.filter (fun p : T × T => Commute p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Commute.one_left _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    refine Nat.add_le_add (by simp) ?_
    rw [← card_comm_eq_card_conjClasses_mul_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← Finset.card_erase_of_mem hmem, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    have hne := (Finset.mem_erase.mp hp).1
    by_cases h : p.1 = 1
    · have h' : p.2 ≠ 1 := fun h' => hne (Prod.ext h h')
      exact (min_le_right _ _).trans_eq (if_neg h')
    · exact (min_le_left _ _).trans_eq (if_neg h)

end Kernel

/-- Every coset of `N` contains at most `k(N)` classes of `N`. -/
theorem cosetBound_class (N : Subgroup G) (x : G) :
    CosetBound N x (Nat.card (ConjClasses N)) := by
  unfold CosetBound
  have hswap : ∑ y ∈ coset N x, cent N y =
      ∑ n ∈ Finset.univ.filter (fun n : G => n ∈ N), ((coset N x).filter fun y => Commute n y).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := coset N x) (t := Finset.univ.filter fun n : G => n ∈ N) (fun y n => Commute y n)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_filter] at h
    simp only [cent]
    rw [h]
    exact Finset.sum_congr rfl fun n _ =>
      congrArg Finset.card (Finset.filter_congr fun y _ => ⟨Commute.symm, Commute.symm⟩)
  rw [hswap, ← card_comm_eq_card_conjClasses_mul_card]
  have hle : ∀ n ∈ Finset.univ.filter (fun n : G => n ∈ N),
      ((coset N x).filter fun y => Commute n y).card ≤ cent N n := fun n _ =>
    card_coset_commute_le N _ n fun a ha b hb => by
      have h := N.mul_mem (N.inv_mem (mem_coset.mp ha)) (mem_coset.mp hb)
      simpa [mul_assoc] using h
  refine (Finset.sum_le_sum hle).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [cent]
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun p _ => if h : p.1 ∈ N ∧ p.2 ∈ N then ((⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : N × N) else 1)
    (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos (And.intro hp.1 hp.2.1)]
    exact Subtype.ext hp.2.2
  · rintro ⟨a, b⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a.2, b.2, congrArg Subtype.val hq⟩
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [dif_pos (And.intro hp.1 hp.2.1)]
  · rintro ⟨a, b⟩ _
    simp

/-- Coset bounds multiply along a homomorphism: the part of `N` in the kernel, and the image of `N`. -/
theorem cosetBound_mul {Q : Type*} [Group Q] [Fintype Q] (φ : G →* Q) (N : Subgroup G) (x : G)
    (c d : ℕ) (hc : ∀ y ∈ coset N x, CosetBound (N ⊓ φ.ker) y c)
    (hd : CosetBound (N.map φ) (φ x) d) : CosetBound N x (c * d) := by
  have hcent : ∀ y, cent N y ≤ cent (N ⊓ φ.ker) y * cent (N.map φ) (φ y) := by
    intro y
    have hmap : ∀ n ∈ Finset.univ.filter (fun n : G => n ∈ N ∧ Commute y n),
        φ n ∈ Finset.univ.filter (fun q : Q => q ∈ N.map φ ∧ Commute (φ y) q) := by
      intro n hn
      have h := (Finset.mem_filter.mp hn).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.mem_map_of_mem φ h.1, h.2.map φ⟩
    unfold cent
    rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.mul_comm, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_
    have h := card_coset_commute_le (N ⊓ φ.ker)
      (Finset.univ.filter fun n : G => n ∈ N ∧ φ n = q) y ?_
    · refine (Finset.card_le_card ?_).trans h
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
      exact ⟨⟨hn.1.1, hn.2⟩, hn.1.2⟩
    · intro a ha b hb
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      refine Subgroup.mem_inf.mpr ⟨N.mul_mem (N.inv_mem ha'.1) hb'.1, ?_⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, ha'.2, hb'.2, inv_mul_cancel]
  have hmap : ∀ y ∈ coset N x, φ y ∈ coset (N.map φ) (φ x) := by
    intro y hy
    refine mem_coset.mpr ?_
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem φ (mem_coset.mp hy)
  have hcardN : Nat.card N = Nat.card (N ⊓ φ.ker : Subgroup G) * Nat.card (N.map φ) := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (φ.comp N.subtype).ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (φ.comp N.subtype)).toEquiv,
      MonoidHom.range_comp, Subgroup.range_subtype] at h
    rw [h, Nat.mul_comm]
    congr 1
    refine Nat.card_congr ⟨fun n => ⟨n.1.1, n.1.2, n.2⟩, fun n => ⟨⟨n.1, n.2.1⟩, n.2.2⟩, ?_, ?_⟩
    · intro n; rfl
    · intro n; rfl
  unfold CosetBound at *
  calc ∑ y ∈ coset N x, cent N y
      ≤ ∑ y ∈ coset N x, cent (N ⊓ φ.ker) y * cent (N.map φ) (φ y) :=
        Finset.sum_le_sum fun y _ => hcent y
    _ = ∑ q ∈ coset (N.map φ) (φ x), ∑ y ∈ (coset N x).filter (fun y => φ y = q),
          cent (N ⊓ φ.ker) y * cent (N.map φ) (φ y) :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ q ∈ coset (N.map φ) (φ x), c * Nat.card (N ⊓ φ.ker : Subgroup G) * cent (N.map φ) q := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [Finset.sum_congr rfl (g := fun y => cent (N ⊓ φ.ker) y * cent (N.map φ) q)
          (fun y hy => by rw [(Finset.mem_filter.mp hy).2]), ← Finset.sum_mul]
        refine Nat.mul_le_mul_right _ ?_
        rcases ((coset N x).filter fun y => φ y = q).eq_empty_or_nonempty with h | ⟨z, hz⟩
        · rw [h, Finset.sum_empty]; exact Nat.zero_le _
        · have hz' := Finset.mem_filter.mp hz
          refine le_trans (Finset.sum_le_sum_of_subset ?_) (hc z hz'.1)
          intro y hy
          have hy' := Finset.mem_filter.mp hy
          refine mem_coset.mpr (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
          · have h := N.mul_mem (N.inv_mem (mem_coset.mp hz'.1)) (mem_coset.mp hy'.1)
            simpa [mul_assoc] using h
          · rw [MonoidHom.mem_ker, map_mul, map_inv, hz'.2, hy'.2, inv_mul_cancel]
    _ = c * Nat.card (N ⊓ φ.ker : Subgroup G) * ∑ q ∈ coset (N.map φ) (φ x), cent (N.map φ) q := by
        rw [Finset.mul_sum]
    _ ≤ c * Nat.card (N ⊓ φ.ker : Subgroup G) * (d * Nat.card (N.map φ)) := Nat.mul_le_mul_left _ hd
    _ = c * d * Nat.card N := by rw [hcardN]; ring

/-- Coset bounds may be checked in any subgroup containing `N` and `x`. -/
theorem cosetBound_of_subgroup (H N : Subgroup G) (hN : N ≤ H) (x : H) (c : ℕ)
    (h : CosetBound (N.subgroupOf H) x c) : CosetBound N (x : G) c := by
  have hcard : Nat.card (N.subgroupOf H) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN).toEquiv
  unfold CosetBound at *
  rw [← hcard]
  refine le_trans (le_of_eq ?_) h
  symm
  refine Finset.sum_bij (fun y _ => (y : G)) ?_ ?_ ?_ ?_
  · intro y hy
    have h1 : x⁻¹ * y ∈ N.subgroupOf H := mem_coset.mp hy
    have h2 : ((x⁻¹ * y : H) : G) ∈ N := h1
    exact mem_coset.mpr h2
  · intro y _ z _ hyz; exact Subtype.ext hyz
  · intro y hy
    have hy' := mem_coset.mp hy
    have hyH : y ∈ H := by simpa using H.mul_mem x.2 (hN hy')
    have h1 : x⁻¹ * (⟨y, hyH⟩ : H) ∈ N.subgroupOf H := hy'
    exact ⟨⟨y, hyH⟩, mem_coset.mpr h1, rfl⟩
  · intro y _
    unfold cent
    refine Finset.card_bij (fun n _ => (n : G)) ?_ ?_ ?_
    · intro n hn
      have hn' := (Finset.mem_filter.mp hn).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'.1, hn'.2.map H.subtype⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro n hn
      have hn' := (Finset.mem_filter.mp hn).2
      exact ⟨⟨n, hN hn'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'.1, Subtype.ext hn'.2⟩, rfl⟩

end SymmetricSubgroupAsymptotics.CommutingCosetCount
