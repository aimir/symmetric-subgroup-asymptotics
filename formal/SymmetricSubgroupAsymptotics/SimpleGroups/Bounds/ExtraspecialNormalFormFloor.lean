import SymmetricSubgroupAsymptotics.SimpleGroups.PerfectExtraspecialFloor
import CFSG.Certificates.ExtraspecialNormalForm
import CFSG.Monster.Existence.TwoB

/-! The index bound for a simple group with a perfect subgroup `M` that normalizes an extraspecial 2-group given by
generators and a form `c`, when every nonzero vector is non-orthogonal to one of its images under finitely many matrices
realized in `M`. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ExtraspecialNormalFormFloor
open CFSG.Certificates SimpleIndexFloor

variable {G : Type} [Group G] {k : ℕ} {z : G} {q : Fin k → G} {c : Fin k → Fin k → ZMod 2}

/-- `g` acts on the coordinates by `b`. -/
def Acts (z : G) (q : Fin k → G) (g : G) (b : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  ∀ s v, ∃ t, g * ExtraspecialNF.nf z q s v * g⁻¹ = ExtraspecialNF.nf z q t (Matrix.vecMul v b)

theorem acts_of (h : ExtraspecialNF.Rel z q c) {g : G} (hz : z * g = g * z) (b : Fin k → Fin k → ZMod 2)
    (hg : ∀ v, ∃ t, g * ExtraspecialNF.nf z q 0 v * g⁻¹ = ExtraspecialNF.nf z q t fun j => ∑ i, v i * b i j) :
    Acts z q g (Matrix.of b) := by
  intro s v
  obtain ⟨t, ht⟩ := hg v
  have h1 : ExtraspecialNF.nf z q s v = z ^ s.val * ExtraspecialNF.nf z q 0 v := by simp [ExtraspecialNF.nf]
  have hc : Commute g (z ^ s.val) := (show Commute g z from hz.symm).pow_right _
  have h3 : g * ExtraspecialNF.nf z q s v * g⁻¹ =
      ExtraspecialNF.nf z q s 0 * ExtraspecialNF.nf z q t (fun j => ∑ i, v i * b i j) := by
    rw [h1, ← ht, ← mul_assoc, hc.eq, ExtraspecialNF.nf_zero_vec]
    simp only [mul_assoc]
  exact ⟨_, h3.trans (by
    rw [ExtraspecialNF.nf_mul_nf h, zero_add]
    rfl)⟩

theorem Acts.mul {g h : G} {a b m : Matrix (Fin k) (Fin k) (ZMod 2)} (hg : Acts z q g a) (hh : Acts z q h b)
    (hm : a * b = m) : Acts z q (h * g) m := by
  intro s v
  obtain ⟨t, ht⟩ := hg s v
  obtain ⟨u, hu⟩ := hh t (Matrix.vecMul v a)
  refine ⟨u, ?_⟩
  rw [Matrix.vecMul_vecMul, hm] at hu
  rw [← hu, ← ht]
  group

variable {Q M : Subgroup G}

theorem central_of_normal (h : ExtraspecialNF.Rel z q c) (hz1 : z ≠ 1) (hsymm : ∀ i j, c i j = c j i)
    (hdiag : ∀ i, c i i = 0) (hQ : Q = Subgroup.closure (insert z (Set.range q))) {J : Type*}
    {f : J → Matrix (Fin k) (Fin k) (ZMod 2)}
    (hf : ∀ v : Fin k → ZMod 2, v ≠ 0 → ∃ j, ExtraspecialNF.bil c v (Matrix.vecMul v (f j)) ≠ 0)
    (hacts : ∀ j, ∃ g ∈ M, Acts z q g (f j)) (W : Subgroup M) (hW : W.Normal) (hWQ : W ≤ Q.subgroupOf M)
    (hab : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a) (w : M) (hw : w ∈ W) (u : M) (hu : u ∈ Q.subgroupOf M) :
    u * w = w * u := by
  subst hQ
  obtain ⟨s, v, hv⟩ := (ExtraspecialNF.mem_closure_iff h).mp (Subgroup.mem_subgroupOf.mp (hWQ hw))
  by_cases h0 : v = 0
  · have h1 : (w : G) = z ^ s.val := by rw [← hv, h0, ExtraspecialNF.nf_zero_vec]
    have h2 : Commute z (u : G) := ExtraspecialNF.commute_of_mem_closure h (Subgroup.mem_subgroupOf.mp hu)
    refine Subtype.ext ?_
    change (u : G) * w = w * u
    rw [h1]
    exact (h2.symm.pow_right _).eq
  · exfalso
    obtain ⟨j, hj⟩ := hf v h0
    obtain ⟨g, hgM, hg⟩ := hacts j
    obtain ⟨t, ht⟩ := hg s v
    have h1 := hab w hw _ (hW.conj_mem w hw ⟨g, hgM⟩)
    have h2 : (w : G) * (g * w * g⁻¹) = g * w * g⁻¹ * w := congrArg Subtype.val h1
    rw [← hv, ht] at h2
    have h3 := ExtraspecialNF.commutator_eq_zpow h hsymm hdiag s t v (Matrix.vecMul v (f j))
    rw [commutatorElement_eq_one_iff_mul_comm.mpr h2] at h3
    have h4 : ExtraspecialNF.bil c v (Matrix.vecMul v (f j)) = 1 :=
      (ExtraspecialNF.zmod_two_cases _).resolve_left hj
    rw [h4] at h3
    exact hz1 (by simpa [ZMod.val_one] using h3.symm)

theorem floor {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (e : G ≃* S) (h : ExtraspecialNF.Rel z q c)
    (hz1 : z ≠ 1) (hsymm : ∀ i j, c i j = c j i) (hdiag : ∀ i, c i i = 0)
    (hQ : Q = Subgroup.closure (insert z (Set.range q))) {J : Type*} {f : J → Matrix (Fin k) (Fin k) (ZMod 2)}
    (hf : ∀ v : Fin k → ZMod 2, v ≠ 0 → ∃ j, ExtraspecialNF.bil c v (Matrix.vecMul v (f j)) ≠ 0)
    (hacts : ∀ j, ∃ g ∈ M, Acts z q g (f j)) (hQM : Q ≤ M) (hperf : Group.IsPerfect M)
    (hnorm : (Q.subgroupOf M).Normal) (hex : CFSG.IsExtraspecialPGroup 2 Q) {n b : ℕ}
    (hcard : Nat.card Q = 2 ^ (2 * n + 1)) (h1 : b ≤ 5 * 2 ^ (n + 1)) (h2 : b ≤ 2 ^ (2 * n + 1)) : Floor S b := by
  have : Finite G := Finite.of_equiv S e.symm.toEquiv
  let eQ : Q.subgroupOf M ≃* Q := Subgroup.subgroupOfEquivOfLe hQM
  exact PerfectExtraspecialFloor.floor (Q := Q.subgroupOf M) Nat.prime_two
    (CFSG.Monster.Existence.IsExtraspecialPGroup.of_mulEquiv eQ.symm hex)
    ((Nat.card_congr eQ.toEquiv).trans hcard) (central_of_normal h hz1 hsymm hdiag hQ hf hacts) h1 h2
    (e.toMonoidHom.comp M.subtype) (e.injective.comp M.subtype_injective)

end SymmetricSubgroupAsymptotics.ExtraspecialNormalFormFloor
