import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.TwoGroupClosureTools
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FiniteTwoGroupTools

theorem normalizes_closure {G : Type*} [Group G] [Finite G]
    (g : G) (S : Set G)
    (hc : ∀ s ∈ S, g*s*g⁻¹ ∈ Subgroup.closure S) :
    g ∈ Subgroup.normalizer (Subgroup.closure S : Set G) := by
  let K := Subgroup.closure S
  have hmap : K.map (MulAut.conj g).toMonoidHom ≤ K := by
    change (Subgroup.closure S).map (MulAut.conj g).toMonoidHom ≤ Subgroup.closure S
    rw [MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨s,hs,rfl⟩
    exact hc s hs
  have hcard : Nat.card K ≤ Nat.card (K.map (MulAut.conj g).toMonoidHom) :=
    (Nat.card_congr (K.equivMapOfInjective (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).toEquiv).le
  have heq : K.map (MulAut.conj g).toMonoidHom = K :=
    Subgroup.eq_of_le_of_card_ge hmap hcard
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact hmap ⟨x,hx,rfl⟩
  · intro hx
    change (MulAut.conj g) x ∈ K at hx
    have hm : (MulAut.conj g) x ∈ K.map (MulAut.conj g).toMonoidHom := by rwa [heq]
    obtain ⟨y,hy,he⟩ := hm
    have hyx : y=x := (MulAut.conj g).injective he
    exact hyx ▸ hy

theorem extend_by_two_power {G : Type*} [Group G] [Finite G]
    (g : G) (S : Set G) (a b : ℕ) (hg : g^(2^a)=1)
    (hc : S.Pairwise Commute) (hp : ∀ x ∈ S,x^(2^b)=1)
    (hconj : ∀ x ∈ S,g*x*g⁻¹ ∈ Subgroup.closure S) :
    IsPGroup 2 (Subgroup.zpowers g ⊔ Subgroup.closure S : Subgroup G) := by
  have hgP := TwoGroupClosureTools.cyclic g a hg
  have hS := TwoGroupClosureTools.commuting_closure S b hc hp
  exact hgP.to_sup_of_normal_right' hS
    (Subgroup.zpowers_le.mpr (normalizes_closure g S hconj))
end SymmetricSubgroupAsymptotics.FiniteTwoGroupTools
