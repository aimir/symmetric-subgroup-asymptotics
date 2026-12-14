import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Solvable

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SylowNormalizerPairTransport
theorem map {G H : Type*} [Group G] [Group H] [Finite G]
    {p : ℕ} [Fact p.Prime] (e : G ≃* H) (P : Sylow p G)
    (hs : Group.IsSolvable (Subgroup.normalizer (P : Set G))) (g : G)
    (hg : Subgroup.normalizer (P : Set G) ⊔
      (Subgroup.normalizer (P : Set G)).map (MulAut.conj g).toMonoidHom = ⊤) :
    ∃ Q : Sylow p H, Group.IsSolvable (Subgroup.normalizer (Q : Set H)) ∧
      ∃ h : H, Subgroup.normalizer (Q : Set H) ⊔
        (Subgroup.normalizer (Q : Set H)).map (MulAut.conj h).toMonoidHom = ⊤ := by
  let Q := P.mapSurjective (f := e.toMonoidHom) e.surjective
  let N := Subgroup.normalizer (P : Set G)
  have hN : N.map e.toMonoidHom = Subgroup.normalizer (Q : Set H) :=
    Subgroup.map_equiv_normalizer_eq (P : Subgroup G) e
  have hs' : Group.IsSolvable (N.map e.toMonoidHom) := by
    letI : Group.IsSolvable N := hs
    let a := N.equivMapOfInjective e.toMonoidHom e.injective
    exact Group.isSolvable_of_isSolvable_injective
      (f := a.symm.toMonoidHom) a.symm.injective
  refine ⟨Q, hN ▸ hs', e g, ?_⟩
  rw [← hN]
  let K := N.map e.toMonoidHom ⊔
    (N.map e.toMonoidHom).map (MulAut.conj (e g)).toMonoidHom
  have h1 : N ≤ K.comap e.toMonoidHom := by
    intro x hx
    exact Subgroup.mem_sup_left ⟨x, hx, rfl⟩
  have h2 : N.map (MulAut.conj g).toMonoidHom ≤ K.comap e.toMonoidHom := by
    rintro _ ⟨x, hx, rfl⟩
    change e (g * x * g⁻¹) ∈ K
    rw [e.map_mul, e.map_mul, e.map_inv]
    exact Subgroup.mem_sup_right ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
  have ht : ⊤ ≤ K.comap e.toMonoidHom := by
    rw [← hg]
    exact sup_le h1 h2
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := e.surjective x
  exact ht (Subgroup.mem_top y)
end SymmetricSubgroupAsymptotics.SylowNormalizerPairTransport
