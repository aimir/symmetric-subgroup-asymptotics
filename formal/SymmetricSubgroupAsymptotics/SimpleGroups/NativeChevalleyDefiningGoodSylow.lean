module

public import SymmetricSubgroupAsymptotics.SimpleGroups.NativeChevalleyDefiningNormalizerSolvable
public import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGGoodSylowPrimeSurjective
public import CFSG.LieType.Chevalley.SylowOpposition
public import CFSG.LieType.Chevalley.ChevalleySplitBN

@[expose] public section

/-! Actual defining-characteristic GoodSylow witnesses on all six native
exceptional root-matrix types. Generation is proved from the SAME xOp/yOp
units defining adjointGroup; no opposite-generation premise is introduced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.NativeChevalleyDefiningGoodSylow
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSGReduction

variable (τ : Tag) (K : Type) [Field K]

 theorem neg_le : negUnipotent τ K ≤ adjointGroup τ K :=
  iSup₂_le fun α _ => rootSubgroup_le_adjointGroup α

 theorem opposed_sup : posUnipotent τ K ⊔ negUnipotent τ K = adjointGroup τ K := by
  apply le_antisymm (sup_le posUnipotent_le_adjointGroup (neg_le τ K))
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨i, c, h | h⟩
  · have he : g = xUnit τ K i c := Units.ext h
    subst g
    apply (show posUnipotent τ K ≤ posUnipotent τ K ⊔ negUnipotent τ K from le_sup_left)
    rw [← pinnedX_single]
    exact Subgroup.mem_iSup_of_mem (Pi.single i 1) (Subgroup.mem_iSup_of_mem
      ⟨isRoot_single τ i, by rw [height_single]; exact one_pos⟩
      (Subgroup.subset_closure ⟨c, rfl⟩))
  · have he : g = yUnit τ K i c := Units.ext h
    subst g
    apply (show negUnipotent τ K ≤ posUnipotent τ K ⊔ negUnipotent τ K from le_sup_right)
    rw [← pinnedX_neg_single]
    exact Subgroup.mem_iSup_of_mem (-Pi.single i 1) (Subgroup.mem_iSup_of_mem
      ⟨isRoot_neg_single τ i, by rw [height_neg, height_single]; omega⟩
      (Subgroup.subset_closure ⟨c, rfl⟩))

 theorem opposed_subgroup_sup :
    (posUnipotent τ K).subgroupOf (adjointGroup τ K) ⊔
      (negUnipotent τ K).subgroupOf (adjointGroup τ K) = ⊤ := by
  rw [← Subgroup.subgroupOf_sup posUnipotent_le_adjointGroup (neg_le τ K),
    opposed_sup, Subgroup.subgroupOf_self]

variable [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p]

 theorem every_sylow_normalizer_soluble (P : Sylow p (adjointGroup τ K)) :
    Group.IsSolvable (Subgroup.normalizer (P : Set (adjointGroup τ K))) := by
  letI : Finite (ModGL τ K) := finite_modGL
  obtain ⟨P₀, hP₀⟩ := (nativeData τ K).exists_sylow_eq_U p
    ((nativeRootSubgroups τ K).isPGroup_U p) nativeData_normalizer_U_le_B
    ((nativeRootSubgroups τ K).coprime_card_H p)
  have hsol := NativeChevalleyDefiningNormalizerSolvable.normalizer_soluble τ K p
  rw [← hP₀] at hsol
  letI := hsol
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (adjointGroup τ K) P₀ P
  have hm : (P₀ : Subgroup (adjointGroup τ K)).map (MulAut.conj g).toMonoidHom =
      (P : Subgroup (adjointGroup τ K)) := by
    have hh := congrArg (fun S : Sylow p (adjointGroup τ K) =>
      (S : Subgroup (adjointGroup τ K))) hg
    simpa only [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] using! hh
  let N := Subgroup.normalizer (P₀ : Set (adjointGroup τ K))
  let e := N.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  have hs : Group.IsSolvable (N.map (MulAut.conj g).toMonoidHom) :=
    solvable_of_solvable_injective (f := e.symm.toMonoidHom) e.symm.injective
  change Group.IsSolvable ((Subgroup.normalizer
    ((P₀ : Subgroup (adjointGroup τ K)) : Set (adjointGroup τ K))).map
    (MulAut.conj g).toMonoidHom) at hs
  rw [Subgroup.map_equiv_normalizer_eq (P₀ : Subgroup (adjointGroup τ K)) (MulAut.conj g), hm] at hs
  exact hs

 theorem goodSylowPrime : GoodSylowPrime (adjointGroup τ K) p := by
  letI : Finite (ModGL τ K) := finite_modGL
  obtain ⟨w₀, hw₀⟩ := Finite.exists_max (coxeterSystem τ).length
  obtain ⟨P, hP⟩ := (exceptional_ordinary_Sylow_opposition τ K p w₀ hw₀).1
  let n : adjointGroup τ K :=
    ⟨canonicalRep (coxeterSystem τ) K w₀, canonicalRep_mem_adjointGroup _ K w₀⟩
  have hmap : (P : Subgroup (adjointGroup τ K)).map (MulAut.conj n).toMonoidHom =
      (negUnipotent τ K).subgroupOf (adjointGroup τ K) := by
    rw [hP, map_conj_subgroupOf posUnipotent_le_adjointGroup n]
    exact congrArg (fun S : Subgroup (ModGL τ K) => S.subgroupOf (adjointGroup τ K))
      (map_conj_canonicalRep_longest hw₀)
  refine ⟨Fact.out, P, n, every_sylow_normalizer_soluble τ K p P, ?_⟩
  have hs : (P : Subgroup (adjointGroup τ K)) ⊔
      (P : Subgroup (adjointGroup τ K)).map (MulAut.conj n).toMonoidHom = ⊤ := by
    rw [hmap, hP]
    exact opposed_subgroup_sup τ K
  apply top_unique
  rw [← hs]
  apply sup_le
  · intro x hx
    exact Subgroup.subset_closure (Or.inl hx)
  · intro x hx
    exact Subgroup.subset_closure (Or.inr hx)

 theorem normalizerPair_generates :
    ∃ (P : Sylow p (adjointGroup τ K)) (g : adjointGroup τ K),
      Group.IsSolvable (Subgroup.normalizer (P : Set (adjointGroup τ K))) ∧
      Subgroup.normalizer (P : Set (adjointGroup τ K)) ⊔
        (Subgroup.normalizer (P : Set (adjointGroup τ K))).map
          (MulAut.conj g).toMonoidHom = ⊤ := by
  obtain ⟨_, P, g, hsol, hgen⟩ := goodSylowPrime τ K p
  refine ⟨P, g, hsol, ?_⟩
  let N := Subgroup.normalizer (P : Set (adjointGroup τ K))
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le _).mpr
  rintro x (hx | hx)
  · exact (le_sup_left : N ≤ N ⊔ N.map (MulAut.conj g).toMonoidHom)
      (Subgroup.le_normalizer hx)
  · exact (le_sup_right : N.map (MulAut.conj g).toMonoidHom ≤ N ⊔ N.map (MulAut.conj g).toMonoidHom)
      ((Subgroup.map_mono Subgroup.le_normalizer) hx)

 theorem adjointQuotient_goodSylowPrime :
    GoodSylowPrime (↥(adjointGroup τ K) ⧸ Subgroup.center ↥(adjointGroup τ K)) p := by
  letI : Finite (ModGL τ K) := finite_modGL
  exact goodSylowPrime_surjective (QuotientGroup.mk' (Subgroup.center (adjointGroup τ K)))
    (QuotientGroup.mk'_surjective _) (goodSylowPrime τ K p)

end SymmetricSubgroupAsymptotics.NativeChevalleyDefiningGoodSylow
