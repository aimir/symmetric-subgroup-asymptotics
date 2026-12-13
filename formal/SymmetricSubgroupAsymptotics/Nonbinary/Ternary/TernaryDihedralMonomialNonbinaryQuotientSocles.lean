import SymmetricSubgroupAsymptotics.Nonbinary.TransitiveTernaryMonomialUniform
import SymmetricSubgroupAsymptotics.Nonbinary.TransitiveMonomialSubquotientKernel
import SymmetricSubgroupAsymptotics.Nonbinary.CubicKernelSocleFromDihedralActionKernel
import SymmetricSubgroupAsymptotics.GroupTheory.DihedralEightRegularKleinBlockModel
import SymmetricSubgroupAsymptotics.Binary.OriginalKernelSectionGeneration
import SymmetricSubgroupAsymptotics.Binary.OriginalKernelSectionOddRestriction
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularKleinWreathCoordinates

/-! Actual nonbinary quotients of a cubic translation extension over a
binary monomial four-block image have whole-socle capacity two. Binary
quotients are intentionally excluded and retained for the degree8 comparator.
The arbitrary original denominator N is never replaced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.TernaryDihedralMonomialNonbinaryQuotientSocles
open OriginalKernelModuleChart
open DihedralEightRegularKleinBlockModel (R Q regular regular_smul)
local instance : Fintype R := BinaryRegularKleinWreath.rFintype
local instance : DecidableEq R := BinaryRegularKleinWreath.rDecidableEq

variable {G B : Type} [Group G] [Group B] [Finite G] [Finite B]
  (top : B →* Q) (d : B → R → ZMod 3)
  (hone : ∀ i, d 1 i=1)
  (hmul : ∀ g h i, d (g*h) i=d g i*d h (top g⁻¹ • i))

abbrev blocks : B →* Equiv.Perm R := (MulAction.toPermHom Q R).comp top
abbrev ambient := TernaryMonomialOrbitUniform.representation (blocks top) d hone hmul

/-- The exact section projection descends from G to its actual binary
acting image B. This is the cubic analogue of the original binary adapter. -/
private def sectionProjectionOnBase
    (pi : G →* B) (hpi : Function.Surjective pi)
    (A : Rep.{0} (ZMod 3) B) (E : OriginalKernelModuleChart pi A)
    (N : Subgroup G) [N.Normal] :
    Representation.IntertwiningMap A.ρ
      ((show Representation (ZMod 3) (G ⧸ (pi.ker ⊔ N)) (E.sectionModule pi A N) from
        (E.sectionRepresentation pi A N).ρ).comp (sectionTop pi N hpi)) where
  toLinearMap := (E.sectionProjection pi A N).toLinearMap
  isIntertwining' b := by
    apply LinearMap.ext
    intro a
    obtain ⟨g,rfl⟩ := hpi b
    change E.sectionProjection pi A N (A.ρ (pi g) a)=
      (E.sectionRepresentation pi A N).ρ (sectionTop pi N hpi (pi g))
        (E.sectionProjection pi A N a)
    rw [sectionTop_apply]
    exact Representation.IntertwiningMap.isIntertwining _ _ (E.sectionProjection pi A N) g a

include hone hmul in
theorem quotientSocle (hB : IsPGroup 2 B)
    (htop : Function.Surjective top) (hfaithful : Function.Injective (ambient top d hone hmul))
    (pi : G →* B) (hpi : Function.Surjective pi)
    (A : Rep.{0} (ZMod 3) B) [FiniteDimensional (ZMod 3) A]
    (E : OriginalKernelModuleChart pi A)
    (j : Representation.IntertwiningMap A.ρ (ambient top d hone hmul))
    (hj : Function.Injective j) (N : Subgroup G) [N.Normal]
    (hnonbinary : ¬ IsPGroup 2 (G ⧸ N)) : SocleNormalGeneratorBound (G ⧸ N) 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨n,hn⟩ := hB.exists_card_eq
  letI : NeZero (Nat.card B : ZMod 3) := ⟨by
    rw [hn,Nat.cast_pow]; exact pow_ne_zero n (by decide +kernel)⟩
  let D := G ⧸ (pi.ker ⊔ N)
  let sigma : Representation (ZMod 3) D (E.sectionModule pi A N) :=
    (E.sectionRepresentation pi A N).ρ
  let f := sectionTop pi N hpi
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (pi.ker ⊔ N) y
    exact ⟨pi g,(sectionTop_apply pi N hpi g).trans hg⟩
  have hD : IsPGroup 2 D := hB.of_surjective f hf
  letI : Nontrivial (E.sectionModule pi A N) := by
    by_contra h
    letI : Subsingleton (E.sectionModule pi A N) := not_nontrivial_iff_subsingleton.mp h
    letI : Subsingleton (base pi N).ker := (E.kernelEquiv pi A N).symm.toEquiv.subsingleton
    have hinj : Function.Injective (base pi N) :=
      (base pi N).ker_eq_bot_iff.mp (base pi N).ker.eq_bot_of_subsingleton
    exact hnonbinary (hD.of_injective (base pi N) hinj)
  have htrans : ∀ i j : R, ∃ b : B, top b • i=j := by
    intro i j
    obtain ⟨b,hb⟩ := htop (regular (j*i⁻¹))
    refine ⟨b,?_⟩
    rw [hb,regular_smul]
    group
  have hambient : UniformSubrepresentationGeneratorBound (ambient top d hone hmul) 1 :=
    TransitiveTernaryMonomialUniform.uniform_one (blocks top) d hone hmul hB 1 (htrans 1)
  have hgenA : RepresentationGeneratedBy A.ρ 1 :=
    representationGeneratedBy_of_injective_of_uniform hambient j hj
  have hgenSection : RepresentationGeneratedBy sigma 1 :=
    RepresentationGeneratedBy.of_comp sigma (QuotientGroup.mk' (pi.ker ⊔ N))
      (E.sectionGeneratedBy pi A N hpi hgenA)
  obtain ⟨m,hm⟩ := hD.exists_card_eq
  letI : NeZero (Nat.card D : ZMod 3) := ⟨by
    rw [hm,Nat.cast_pow]; exact pow_ne_zero m (by decide +kernel)⟩
  have hu := RepresentationGeneratedBy.uniform_of_invertible_order sigma hgenSection
  let q := sectionProjectionOnBase pi hpi A E N
  have hq : Function.Surjective q := E.sectionProjection_surjective pi A N
  obtain ⟨i,hi⟩ := original_equivariant_quotient_embedding A.ρ (sigma.comp f) q hq
  have hkernel : Function.Injective
      (top.comp (Representation.asGroupHom (sigma.comp f)).ker.subtype) :=
    TransitiveMonomialSubquotientKernel.kernel_top_injective
      (ambient top d hone hmul) top d (by
        intro g v r
        change d g r*v (top g⁻¹ • r)=d g r*v ((top g)⁻¹ • r)
        rw [map_inv])
      (TernaryMonomialOrbitUniform.coefficient_ne_zero (blocks top) d hone hmul)
      hfaithful htrans (sigma.comp f) (j.comp i) (hj.comp hi)
  have hcop : Nat.Coprime 3 (Nat.card D) := by
    rw [hm]
    exact (by decide : Nat.Coprime 3 2).pow_right m
  letI : FiniteDimensional (ZMod 3) (E.sectionRepresentation pi A N) := by
    change FiniteDimensional (ZMod 3) (E.sectionModule pi A N)
    infer_instance
  exact CubicKernelSocleFromDihedralActionKernel.socle_two (base pi N) (base_surjective pi N)
    (E.sectionRepresentation pi A N) (E.quotientChart pi A N) hu hcop f hf top hkernel

end SymmetricSubgroupAsymptotics.TernaryDihedralMonomialNonbinaryQuotientSocles
