import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HeisLocalNormalizerConjugates
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.McLFiveLocal
import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.Coordinator.J4Eleven
import CFSG.Sporadic.McL
import CFSG.Sporadic.J4

/-! For McL at the prime 5 and J4 at the prime 11, a Sylow subgroup `P` whose normalizer is soluble
and generates the group together with one conjugate. Both come from AxiomMath's local data
`HeisLocal`; for J4 it is assembled from `normMax_Q11` and `heisLocalEq_Q11Sylow`.

Changed 2026-12-07 (Lean 4.35): the two groups were the values of a function `Model` on an inductive
type, through which 4.35 does not find the group instances. The results are now stated on the native
groups directly, and the transport is stated for variable groups. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.McLJ4HeisLocalNormalizerDispatch
open Subgroup CFSG.AGLEmbeddingD2

private theorem installation_of_local {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : ∀ P : Sylow p G, HeisLocal p (P : Subgroup G)) : ∃ P : Sylow p G,
    Group.IsSolvable (normalizer (P : Set G)) ∧
    ∃ g : G, Subgroup.closure (((normalizer (P : Set G)) : Set G) ∪
      ((normalizer (P : Set G)).map (MulAut.conj g).toMonoidHom : Set G)) = ⊤ := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨hsol, g, hg⟩ := HeisLocalNormalizerConjugates.closure_of_heisLocal P (h P)
  exact ⟨P, hsol, g, hg⟩

private theorem heisLocal_of_equiv {X Y : Type} [Group X] [Group Y] [Finite X] {p : ℕ}
    [Fact p.Prime] (e : X ≃* Y) (Q : Sylow p Y)
    (hmax : CFSG.AGLEmbeddingD2.Wilson.MaximalityAmbient.NormMax (Q : Subgroup Y))
    (heq : HeisLocalEq p (Q : Subgroup Y)) (P : Sylow p X) : HeisLocal p (P : Subgroup X) := by
  have : Finite Y := Finite.of_equiv X e.toEquiv
  exact CFSG.AGLEmbeddingD2.Wilson.MaximalityAmbient.heisLocal_of_normMax_of_eq
    (CFSG.AGLEmbeddingD2.Wilson.MaximalityAmbient.NormMax.sylow_of_equiv e Q hmax P)
    (heisLocalEq_sylow e heq (Sylow.card_eq_multiplicity Q) P)

theorem mcl_local (P : Sylow 5 CFSG.Blueprint.NativeSporadic.McL) :
    HeisLocal 5 (P : Subgroup CFSG.Blueprint.NativeSporadic.McL) :=
  @heisLocal_mclP CFSG.Blueprint.NativeSporadic.McL inferInstance
    CFSG.Sporadic.McL.fam_mcl_simplicity.1 CFSG.RankThree.Native.mcl275Equiv P

theorem j4_local (P : Sylow 11 CFSG.Blueprint.NativeSporadic.J4) :
    HeisLocal 11 (P : Subgroup CFSG.Blueprint.NativeSporadic.J4) :=
  @heisLocal_of_equiv CFSG.Blueprint.NativeSporadic.J4 CFSG.Sporadic.J4.J inferInstance
    inferInstance CFSG.Sporadic.J4.fam_j4_simplicity.1 11 ⟨by norm_num⟩
    (CFSG.Sporadic.J4.seedEquiv CFSG.Sporadic.J4.j4Facts.mat) CFSG.Sporadic.J4Schreier.Q11Sylow
    CFSG.AGLEmbeddingD2.Wilson.Coordinator.normMax_Q11
    CFSG.AGLEmbeddingD2.Wilson.NormalizerAction.heisLocalEq_Q11Sylow P

theorem installation_mcl : ∃ P : Sylow 5 CFSG.Blueprint.NativeSporadic.McL,
    Group.IsSolvable (normalizer (P : Set CFSG.Blueprint.NativeSporadic.McL)) ∧
    ∃ g : CFSG.Blueprint.NativeSporadic.McL, Subgroup.closure
      (((normalizer (P : Set CFSG.Blueprint.NativeSporadic.McL)) :
          Set CFSG.Blueprint.NativeSporadic.McL) ∪
        ((normalizer (P : Set CFSG.Blueprint.NativeSporadic.McL)).map (MulAut.conj g).toMonoidHom :
          Set CFSG.Blueprint.NativeSporadic.McL)) = ⊤ :=
  @installation_of_local CFSG.Blueprint.NativeSporadic.McL inferInstance
    CFSG.Sporadic.McL.fam_mcl_simplicity.1 5 ⟨Nat.prime_five⟩ mcl_local

theorem installation_j4 : ∃ P : Sylow 11 CFSG.Blueprint.NativeSporadic.J4,
    Group.IsSolvable (normalizer (P : Set CFSG.Blueprint.NativeSporadic.J4)) ∧
    ∃ g : CFSG.Blueprint.NativeSporadic.J4, Subgroup.closure
      (((normalizer (P : Set CFSG.Blueprint.NativeSporadic.J4)) :
          Set CFSG.Blueprint.NativeSporadic.J4) ∪
        ((normalizer (P : Set CFSG.Blueprint.NativeSporadic.J4)).map (MulAut.conj g).toMonoidHom :
          Set CFSG.Blueprint.NativeSporadic.J4)) = ⊤ :=
  @installation_of_local CFSG.Blueprint.NativeSporadic.J4 inferInstance
    CFSG.Sporadic.J4.fam_j4_simplicity.1 11 ⟨by norm_num⟩ j4_local

end SymmetricSubgroupAsymptotics.McLJ4HeisLocalNormalizerDispatch
